-- Prove2me | Definitions.hex_13.hex_38.Def_NCTSof03
-- name    : NCTSof03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:53:22.432745+00:00
-- url     : https://prove2.me/theorems/13386c42-1041-5934-8f58-7df9f76b4c59
-- title:
--   Verifier encodings, tailored strategies and signed permutations
-- statement:
--   An encoding assigns a size and an evaluation cost to a finite datum. Polynomial time maps in this model describe samplers and verifiers. For tailored games, signed permutations realize the observables used by the distinguished perfect strategies.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/SignedPerm.lean
--   Companion modules in the same revision include MIPRE.Foundations.Cost.Basic, MIPRE.Foundations.Cost.Encoding, MIPRE.Foundations.Cost.PolyTime, MIPRE.Foundations.CL.Sampler, MIPRE.Foundations.Verifier.

import Mathlib.Data.Nat.Notation
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.Cost.Basic -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The ambient cost model

This file fixes the cost model in which **every** polynomial-time statement of the
project is made: the transformations of the compression pipeline (introspection,
oracularization, answer reduction, parallel repetition), the `Compress` map, the
efficient computability toolkit (universal machine, s-m-n, Kleene fixed point;
blueprint Section `sec:rr-computability`), and the recursive compression lemma
(blueprint `lem:recursive-compression`, [MNY] Lemma 5.1).

## The model

Data are binary trees (`Data`: `nil` and `cons`), the S-expressions in which bit
strings, numbers, pairs and programs are all encoded (`Cost.Encoding`). `Data.size`
counts nodes; it is the bit-length of the preorder serialization `Data.toBits`, so
sizes are additive under pairing (R4 below).

Programs (`Prog`) form a minimal first-order language with de Bruijn variables over an
environment of `Data` values: `var i` reads a variable, `nil`, `const d` and `cons h t`
build values, `elim i n c` inspects the `i`-th variable (binding the two components of
a `cons`), `let_ e b` binds, and `loop b` iterates `b` on the state held in variable `0`
until it signals stop. The timed big-step semantics `Eval env p r t` charges one unit
per rule, except that reading a variable or a literal costs the size of the value:
**values are copied when read and inspected in place by `elim`**. Consequently a run
of cost `t` produces a result of size at most `t` (`Eval.size_le`), so every value
occurring in a computation is polynomially bounded by the running time — which is what
makes the unit costs honest under a pointer-machine, and then Turing-machine, simulation
with polynomial overhead (meta-remark below).

## Why this model (decision record)

The choice is driven by the requirements extracted from the JNVWY pipeline:

* **R1 (programmability)**: deciders perform real algorithms (linear algebra over
  `𝔽₂`/`𝔽_{2^k}`, low-degree evaluations, simulations); their polynomial time bounds
  must be provable via a compositional closure library.
* **R2 (self-reference)**: efficient universal machine, s-m-n, and Kleene fixed
  point, with explicit polynomial overheads (the recursion in [MNY, Lemma 5.1] and
  the λ-boundedness bookkeeping of [JNVWY, §12] need them).
* **R3 (arithmetizable tableaux)**: answer reduction needs bounded computations of
  *this* model to have succinct, formula-uniform 3SAT tableaux (blueprint
  `thm:succinct-sat`). This is discharged through a single gateway theorem whose
  proof compiles the model to the machine model of `MIPRE/TM` (planned Milestone H1
  of `planning/tm-infrastructure.md`). The low-level machine appears in no statement
  outside that proof.
* **R4 (binary-length sizes)**: indices `n` enter in binary; "succinct" means
  `poly(log)` of the described object.

Three natural alternatives fail:

* `Nat.Partrec.Code` (with any cost semantics) is **not** a viable carrier of
  polynomial time: its primitives reach large values only through `succ`-chains,
  value-indexed `prec` recursion, or `rfind` search, so even `n ↦ 2n` on binary
  representations has no `polylog(n)`-cost program — the induced "P" would not
  contain binary addition. Its numeric pairing (`Nat.pair`, quadratic) also
  distorts lengths exponentially under nesting. It remains the model of the *final*
  computability statements (`MIPRE.HaltingGameValue`), reached via a one-time
  compilation (`Foundations/Compression.lean`).
* Mathlib's `Turing.ToPartrec.Code`, the model used until 2026-09-08, cannot rebuild
  lists in polynomial time. Its primitives act only on the front of a single `List ℕ`
  value (prepend, drop or replace the first cell), and the value is passed by value; so
  every output has the form `p ++ v.drop k`, and the input suffix can only be discarded
  by first dropping everything built in front of it, which retains a program-size-bounded
  number of cells of polynomially bounded value — `O(log t)` bits of information. Hence
  `List.reverse`, `x ↦ x ++ [b]`, binary addition and the runtime s-m-n map are not
  polynomial-time computable there: it is a one-stack machine with a read-only input,
  adequate for Mathlib's numeric use (`Code.exists_code` returns singletons `[n]`) but
  not for string processing. (Trailing `0` cells are moreover invisible to every program.)
* Turing machines (`Turing.TM2`, `Turing.FinTM2`, the project's own `Turing.Code i`)
  satisfy R3 natively but fail R1/R2 in practice: Mathlib has no universal machine, no
  composition, and no way to program nontrivial algorithms; machine-level combinator
  libraries (CSLib's, under construction) cost hundreds of lines per combinator.

`Prog` sits in the sweet spot: `cons` builds and `elim` destructs anywhere in a value, so
string algorithms and recursion on notation are direct (R1); programs are trees, hence
data with additive sizes (`Prog.toData` in `Cost.Encoding`), and hardcoding an argument is
`let_ (cons (const d) (var 0))` at linear cost (R2, R4); and the language is small enough
for its metatheory and for a self-interpreter — the universal machine of `Cost.Toolkit` —
to be manageable, and to be compiled to the machine model for R3. The design follows the
"rose tree machine" idea of C. Reitwiessner (CSLib issue #611) with binary trees in place of
rose trees and a time-only semantics.

**Meta-remark (not formalized).** A pointer machine represents values as DAGs of `cons`
cells: `cons`, `elim` and `let_` are constant-time, `var i` and `const d` copy a value in
time proportional to its size (exactly the charged cost), so a run of cost `t` takes `O(t)`
pointer-machine time on `O(t + input)` cells, and Turing-machine time polynomial in that.
This justifies reading `PolyTimeFun` as honest "polynomial time"; nothing in the project
depends on it formally, since the final theorem only claims `Computable`.

## Main definitions

* `MIPRE.Cost.Data`, `Data.size`, `Data.toBits`, `Data.ofNat` (unary numerals).
* `MIPRE.Cost.Prog`, `Prog.WellScoped`.
* `MIPRE.Cost.Env`, `Env.get`.
* `MIPRE.Cost.Eval`: the timed big-step semantics; `Eval.deterministic`, `Eval.pos`,
  `Eval.size_le`, and the scoping lemmas `Eval.append_of_wellScoped` /
  `Eval.of_append_of_wellScoped` (extra environment entries are inert for well-scoped
  programs).
* `MIPRE.Cost.Halts`, `HaltsWithin`, `TimeBound`.

Blueprint: this file is part of `sec:rr-computability` (efficient computability
toolkit), infrastructure level.
-/

namespace MIPRE.Cost

/-- Binary trees: the data of the ambient model. -/
inductive Data where
  | nil : Data
  | cons : Data → Data → Data
  deriving DecidableEq, Repr, Inhabited

namespace Data

/-- Size: the number of nodes, `nil` counting one. -/
def size : Data → ℕ
  | nil => 1
  | cons a b => a.size + b.size + 1

@[simp] theorem size_nil : size nil = 1 := rfl

@[simp] theorem size_cons (a b : Data) : (cons a b).size = a.size + b.size + 1 := rfl

theorem size_pos (d : Data) : 0 < d.size := by cases d <;> simp [size]

/-- Preorder serialization, one bit per node: `nil ↦ 0`, `cons a b ↦ 1 · a · b`. It is a
prefix code, and its length is the size. -/
def toBits : Data → List Bool
  | nil => [false]
  | cons a b => true :: (a.toBits ++ b.toBits)

@[simp] theorem length_toBits (d : Data) : d.toBits.length = d.size := by
  induction d with
  | nil => rfl
  | cons a b iha ihb => simp [toBits, iha, ihb]

/-- Unary numerals: `ofNat n` is the list of `n` copies of `nil`. Used for tags, counters
and budgets. -/
def ofNat : ℕ → Data
  | 0 => nil
  | n + 1 => cons nil (ofNat n)

@[simp] theorem size_ofNat (n : ℕ) : (ofNat n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, ih]; omega

/-- Reading a unary numeral back. -/
def toNat? : Data → Option ℕ
  | nil => some 0
  | cons nil d => (toNat? d).map (· + 1)
  | cons (cons _ _) _ => none

@[simp] theorem toNat?_ofNat (n : ℕ) : toNat? (ofNat n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, toNat?, ih]

end Data

/-- Programs of the ambient model, with de Bruijn variables (`var 0` is the innermost
bound variable; the input of a program is `var 0`). -/
inductive Prog where
  /-- Read variable `i` (copying it: cost `1 + size`). -/
  | var (i : ℕ)
  /-- The atom. -/
  | nil
  /-- Literal data: evaluates to `d`, at cost `d.size` (the value is built). -/
  | const (d : Data)
  /-- Build a node from the values of `h` and `t`. -/
  | cons (h t : Prog)
  /-- Inspect variable `i` in place: if it is `nil`, run `n`; if it is `cons a b`, run `c`
  with `a` and `b` bound as variables `0` and `1`. -/
  | elim (i : ℕ) (n c : Prog)
  /-- Bind the value of `e` as variable `0` and run `b`. -/
  | let_ (e b : Prog)
  /-- Iterate `b` on the state held in variable `0`: `b` returns `cons flag s'`; if `flag`
  is `nil` the loop stops with result `s'`, otherwise it continues with state `s'`. (A body
  result `nil` stops with result `nil`.) -/
  | loop (b : Prog)
  deriving DecidableEq, Repr, Inhabited

namespace Prog

/-- `WellScoped n p`: every variable of `p` is bound in an environment of length `n`. -/
def WellScoped : ℕ → Prog → Prop
  | n, var i => i < n
  | _, nil => True
  | _, const _ => True
  | n, cons h t => WellScoped n h ∧ WellScoped n t
  | n, elim i a c => i < n ∧ WellScoped n a ∧ WellScoped (n + 2) c
  | n, let_ e b => WellScoped n e ∧ WellScoped (n + 1) b
  | n, loop b => 0 < n ∧ WellScoped n b

theorem WellScoped.mono {n m : ℕ} (h : n ≤ m) :
    ∀ (p : Prog), WellScoped n p → WellScoped m p
  | var _, hp => Nat.lt_of_lt_of_le hp h
  | nil, _ => trivial
  | const _, _ => trivial
  | cons a b, ⟨ha, hb⟩ => ⟨mono h a ha, mono h b hb⟩
  | elim _ a c, ⟨hi, ha, hc⟩ =>
    ⟨Nat.lt_of_lt_of_le hi h, mono h a ha, mono (Nat.add_le_add_right h 2) c hc⟩
  | let_ e b, ⟨he, hb⟩ => ⟨mono h e he, mono (Nat.add_le_add_right h 1) b hb⟩
  | loop b, ⟨h₀, hb⟩ => ⟨Nat.lt_of_lt_of_le h₀ h, mono h b hb⟩

end Prog

/-- Environments: the values of the variables, innermost (index `0`) first. -/
abbrev Env := List Data

/-- Variable lookup; reading beyond the environment gives `nil`, so that the semantics is
total. -/
def Env.get (env : Env) (i : ℕ) : Data := env.getD i .nil

@[simp] theorem Env.get_cons_zero (v : Data) (env : Env) : Env.get (v :: env) 0 = v := by
  simp only [Env.get, List.getD_cons_zero]

@[simp] theorem Env.get_cons_succ (v : Data) (env : Env) (i : ℕ) :
    Env.get (v :: env) (i + 1) = Env.get env i := by
  simp only [Env.get, List.getD_cons_succ]

@[simp] theorem Env.get_nil (i : ℕ) : Env.get [] i = .nil := by
  simp only [Env.get, List.getD_nil]

theorem Env.get_append {env extra : Env} {i : ℕ} (h : i < env.length) :
    Env.get (env ++ extra) i = Env.get env i := by
  induction env generalizing i with
  | nil => simp at h
  | cons v env ih =>
    cases i with
    | zero => simp only [List.cons_append, Env.get_cons_zero]
    | succ i =>
      simp only [List.cons_append, Env.get_cons_succ]
      exact ih (by simpa using h)

/-- Timed big-step semantics: `Eval env p r t` means that `p`, in environment `env`, halts
with result `r` at cost `t`. One unit per rule; reading a variable or a literal additionally
costs the size of the value. -/
inductive Eval : Env → Prog → Data → ℕ → Prop
  | var (env : Env) (i : ℕ) : Eval env (.var i) (env.get i) ((env.get i).size + 1)
  | nil (env : Env) : Eval env .nil .nil 1
  | const (env : Env) (d : Data) : Eval env (.const d) d d.size
  | cons {env : Env} {h t : Prog} {a b : Data} {s u : ℕ} :
      Eval env h a s → Eval env t b u → Eval env (.cons h t) (.cons a b) (s + u + 1)
  | elim_nil {env : Env} {i : ℕ} {n c : Prog} {r : Data} {t : ℕ} :
      env.get i = .nil → Eval env n r t → Eval env (.elim i n c) r (t + 1)
  | elim_cons {env : Env} {i : ℕ} {n c : Prog} {a b r : Data} {t : ℕ} :
      env.get i = .cons a b → Eval (a :: b :: env) c r t → Eval env (.elim i n c) r (t + 1)
  | let_ {env : Env} {e b : Prog} {v r : Data} {s t : ℕ} :
      Eval env e v s → Eval (v :: env) b r t → Eval env (.let_ e b) r (s + t + 1)
  | loop_nil {env : Env} {b : Prog} {t : ℕ} :
      Eval env b .nil t → Eval env (.loop b) .nil (t + 1)
  | loop_stop {env : Env} {b : Prog} {r : Data} {t : ℕ} :
      Eval env b (.cons .nil r) t → Eval env (.loop b) r (t + 1)
  | loop_step {env : Env} {b : Prog} {x y v r : Data} {s t : ℕ} :
      Eval env b (.cons (.cons x y) v) s → Eval (v :: env.tail) (.loop b) r t →
      Eval env (.loop b) r (s + t + 1)

namespace Eval

/-- The semantics is deterministic in both result and cost. -/
theorem deterministic {env : Env} {p : Prog} {r r' : Data} {t t' : ℕ}
    (h : Eval env p r t) (h' : Eval env p r' t') : r = r' ∧ t = t' := by
  induction h generalizing r' t' with
  | var env i => cases h'; exact ⟨rfl, rfl⟩
  | nil env => cases h'; exact ⟨rfl, rfl⟩
  | const env d => cases h'; exact ⟨rfl, rfl⟩
  | cons _ _ ih₁ ih₂ =>
    cases h' with
    | cons h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | elim_nil hn _ ih =>
    cases h' with
    | elim_nil _ h₂' => obtain ⟨rfl, rfl⟩ := ih h₂'; exact ⟨rfl, rfl⟩
    | elim_cons hc _ => rw [hn] at hc; cases hc
  | elim_cons hc _ ih =>
    cases h' with
    | elim_nil hn _ => rw [hn] at hc; cases hc
    | elim_cons hc' h₂' =>
      rw [hc] at hc'
      cases hc'
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩
  | let_ _ _ ih₁ ih₂ =>
    cases h' with
    | let_ h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | loop_nil _ ih =>
    cases h' with
    | loop_nil h₁' => obtain ⟨-, rfl⟩ := ih h₁'; exact ⟨rfl, rfl⟩
    | loop_stop h₁' => obtain ⟨h, -⟩ := ih h₁'; cases h
    | loop_step h₁' _ => obtain ⟨h, -⟩ := ih h₁'; cases h
  | loop_stop _ ih =>
    cases h' with
    | loop_nil h₁' => obtain ⟨h, -⟩ := ih h₁'; cases h
    | loop_stop h₁' => obtain ⟨h, rfl⟩ := ih h₁'; cases h; exact ⟨rfl, rfl⟩
    | loop_step h₁' _ => obtain ⟨h, -⟩ := ih h₁'; cases h
  | loop_step _ _ ih₁ ih₂ =>
    cases h' with
    | loop_nil h₁' => obtain ⟨h, -⟩ := ih₁ h₁'; cases h
    | loop_stop h₁' => obtain ⟨h, -⟩ := ih₁ h₁'; cases h
    | loop_step h₁' h₂' =>
      obtain ⟨h, rfl⟩ := ih₁ h₁'
      cases h
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩

/-- A run of cost `t` produces a result of size at most `t`: every node of the result was
either built (`cons`, `nil`) or copied (`var`, `const`) at unit cost per node. -/
theorem size_le {env : Env} {p : Prog} {r : Data} {t : ℕ} (h : Eval env p r t) :
    r.size ≤ t := by
  induction h with
  | var env i => omega
  | nil env => simp
  | const env d => omega
  | cons _ _ ih₁ ih₂ => simp only [Data.size_cons]; omega
  | elim_nil _ _ ih => omega
  | elim_cons _ _ ih => omega
  | let_ _ _ ih₁ ih₂ => omega
  | loop_nil _ _ => simp only [Data.size_nil]; omega
  | loop_stop _ ih => simp only [Data.size_cons, Data.size_nil] at ih; omega
  | loop_step _ _ _ ih₂ => omega

/-- Extra environment entries are inert for a well-scoped program (weakening). -/
theorem append_of_wellScoped {env : Env} {p : Prog} {r : Data} {t : ℕ}
    (h : Eval env p r t) (hp : p.WellScoped env.length) (extra : Env) :
    Eval (env ++ extra) p r t := by
  induction h with
  | var env i =>
    have hi : i < env.length := hp
    rw [← Env.get_append (extra := extra) hi]
    exact .var _ _
  | nil env => exact .nil _
  | const env d => exact .const _ _
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hp
    exact .cons (ih₁ h₁) (ih₂ h₂)
  | elim_nil hn _ ih =>
    obtain ⟨hi, h₁, -⟩ := hp
    exact .elim_nil (by rw [Env.get_append hi]; exact hn) (ih h₁)
  | elim_cons hc _ ih =>
    obtain ⟨hi, -, h₂⟩ := hp
    exact .elim_cons (by rw [Env.get_append hi]; exact hc) (ih h₂)
  | let_ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hp
    exact .let_ (ih₁ h₁) (ih₂ h₂)
  | loop_nil _ ih =>
    obtain ⟨-, h₁⟩ := hp
    exact .loop_nil (ih h₁)
  | loop_stop _ ih =>
    obtain ⟨-, h₁⟩ := hp
    exact .loop_stop (ih h₁)
  | @loop_step env b x y v r s t _ _ ih₁ ih₂ =>
    obtain ⟨h₀, h₁⟩ := hp
    obtain ⟨w, env', rfl⟩ : ∃ w env', env = w :: env' := by
      cases env with
      | nil => simp at h₀
      | cons w env' => exact ⟨w, env', rfl⟩
    exact .loop_step (ih₁ h₁) (ih₂ ⟨h₀, h₁⟩)

/-- Extra environment entries are inert for a well-scoped program (strengthening). -/
theorem of_append_of_wellScoped {env extra : Env} {p : Prog} {r : Data} {t : ℕ}
    (h : Eval (env ++ extra) p r t) (hp : p.WellScoped env.length) : Eval env p r t := by
  generalize henv : env ++ extra = env' at h
  induction h generalizing env with
  | var env'' i =>
    subst henv
    have hi : i < env.length := hp
    rw [Env.get_append hi]
    exact .var _ _
  | nil _ => exact .nil _
  | const _ d => exact .const _ _
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := hp
    exact .cons (ih₁ (env := env) h₁ henv) (ih₂ (env := env) h₂ henv)
  | elim_nil hn _ ih =>
    subst henv
    obtain ⟨hi, h₁, -⟩ := hp
    exact .elim_nil (by rw [← Env.get_append hi]; exact hn) (ih (env := env) h₁ rfl)
  | @elim_cons _ i n c a b _ _ hc _ ih =>
    subst henv
    obtain ⟨hi, -, h₂⟩ := hp
    exact .elim_cons (by rw [← Env.get_append hi]; exact hc)
      (ih (env := a :: b :: env) h₂ rfl)
  | @let_ _ e b v _ _ _ _ _ ih₁ ih₂ =>
    subst henv
    obtain ⟨h₁, h₂⟩ := hp
    exact .let_ (ih₁ (env := env) h₁ rfl) (ih₂ (env := v :: env) h₂ rfl)
  | loop_nil _ ih =>
    obtain ⟨-, h₁⟩ := hp
    exact .loop_nil (ih (env := env) h₁ henv)
  | loop_stop _ ih =>
    obtain ⟨-, h₁⟩ := hp
    exact .loop_stop (ih (env := env) h₁ henv)
  | @loop_step _ b x y v _ _ _ _ _ ih₁ ih₂ =>
    subst henv
    obtain ⟨h₀, h₁⟩ := hp
    obtain ⟨w, env', rfl⟩ : ∃ w env', env = w :: env' := by
      cases env with
      | nil => simp at h₀
      | cons w env' => exact ⟨w, env', rfl⟩
    exact .loop_step (ih₁ (env := w :: env') h₁ rfl) (ih₂ (env := v :: env') ⟨h₀, h₁⟩ rfl)

end Eval

/-- `p` halts on input `x` (run in the environment `[x]`). -/
def Halts (p : Prog) (x : Data) : Prop := ∃ r t, Eval [x] p r t

/-- `p` halts on `x` within cost `t`. -/
def HaltsWithin (p : Prog) (x : Data) (t : ℕ) : Prop := ∃ r t', t' ≤ t ∧ Eval [x] p r t'

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Encoding -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Size-aware encodings

Interface between ordinary types and the ambient model: a `SizedEncoding α` renders
`a : α` as a value `encode a : Data`, and `esize a` is its size (the length of its
preorder serialization `Data.toBits`), an honest bit-length up to a constant factor.
All polynomial-time statements (`Cost.PolyTime`) are relative to these encodings.

Conventions:

* bits are `false ↦ nil` and `true ↦ cons nil nil`;
* lists are `cons`-chains ending in `nil`, so a bit string of length `n` has size between
  `2n + 1` and `4n + 1`;
* natural numbers are encoded in **binary** (LSB first, `Nat.bits`), so
  `esize n ≤ 4 · Nat.size n + 1`;
* pairs are `cons`: `esize (a, b) = esize a + esize b + 1` — length-additive pairing, with
  no separators;
* programs are their tree encoding `Prog.toData`, a length-faithful serialization (this,
  not any numeric Gödel numbering, is how programs occur as *data*).

This deliberately does **not** reuse Mathlib's `Encodable`/`Primcodable`: those encode into
`ℕ` via the quadratic pairing `Nat.pair`, whose iterated use distorts lengths exponentially.
-/

namespace MIPRE.Cost

/-- A size-faithful encoding of `α` as data, with `decode` inverting `encode`. -/
class SizedEncoding (α : Type*) where
  /-- Encoding of a value. -/
  encode : α → Data
  /-- Decoding; must invert `encode` (on well-formed data). -/
  decode : Data → Option α
  decode_encode : ∀ a, decode (encode a) = some a

export SizedEncoding (encode decode)

/-- The size of a value: the number of nodes of its encoding. -/
def esize {α : Type*} [SizedEncoding α] (a : α) : ℕ := (encode a).size

theorem esize_pos {α : Type*} [SizedEncoding α] (a : α) : 0 < esize a := Data.size_pos _

theorem encode_injective {α : Type*} [SizedEncoding α] : Function.Injective (encode : α → Data) := by
  intro a b h
  have := SizedEncoding.decode_encode a
  rw [h, SizedEncoding.decode_encode] at this
  exact (Option.some.inj this).symm

/-- Binary strings, the `{0,1}*` of the paper. -/
abbrev BitStr := List Bool

namespace Data

/-- Bits: `false ↦ nil`, `true ↦ cons nil nil`. -/
def ofBool : Bool → Data
  | false => nil
  | true => cons nil nil

/-- Reading a bit back. -/
def toBool? : Data → Option Bool
  | nil => some false
  | cons nil nil => some true
  | cons _ _ => none

@[simp] theorem toBool?_ofBool (b : Bool) : toBool? (ofBool b) = some b := by cases b <;> rfl

theorem size_ofBool (b : Bool) : (ofBool b).size ≤ 3 := by cases b <;> simp [ofBool]

/-- Lists: `cons`-chains ending in `nil`. -/
def ofList {α : Type*} (f : α → Data) : List α → Data
  | [] => nil
  | a :: l => cons (f a) (ofList f l)

/-- Reading a list back, elementwise. -/
def toList? {α : Type*} (g : Data → Option α) : Data → Option (List α)
  | nil => some []
  | cons a d => do
    let x ← g a
    let l ← toList? g d
    pure (x :: l)

theorem toList?_ofList {α : Type*} {f : α → Data} {g : Data → Option α}
    (hfg : ∀ a, g (f a) = some a) (l : List α) : toList? g (ofList f l) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ofList, toList?, hfg, ih]

theorem size_ofList_le {α : Type*} {f : α → Data} {B : ℕ} (hf : ∀ a, (f a).size ≤ B)
    (l : List α) : (ofList f l).size ≤ (B + 1) * l.length + 1 := by
  induction l with
  | nil => simp [ofList]
  | cons a l ih =>
    have := hf a
    simp only [ofList, size_cons, List.length_cons, Nat.mul_succ]
    omega

theorem length_le_size_ofList {α : Type*} (f : α → Data) (l : List α) :
    l.length ≤ (ofList f l).size := by
  induction l with
  | nil => simp [ofList]
  | cons a l ih =>
    have := size_pos (f a)
    simp only [ofList, size_cons, List.length_cons]
    omega

end Data

instance : SizedEncoding Bool where
  encode := Data.ofBool
  decode := Data.toBool?
  decode_encode := Data.toBool?_ofBool

/-- Bit strings encode as lists of bits. -/
instance : SizedEncoding BitStr where
  encode := Data.ofList Data.ofBool
  decode := Data.toList? Data.toBool?
  decode_encode := Data.toList?_ofList Data.toBool?_ofBool

theorem esize_bitStr_le (x : BitStr) : esize x ≤ 4 * x.length + 1 :=
  Data.size_ofList_le Data.size_ofBool x

theorem length_le_esize_bitStr (x : BitStr) : x.length ≤ esize x :=
  Data.length_le_size_ofList _ x

/-- Folding `Nat.bit` over the binary digits of `n` recovers `n`. -/
theorem Nat.foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [Nat.zero_bits]
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

/-- Natural numbers encode in **binary** (LSB first): the bit string `n.bits`. This is the
encoding under which indices "`n` in binary" enter succinct descriptions (blueprint
`def:succinct`). -/
instance : SizedEncoding ℕ where
  encode n := encode n.bits
  decode d := (decode d : Option BitStr).map fun l => l.foldr Nat.bit 0
  decode_encode n := by simp [SizedEncoding.decode_encode, Nat.foldr_bit_bits]

theorem esize_nat_le (n : ℕ) : esize n ≤ 4 * Nat.size n + 1 := by
  have := esize_bitStr_le n.bits
  rw [Nat.size_eq_bits_len] at this
  exact this

theorem size_le_esize_nat (n : ℕ) : Nat.size n ≤ esize n := by
  have := length_le_esize_bitStr n.bits
  rw [Nat.size_eq_bits_len] at this
  exact this

/-- Length-additive pairing: `encode (a, b) = cons (encode a) (encode b)`. -/
instance instSizedEncodingProd {α β : Type*} [SizedEncoding α] [SizedEncoding β] :
    SizedEncoding (α × β) where
  encode p := .cons (encode p.1) (encode p.2)
  decode d :=
    match d with
    | .cons a b =>
      match (decode a : Option α), (decode b : Option β) with
      | some x, some y => some (x, y)
      | _, _ => none
    | .nil => none
  decode_encode p := by
    obtain ⟨a, b⟩ := p
    simp [SizedEncoding.decode_encode]

@[simp] theorem esize_prod {α β : Type*} [SizedEncoding α] [SizedEncoding β] (a : α) (b : β) :
    esize (a, b) = esize a + esize b + 1 := rfl

theorem encode_prod {α β : Type*} [SizedEncoding α] [SizedEncoding β] (a : α) (b : β) :
    encode (a, b) = .cons (encode a) (encode b) := rfl

/-! ## Programs as data -/

namespace Prog

/-- Programs as data: a unary tag (`0`–`6`) paired with the fields. -/
def toData : Prog → Data
  | var i => .cons (.ofNat 0) (.ofNat i)
  | nil => .cons (.ofNat 1) .nil
  | cons h t => .cons (.ofNat 2) (.cons h.toData t.toData)
  | elim i n c => .cons (.ofNat 3) (.cons (.ofNat i) (.cons n.toData c.toData))
  | let_ e b => .cons (.ofNat 4) (.cons e.toData b.toData)
  | loop b => .cons (.ofNat 5) b.toData
  | const d => .cons (.ofNat 6) d

/-- Reading a program back from its data (`ofData_toData`). -/
def ofData : Data → Option Prog
  | .cons .nil i => (Data.toNat? i).map var
  | .cons (.cons .nil .nil) .nil => some nil
  | .cons (.cons .nil (.cons .nil .nil)) (.cons h t) => do
    pure (cons (← ofData h) (← ofData t))
  | .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons i (.cons n c)) => do
    pure (elim (← Data.toNat? i) (← ofData n) (← ofData c))
  | .cons (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil)))) (.cons e b) => do
    pure (let_ (← ofData e) (← ofData b))
  | .cons (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil))))) b =>
    (ofData b).map loop
  | .cons (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil (.cons .nil .nil))))))
      d => some (const d)
  | _ => none

theorem ofData_toData : ∀ p : Prog, ofData p.toData = some p
  | var i => by simp [toData, ofData, Data.ofNat]
  | nil => by simp [toData, ofData, Data.ofNat]
  | const d => by simp [toData, ofData, Data.ofNat]
  | cons h t => by simp [toData, ofData, Data.ofNat, ofData_toData h, ofData_toData t]
  | elim i n c => by simp [toData, ofData, Data.ofNat, ofData_toData n, ofData_toData c]
  | let_ e b => by simp [toData, ofData, Data.ofNat, ofData_toData e, ofData_toData b]
  | loop b => by simp [toData, ofData, Data.ofNat, ofData_toData b]

instance : SizedEncoding Prog where
  encode := toData
  decode := ofData
  decode_encode := ofData_toData

theorem esize_eq_size_toData (p : Prog) : esize p = p.toData.size := rfl

/-- **Every program has size at least two.** `Prog.toData` is a `Data.cons` whatever the
constructor, so no program encodes to `nil`. Small, and load-bearing: it is what forces
`2 ≤ λ` in `Verifier.IsBounded` (`Verifier.IsBounded.two_le`), and so what puts the index of
the halting reduction inside the range where `IsBounded`'s time clauses say anything. -/
theorem two_le_esize (p : Prog) : 2 ≤ esize p := by
  cases p <;>
    simp only [esize_eq_size_toData, toData, Data.size_cons, Data.size_nil, Data.size_ofNat] <;>
    omega

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.PolyTime -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Polynomial-time computable functions

`PolyTimeFun α β` bundles a function with a closed program of the ambient model
(`Cost.Basic`) computing it on encodings (`Cost.Encoding`), together with an
**explicit** polynomial time bound. Every "there is a polynomial-time Turing
machine …" of the blueprint (`thm:introspection`, `thm:oracularization`,
`thm:answer-reduction`, `thm:parallel-repetition`, `thm:compression`, and the
hypothesis and conclusion of `lem:recursive-compression`) is a `PolyTimeFun`.

The time bound is *data*, not an existential: the recursion of [JNVWY, §12]
closes by choosing the parameter λ above the concrete overhead polynomials of the
toolkit, and that arithmetic needs the polynomials in hand.

The **closure library** — the combinator toolkit through which all concrete deciders
and transformations will be proven polynomial-time (projections, list/string
operations, recursion on notation, arithmetic on binary numbers, `𝔽₂`-linear
algebra, …) — is the main infrastructure investment of this layer
(`planning/compression-track.md`, K2). Only `id` and `comp` are stated here to fix the
interface; the library grows with the sections that consume it.
-/

namespace MIPRE.Cost

open Polynomial

/-- Evaluation of a polynomial with natural coefficients is monotone in the argument. -/
theorem polynomial_eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

/-- `p` computes `r` from the input `x` at cost `t`: a run in the environment `[x]`. -/
def Prog.Runs (p : Prog) (x r : Data) (t : ℕ) : Prop := Eval [x] p r t

/-- A polynomial-time computable function `α → β`: a closed program computing it on
encodings, with an explicit polynomial bound on the cost in terms of `esize` of the
input. -/
structure PolyTimeFun (α β : Type*) [SizedEncoding α] [SizedEncoding β] where
  /-- The function computed. -/
  toFun : α → β
  /-- A program computing `toFun` on encodings; its input is variable `0`. -/
  code : Prog
  /-- The program is closed (well-scoped in the one-entry environment). -/
  closed : code.WellScoped 1
  /-- The (explicit) polynomial time bound. -/
  timeBound : Polynomial ℕ
  computes : ∀ a : α, ∃ t ≤ timeBound.eval (esize a), code.Runs (encode a) (encode (toFun a)) t

namespace PolyTimeFun

variable {α β γ : Type*} [SizedEncoding α] [SizedEncoding β] [SizedEncoding γ]

instance : CoeFun (PolyTimeFun α β) fun _ => α → β := ⟨PolyTimeFun.toFun⟩

/-- Polynomial-time output-size bound: a run of cost `t` produces a result of size at most
`t` (`Eval.size_le`). This is what makes `comp` below well-bounded. -/
theorem esize_apply_le (F : PolyTimeFun α β) (a : α) :
    esize (F a) ≤ F.timeBound.eval (esize a) := by
  obtain ⟨t, ht, h⟩ := F.computes a
  exact le_trans h.size_le ht

/-- The identity, in polynomial time: `var 0` reads the input at cost `esize a + 1`.
(`noncomputable` refers only to the bundled `Polynomial ℕ`, which is noncomputable data
in Mathlib.) -/
noncomputable def id (α : Type*) [SizedEncoding α] : PolyTimeFun α α where
  toFun := _root_.id
  code := .var 0
  closed := Nat.zero_lt_one
  timeBound := X + 1
  computes a := ⟨esize a + 1, by simp, Eval.var _ _⟩

@[simp] theorem id_apply (a : α) : PolyTimeFun.id α a = a := rfl

/-- Composition: bind the value of `F` and run `G` on it. -/
noncomputable def comp (G : PolyTimeFun β γ) (F : PolyTimeFun α β) : PolyTimeFun α γ where
  toFun := G.toFun ∘ F.toFun
  code := .let_ F.code G.code
  closed := ⟨F.closed, G.closed.mono (by omega) _⟩
  timeBound := F.timeBound + G.timeBound.comp F.timeBound + 1
  computes a := by
    obtain ⟨t₁, ht₁, h₁⟩ := F.computes a
    obtain ⟨t₂, ht₂, h₂⟩ := G.computes (F a)
    refine ⟨t₁ + t₂ + 1, ?_, Eval.let_ h₁ (Eval.append_of_wellScoped h₂ G.closed _)⟩
    have hmono := polynomial_eval_mono G.timeBound (F.esize_apply_le a)
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
    omega

@[simp] theorem comp_apply (G : PolyTimeFun β γ) (F : PolyTimeFun α β) (a : α) :
    G.comp F a = G (F a) := rfl

/-!
Further combinators for the closure library (deferred to K2; the list is indicative):

* `const : β → PolyTimeFun α β` (via `Cost.Toolkit.constProg`);
* `pair : PolyTimeFun α β → PolyTimeFun α γ → PolyTimeFun α (β × γ)`, `fst`, `snd`;
* case analysis on a bit, iteration over a list (`loop`) with a size-bounded body — the
  Cobham-style recursion principle: if the step function is polynomial-time and the
  iterate provably shrinks or preserves size, the recursion is polynomial-time;
* binary arithmetic on `ℕ`, `𝔽₂`- and `𝔽_{2^k}`-algebra as needed by samplers, deciders,
  and the answer-reduction verifier.
-/

end PolyTimeFun

end MIPRE.Cost

end

/- MIPRE.Foundations.CL.Sampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Samplers

Blueprint `def:sampler` (paper `linear.tex`, Definition `def:sampler`; ledger node `1.1.3`
with `def:normal-verifier`). A sampler is the half of a normal form verifier that produces the
questions: a program of the ambient model (`MIPRE.Cost`) that, on an index `n`, presents two
conditionally linear functions `L^𝖠, L^𝖡` on `𝔽₂^{s(n)}` — one per player — through a fixed
*query interface*, so that the question distribution of the game at index `n` is the CL
distribution `(L^𝖠 x, L^𝖡 x)`, `x` uniform. The interface is what every transformation of the
pipeline (introspection, oracularization, answer reduction) is written against, which is why the
blueprint fixes it once and for all. It is the paper's, restricted to field size `2` as the
blueprint's normal form verifiers are:

* `(n, dimension) ↦ s(n)`;
* `(n, w, marginal, j, z) ↦ L^w_{≤ j}(z)`, the `j`-th marginal (`CLFun.truncate`);
* `(n, w, linear, j, u, y) ↦ L^w_{j,u}(y)`, the `j`-th linear map with prefix `u`
  (`CLFun.mapOfPrefix`);
* `(n, w, factor, j, u) ↦ V^w_{j,u}`, the `j`-th factor space with prefix `u`, as an indicator
  vector (`CLFun.factorOfPrefix`),

for `1 ≤ j ≤ ℓ`, `z, y` of length `s(n)`, and — for the last two — `u` in the image of
`L^w_{< j}`, exactly as the paper quantifies (`CLFun.SupportedOn.factorOfPrefix_eval` is what
makes the answers well defined there). The sampler must moreover halt on *every* input of the
form `(n, …)`; the paper's bounded format checks are what make its running time on index `n`,
the supremum over all such inputs, finite. `Sampler.TimeBoundAt n T k` is that supremum
bounded by `T`, read as halting within cost `T · (|d| + 1)^k` on every input `(n, d)`: the
ambient model has no cursor into its input, and a bound uniform over all inputs is not
satisfiable by any program that walks a list of unbounded length (see the module docstring of
`MIPRE.Foundations.Verifier`, which also says why the degree `k` is needed).
Vectors and register subspaces of `𝔽₂^s` travel as bit strings of length `s` (`toBits`,
`ofBits`, `indicatorBits`); the paper's binary representation over `𝔽_{2^k}` through a
self-dual basis is not needed at field size `2`.

The CL functions of a sampler are required to be *exactly* on the whole space
(`CLFun.ExactlyOn`): their factor spaces partition the coordinates, item (2) of `lem:cl-kth`,
which the paper's definition demands of them.

## Conventions

The input of the program is the one value `encode (n, q)` for `q : Sampler.Query`, with a query
encoded as the tuple `(kind, w, j, u, y)`, missing arguments empty (`Sampler.Query.toTuple`).
Players are `MIPRE.Player`, Alice first.
-/

namespace MIPRE

/-- The two players of a nonlocal game. -/
inductive Player
  /-- The first player. -/
  | alice
  /-- The second player. -/
  | bob
  deriving DecidableEq

namespace Player

/-- Players as bits: Alice is `false`, Bob is `true`. -/
def toBool : Player → Bool
  | alice => false
  | bob => true

/-- The player of a bit. -/
def ofBool : Bool → Player
  | false => alice
  | true => bob

@[simp] theorem ofBool_toBool (w : Player) : ofBool (toBool w) = w := by cases w <;> rfl

instance : Cost.SizedEncoding Player where
  encode w := Cost.encode w.toBool
  decode d := (Cost.decode d : Option Bool).map ofBool
  decode_encode w := by simp [Cost.SizedEncoding.decode_encode]

end Player

namespace CL

open Cost

/-- The binary field `𝔽₂`: the field size of every sampler of a normal form verifier (blueprint
`def:sampler`). -/
abbrev 𝔽₂ : Type := ZMod 2

/-! ## Vectors of `𝔽₂^s` as bit strings -/

/-- The bit string of a vector in `𝔽₂^s`: its list of coordinates. -/
def toBits {s : ℕ} (v : Fin s → 𝔽₂) : BitStr := List.ofFn fun i => decide (v i = 1)

/-- The vector in `𝔽₂^s` read off a bit string; missing bits read as `0`, bits beyond `s` are
ignored. -/
def ofBits (s : ℕ) (l : BitStr) : Fin s → 𝔽₂ := fun i => if l.getD i false then 1 else 0

/-- The indicator bit string of a set of coordinates: the paper's representation of a register
subspace of `𝔽₂^s` as a vector in `{0,1}^s`. -/
def indicatorBits {s : ℕ} (S : Finset (Fin s)) : BitStr := List.ofFn fun i => decide (i ∈ S)

@[simp] theorem length_toBits {s : ℕ} (v : Fin s → 𝔽₂) : (toBits v).length = s :=
  List.length_ofFn

@[simp] theorem length_indicatorBits {s : ℕ} (S : Finset (Fin s)) :
    (indicatorBits S).length = s :=
  List.length_ofFn

theorem ite_decide_eq_one (a : 𝔽₂) : (if decide (a = 1) then (1 : 𝔽₂) else 0) = a := by
  revert a
  decide

@[simp] theorem ofBits_toBits {s : ℕ} (v : Fin s → 𝔽₂) : ofBits s (toBits v) = v := by
  funext i
  simp only [ofBits, toBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
    Option.getD_some, Fin.eta]
  exact ite_decide_eq_one (v i)

theorem toBits_ofBits {s : ℕ} {l : BitStr} (hl : l.length = s) : toBits (ofBits s l) = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
  simp only [toBits, List.getElem_ofFn, ofBits, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]
  cases l[i] <;> decide

/-! ## The query interface -/

/-- The queries a sampler answers (`def:sampler`): the paper's `6`-input Turing machine, whose
inputs after the index `n` are a player label `w`, a query kind, a level `j` and up to two
vectors. -/
inductive Sampler.Query
  /-- `(n, dimension)`: the dimension `s(n)`. -/
  | dimension
  /-- `(n, w, marginal, j, z)`: the `j`-th marginal `L^w_{≤ j}(z)`. -/
  | marginal (w : Player) (j : ℕ) (z : BitStr)
  /-- `(n, w, linear, j, u, y)`: the `j`-th linear map with prefix `u`, applied to `y`. -/
  | linear (w : Player) (j : ℕ) (u y : BitStr)
  /-- `(n, w, factor, j, u)`: the `j`-th factor space with prefix `u`, as an indicator vector. -/
  | factor (w : Player) (j : ℕ) (u : BitStr)
  deriving DecidableEq

namespace Sampler.Query

/-- A query as the tuple `(kind, w, j, u, y)`, missing arguments empty. -/
def toTuple : Query → ℕ × Player × ℕ × BitStr × BitStr
  | dimension => (0, .alice, 0, [], [])
  | marginal w j z => (1, w, j, z, [])
  | linear w j u y => (2, w, j, u, y)
  | factor w j u => (3, w, j, u, [])

/-- Reading a query back from its tuple. -/
def ofTuple : ℕ × Player × ℕ × BitStr × BitStr → Option Query
  | (0, _, _, _, _) => some dimension
  | (1, w, j, z, _) => some (marginal w j z)
  | (2, w, j, u, y) => some (linear w j u y)
  | (3, w, j, u, _) => some (factor w j u)
  | _ => none

@[simp] theorem ofTuple_toTuple (q : Query) : ofTuple q.toTuple = some q := by
  cases q <;> rfl

/-- Queries are data: their tuple, encoded. -/
instance : SizedEncoding Query where
  encode q := encode q.toTuple
  decode d := (decode d : Option (ℕ × Player × ℕ × BitStr × BitStr)).bind ofTuple
  decode_encode q := by simp [SizedEncoding.decode_encode]

end Sampler.Query

/-- Blueprint `def:sampler`: an `ℓ`-level sampler (field size `2`). A program of the ambient
model which, on index `n`, presents an `ℓ`-level CL function on `𝔽₂^{s(n)}` for each player
through the query interface — dimension, marginals, stage maps and factor spaces (the data of
`lem:cl-kth`) — and halts on every input of the form `(n, …)`. The correctness clauses are
imposed exactly where the paper imposes them: well-formed vectors, levels `1 ≤ j ≤ ℓ`, and
prefixes `u` in the image of `L^w_{< j}`. -/
structure Sampler (ℓ : ℕ) where
  /-- The program; its one input is `encode (n, q)` for an index `n` and a query `q`. -/
  prog : Prog
  /-- The program is closed. -/
  closed : prog.WellScoped 1
  /-- The dimension `s(n)` of the ambient space `𝔽₂^{s(n)}` on index `n`. -/
  dim : ℕ → ℕ
  /-- The CL functions of the sampler on index `n`, one per player. -/
  cl : (n : ℕ) → Player → CLFun 𝔽₂ (Fin (dim n)) ℓ
  /-- Each is exactly on the whole space: its factor spaces partition the coordinates
  (item (2) of `lem:cl-kth`). -/
  cl_exactlyOn : ∀ (n : ℕ) (w : Player), (cl n w).ExactlyOn Finset.univ
  /-- `(n, dimension) ↦ s(n)`. -/
  runs_dimension : ∀ (n : ℕ), ∃ t, prog.Runs (encode (n, Sampler.Query.dimension)) (encode (dim n)) t
  /-- `(n, w, marginal, j, z) ↦ L^w_{≤ j}(z)`, for `1 ≤ j ≤ ℓ` and `z` of length `s(n)`. -/
  runs_marginal : ∀ (n : ℕ) (w : Player) (j : ℕ) (z : BitStr), 1 ≤ j → j ≤ ℓ → z.length = dim n →
    ∃ t, prog.Runs (encode (n, Sampler.Query.marginal w j z))
      (encode (toBits (((cl n w).truncate j).eval (ofBits (dim n) z)))) t
  /-- `(n, w, linear, j, u, y) ↦ L^w_{j,u}(y)`, for `1 ≤ j ≤ ℓ`, `u` in the image of
  `L^w_{< j}` and `y` of length `s(n)`. -/
  runs_linear : ∀ (n : ℕ) (w : Player) (j : ℕ) (u y : BitStr), 1 ≤ j → j ≤ ℓ →
    (∃ x, u = toBits (((cl n w).truncate (j - 1)).eval x)) → y.length = dim n →
    ∃ t, prog.Runs (encode (n, Sampler.Query.linear w j u y))
      (encode (toBits ((cl n w).mapOfPrefix (j - 1) (ofBits (dim n) u) (ofBits (dim n) y)))) t
  /-- `(n, w, factor, j, u) ↦ V^w_{j,u}` as an indicator vector, for `1 ≤ j ≤ ℓ` and `u` in the
  image of `L^w_{< j}`. -/
  runs_factor : ∀ (n : ℕ) (w : Player) (j : ℕ) (u : BitStr), 1 ≤ j → j ≤ ℓ →
    (∃ x, u = toBits (((cl n w).truncate (j - 1)).eval x)) →
    ∃ t, prog.Runs (encode (n, Sampler.Query.factor w j u))
      (encode (indicatorBits ((cl n w).factorOfPrefix (j - 1) (ofBits (dim n) u)))) t
  /-- The sampler halts on every input of the form `(n, …)`, well formed or not. -/
  halts : ∀ (n : ℕ) (d : Data), Halts prog (.cons (encode n) d)

namespace Sampler

variable {ℓ : ℕ} (S : Sampler ℓ)

/-- `TIME_𝒮(n) ≤ T`: the sampler halts within cost `T · (|d| + 1)^k` on every input `(n, d)`,
well formed or not — the supremum of `def:sampler` at index `n`, bounded by a polynomial in
the size of the input with coefficient `T` and degree `k`. -/
def TimeBoundAt (n T k : ℕ) : Prop :=
  ∀ d : Data, HaltsWithin S.prog (.cons (encode n) d) (T * (d.size + 1) ^ k)

/-- `TIME_𝒮(n) ≤ T n` for every `n`, at degree `k`. -/
def TimeBound (T : ℕ → ℕ) (k : ℕ) : Prop := ∀ n, S.TimeBoundAt n (T n) k

/-- The bound is monotone in both parameters. -/
theorem TimeBoundAt.mono {ℓ : ℕ} {S : Sampler ℓ} {n T k T' k' : ℕ} (h : S.TimeBoundAt n T k)
    (hT : T ≤ T') (hk : k ≤ k') : S.TimeBoundAt n T' k' := fun d =>
  let ⟨r, t, ht, hrun⟩ := h d
  ⟨r, t, ht.trans (Nat.mul_le_mul hT (Nat.pow_le_pow_right (by omega) hk)), hrun⟩

/-- The description length `|𝒮|` of the sampler. -/
def size : ℕ := esize S.prog

/-! The paper's `s(n) ≤ TIME_𝒮(n)` (a marginal query writes `s(n)` output cells) does not
follow from `TimeBoundAt`, whose bound grows with the input — the query carrying a vector of
length `s(n)` is itself of size about `3 s(n)`. Where the pipeline needs it, it is a clause of
`Verifier.IsBounded`. -/

/-- The distribution of the sampler on index `n` (paper `def:sampler-sample`): the CL
distribution of its two CL functions, `(L^𝖠 x, L^𝖡 x)` for `x` uniform in `𝔽₂^{s(n)}`. -/
noncomputable def dist (n : ℕ) : (Fin (S.dim n) → 𝔽₂) → (Fin (S.dim n) → 𝔽₂) → ℝ :=
  clDist (S.cl n .alice).eval (S.cl n .bob).eval

theorem dist_nonneg (n : ℕ) (a b : Fin (S.dim n) → 𝔽₂) : 0 ≤ S.dist n a b :=
  clDist_nonneg _ _ a b

theorem sum_dist (n : ℕ) : ∑ a, ∑ b, S.dist n a b = 1 :=
  sum_clDist _ _

end Sampler

end CL

end MIPRE

end

/- MIPRE.Foundations.Verifier -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Deciders and normal form verifiers

Blueprint `def:decider`, `def:normal-verifier` and `def:lambda-bounded` (paper `games.tex`,
Definitions `def:decider`, `def:normal-ver`, `def:normal-game`, `def:lambda`; ledger node
`1.1.3`). A normal form verifier is the uniform way the pipeline presents an infinite family
of games: a sampler (`MIPRE.CL.Sampler`), which produces the questions, and a decider, which
checks the answers, both programs of the ambient cost model (`MIPRE.Cost`).

* `MIPRE.Decider`: a program whose one input is `encode (n, x, y, a, b)`; it *accepts* when it
  halts with output `1` (`Decider.Accepts`), and rejects otherwise.
  `Decider.TimeBoundAt n T k` is `TIME_𝒟(n) ≤ T`, read as halting within cost
  `T · (|d| + 1)^k` on every input `(n, d)`, well formed or not: the paper's bound is uniform
  over all inputs, which the ambient model cannot achieve (see below), so the running time is
  bounded by a polynomial in the size of the input whose coefficient is `T` and whose degree
  is `k`.
* `MIPRE.Verifier ℓ`: a sampler and a decider, with the paper's requirement that the decider
  accept only questions of the sampler's dimension `s(n)` (it "first checks
  `|x| = |y| = s(n)`", `Verifier.accepts_length`).
* `Verifier.game n T`: the game `𝒱_n` — questions `𝔽₂^{s(n)}`, answers the bit strings of
  length at most `T` (`Verifier.Answers T`), the sampler's distribution, and acceptance by the
  decider. The paper's `𝒱_n` is the case `T = TIME_𝒟(n)`; the bound is a parameter here
  because every statement about `𝒱_n` carries an explicit time bound anyway, and taking the
  exact supremum would only add a degenerate case (`TIME_𝒟(n) = ∞`, where the paper's game is
  undefined) to every definition. `Verifier.syncGame` is the same game as a
  `SynchronousGame`, under the condition on the decider that makes it one
  (`Verifier.IsSynchronousAt`).
* `Verifier.IsBounded λ`: `def:lambda-bounded`, `TIME_𝒮(n), TIME_𝒟(n) ≤ n^λ` with degree `λ`
  in the input size, and `s(n) ≤ n^λ`, for `n ≥ 2`, and `|𝒱| ≤ λ`.

Timeouts are not modelled: in the ambient cost model a decider with `TIME_𝒟(n) < ∞` halts on
every input of index `n`, and the paper's convention that a timeout is a rejection is the
convention that anything but halting with output `1` is.

## Why the time bound is a polynomial in the input size

The paper's `TIME_𝒟(n)` is the maximum of the running time over *all* inputs of index `n`,
finite because a Turing machine can stop reading after a bounded prefix. The ambient model
has no cursor into its input: a value is inspected in place by `elim`, one node per step, but
a loop can carry the rest of a list from one iteration to the next only by copying it
(`Eval.var` costs the size of the value), so walking `j` cells of a list of size `s` costs
about `j · s`, and no program can check `|x| = s(n)` for unbounded `s(n)` within a cost
independent of `|x|`. A bound uniform over all inputs is therefore satisfiable only by
deciders that never look past a fixed depth of their input — none that satisfies
`Verifier.accepts_length` with `s(n) → ∞`.

The degree `k` is needed as well as the coefficient `T`, and this is forced by the one thing
every decider of the pipeline does: run another program through the universal machine. The
overhead of `MIPRE.Cost.UniversalMachine` is a polynomial `Q` in `|c| + |v| + t`, of degree
well above one (`Cost.Universal.univPoly`), so a simulated run costing `T · (|d| + 1)^k`
becomes one costing about `Q(T · (|d| + 1)^k)`, of degree `k · deg Q` in the input size. No
fixed degree is closed under the composition the deciders perform; a *bounded* degree is, and
`k` is that bound. Taking one parameter for both — `T · (|d| + 1)^T` — would be closed too,
but then `λ`-boundedness would read as degree `n^λ` in the input size, which is not a
polynomial-time condition at all and would make `MIPRE.GapCompression` assume compression of
verifiers the paper's proof cannot compress.

So `TimeBoundAt n T k` is "cost at most `T · (|d| + 1)^k`", and `λ`-boundedness bounds both
parameters by `λ`'s: coefficient `n^λ`, degree `λ`. The consequence `s(n) ≤ TIME_𝒮(n)` of the
paper, which depended on the uniform bound, is put into `IsBounded` as a clause.
-/

namespace MIPRE

open Cost

/-! ## Deciders -/

/-- `def:decider`: a decider is a program whose one input is `encode (n, x, y, a, b)` — an
index `n` and the questions and answers `x, y, a, b` of the two players. -/
structure Decider where
  /-- The program. -/
  prog : Prog
  /-- The program is closed. -/
  closed : prog.WellScoped 1

namespace Decider

variable (D : Decider)

/-- The decider **accepts** `(n, x, y, a, b)`: it halts with output `1`. Any other outcome —
output `0`, or not halting — is rejection. -/
def Accepts (n : ℕ) (x y a b : BitStr) : Prop :=
  ∃ t, D.prog.Runs (encode (n, x, y, a, b)) (encode true) t

/-- `TIME_𝒟(n) ≤ T`: the decider halts within cost `T · (|d| + 1)^k` on every input `(n, d)`,
well formed or not — the paper's bound, read as a polynomial in the size of the input with
coefficient `T` and degree `k` (see the module docstring). -/
def TimeBoundAt (n T k : ℕ) : Prop :=
  ∀ d : Data, HaltsWithin D.prog (.cons (encode n) d) (T * (d.size + 1) ^ k)

/-- `TIME_𝒟(n) ≤ T n` for every `n`, at degree `k`. -/
def TimeBound (T : ℕ → ℕ) (k : ℕ) : Prop := ∀ n, D.TimeBoundAt n (T n) k

/-- The bound is monotone in both parameters. -/
theorem TimeBoundAt.mono {D : Decider} {n T k T' k' : ℕ} (h : D.TimeBoundAt n T k)
    (hT : T ≤ T') (hk : k ≤ k') : D.TimeBoundAt n T' k' := fun d =>
  let ⟨r, t, ht, hrun⟩ := h d
  ⟨r, t, ht.trans (Nat.mul_le_mul hT (Nat.pow_le_pow_right (by omega) hk)), hrun⟩

/-- The description length `|𝒟|`. -/
def size : ℕ := esize D.prog

end Decider

/-! ## Normal form verifiers -/

/-- `def:normal-verifier`: a normal form verifier is a sampler and a decider, the decider
accepting only questions of the sampler's dimension (the paper's requirement that it first
check `|x| = |y| = s(n)` and reject otherwise). The number of levels of the verifier is that
of its sampler. -/
structure Verifier (ℓ : ℕ) where
  /-- The sampler, producing the questions. -/
  sampler : CL.Sampler ℓ
  /-- The decider, checking the answers. -/
  decider : Decider
  /-- The decider accepts only questions of the sampler's dimension. -/
  accepts_length : ∀ n x y a b, decider.Accepts n x y a b →
    x.length = sampler.dim n ∧ y.length = sampler.dim n

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- The description length `|𝒱| = max(|𝒮|, |𝒟|)`. -/
def size : ℕ := max V.sampler.size V.decider.size

/-- The answer alphabet of `𝒱_n`: the bit strings of length at most `T`, the paper's
`{0,1}^{≤ TIME_𝒟(n)}`. -/
def Answers (T : ℕ) : Type := {a : BitStr // a.length ≤ T}

namespace Answers

instance (T : ℕ) : DecidableEq (Answers T) :=
  inferInstanceAs (DecidableEq {a : BitStr // a.length ≤ T})

/-- An answer is determined by its bits at the positions below `T + 1`. -/
theorem getElem?_injective (T : ℕ) :
    Function.Injective fun (a : Answers T) (i : Fin (T + 1)) => a.1[(i : ℕ)]? := by
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < T + 1
  · exact congrFun h ⟨i, hi⟩
  · have ha := a.2
    have hb := b.2
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

instance (T : ℕ) : Finite (Answers T) := Finite.of_injective _ (getElem?_injective T)

noncomputable instance (T : ℕ) : Fintype (Answers T) := Fintype.ofFinite _

end Answers

/-- The question alphabet of `𝒱_n`: `𝔽₂^{s(n)}`. -/
abbrev Questions (n : ℕ) : Type := Fin (V.sampler.dim n) → CL.𝔽₂

open Classical in
/-- The game `𝒱_n` with answers of length at most `T` (the paper's `def:normal-game`, at
`T = TIME_𝒟(n)`): questions `𝔽₂^{s(n)}` distributed as the sampler prescribes, answers
accepted when the decider accepts them. -/
noncomputable def game (n T : ℕ) :
    Game (V.Questions n) (V.Questions n) (Answers T) (Answers T) where
  μ := V.sampler.dist n
  μ_nonneg := V.sampler.dist_nonneg n
  μ_sum_one := V.sampler.sum_dist n
  D x y a b := decide (V.decider.Accepts n (CL.toBits x) (CL.toBits y) a.1 b.1)

/-- `val*(𝒱_n)`, the quantum value of the `n`-th game with answers of length at most `T`. -/
noncomputable def valStar (n T : ℕ) : ℝ := quantumValue (V.game n T)

/-- The decider rejects unequal answers to equal questions at index `n`, so that `𝒱_n` is a
synchronous game (blueprint `def:sync-game`). -/
def IsSynchronousAt (n : ℕ) : Prop := ∀ x a b, a ≠ b → ¬ V.decider.Accepts n x x a b

open Classical in
/-- `𝒱_n` as a synchronous game, when the decider makes it one. -/
noncomputable def syncGame (n T : ℕ) (h : V.IsSynchronousAt n) :
    SynchronousGame (V.Questions n) (Answers T) where
  μ := V.sampler.dist n
  μ_nonneg := V.sampler.dist_nonneg n
  μ_sum_one := V.sampler.sum_dist n
  D x y a b := decide (V.decider.Accepts n (CL.toBits x) (CL.toBits y) a.1 b.1)
  synchronous x a b hab := by
    rw [decide_eq_false_iff_not]
    exact h _ _ _ fun h' => hab (Subtype.ext h')

/-- `def:lambda-bounded`: `TIME_𝒮(n), TIME_𝒟(n) ≤ n^λ` — at degree `λ` in the size of the
input (`TimeBoundAt`) — and `s(n) ≤ n^λ`, for all `n ≥ 2`, and `|𝒱| ≤ λ`. The clause
`s(n) ≤ n^λ` is, in the paper, a consequence of the time bound (the sampler writes `s(n)`
output cells); with the running time bounded by a polynomial in the input size it is not, and
it is required directly. -/
def IsBounded (lam : ℕ) : Prop :=
  (∀ n, 2 ≤ n → V.sampler.dim n ≤ n ^ lam ∧
    V.sampler.TimeBoundAt n (n ^ lam) lam ∧ V.decider.TimeBoundAt n (n ^ lam) lam) ∧
    V.size ≤ lam

/-- **`λ`-boundedness forces `2 ≤ λ`**, through the size clause: every program encodes to a
`Data.cons`, so `2 ≤ |𝒟| ≤ |𝒱| ≤ λ` (`Cost.Prog.two_le_esize`).

This is small and entirely load-bearing. The time clauses of `IsBounded` are all guarded by
`2 ≤ n`, so at `n = 0, 1` they say nothing and no budget exists — acceptance at those indices
is genuinely `Σ₁`. What rules those indices out is not an extra hypothesis anywhere but this
lemma: a verifier that is `n`-bounded is so at an `n` that is at least `2`. **If the
`V.size ≤ lam` clause is ever dropped from `IsBounded`, `MIPRE.Halting.accOf_iff` becomes
unprovable, and with it the acceptance table of the tabulation, obligation O2.**

`accOf_iff` is the one bridge still hostage to it. The two sampler runs of the tabulation are
budgeted from `MIPRE.GapCompression.sampler_time`, a bound at *every* index carrying no
hypothesis, so `MIPRE.Halting.dimOf_eq` and `MIPRE.Halting.margOf_eq` hold at `n = 0` and
`n = 1` as well and appeal neither to `IsBounded` nor to this lemma. The decider cannot be
budgeted that way — the one a string denotes is the string's own, wrapped, and only
`IsBounded n` bounds it — so `accOf_iff` runs at the budget `n ^ n` that boundedness supplies,
needs `2 ≤ n` to have it, and carries `MIPRE.Halting.acc_mem_iff`, `tab_match` and `tab_value`
with it. -/
theorem IsBounded.two_le {lam : ℕ} (h : V.IsBounded lam) : 2 ≤ lam :=
  le_trans (le_trans (Cost.Prog.two_le_esize V.decider.prog) (le_max_right _ _)) h.2

end Verifier

end MIPRE

end

/- MIPRE.Tailored.Game -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Tailored games and Z-aligned permutation strategies

Paper II of the Aldous–Lyons track (Bowen–Chapman–Vidick, arXiv:2501.00173), §2.2–2.4
(II:1008–1290); the plan is `planning/aldous-lyons-track.md`. This file is the library-side
vocabulary of the track: the statement file `MIPRE.TailoredGameValue` has its own first-order
copy, written against Mathlib only, which the library is to be bridged to.

* `MIPRE.Tailored.TailoredGame X`: a game on the question set `X` whose question `x` has
  `lenR x` *readable* and `lenL x` *linear* formal variables, and whose decision is given by
  *controlled linear constraints*: for questions `x, y` and readable answers `a^R, b^R`, a list
  `cons x y a^R b^R` of vectors over `S_x ⊔ S_y ⊔ {J}`. The answers are bit strings, the answer
  at `x` of length exactly `len x = lenR x + lenL x`, readable bits first.
* `TailoredGame.Accepts`: the paper's *canonical decider* (II:1757–1787): both answers have the
  right length, and every constraint `c` satisfies `⟨c, a b 1⟩ = 0` over `F₂` (`Satisfies`),
  the last coordinate `J` being set to `1`. The empty list accepts, `[rejectConstraint _]`
  rejects.
* `TailoredGame.toGame`, `valStar`: the bipartite game, with answers the bit strings of length
  at most `maxLen`, and its quantum value. Answers of the wrong length are rejected, so the
  alphabet is the paper's `F₂^{S_x}` up to answers that lose.
* `TailoredGame.doubled`: the game on the doubled question set, Alice asked `(false, x)` and
  Bob `(true, y)` — again a tailored game, bipartite, with no weight on loops; it is the game
  in which the pipeline's completeness clauses are read, as `Verifier.HasPerfectPCC` reads the
  completeness of the existing pipeline on `Verifier.doubledGame`.
* `PermStrategy`, `HasPerfectZPC` (II:1043–1057, II:1279–1283): a strategy whose observables
  are signed permutation matrices — one per formal variable, involutions, commuting at each
  question — with diagonal observables for the readable variables (*Z-aligned*) and commuting
  across the edges of positive weight (*commuting along edges*); its measurements are the
  Fourier transforms `P^x_a = ∏_i (1 + (-1)^{a_i} U(x, i)) / 2`, and it is *perfect* when its
  value is `1`. The answer alphabet at `x` is literally `F₂^{len x}` here, as in the paper.

One thing is proved, that the definitions are not vacuous: a game that accepts the all-zero
answers has a perfect ZPC strategy, the trivial one (`hasPerfectZPC_of_accepts_zero`). Phase 1
of the plan proves that a permutation strategy is a synchronous strategy commuting on the
support with the same value (`ZPC → PCC`), and the transports between this file and
`MIPRE.TailoredGameValue`.
-/

namespace MIPRE.Tailored

open Cost

/-! ## Linear constraints over `F₂` -/

/-- A bit vector `v` satisfies the linear constraint `c` when they have the same length and
`⟨c, v⟩ = 0` over `F₂`. A constraint of the wrong length is never satisfied, as the paper's
canonical decider rejects malformed constraints. -/
def Satisfies (c v : BitStr) : Prop :=
  c.length = v.length ∧ Even ((List.zipWith (· && ·) c v).count true)

instance (c v : BitStr) : Decidable (Satisfies c v) := by
  unfold Satisfies; infer_instance

/-- The constraint `J = 0` on `d` variables and the affine coordinate: never satisfied by a
vector whose last coordinate is `1`, so a constraint list containing it rejects. -/
def rejectConstraint (d : ℕ) : BitStr := List.replicate d false ++ [true]

/-- A vector whose last coordinate is `1` never satisfies the rejecting constraint `J = 0`. -/
theorem not_satisfies_rejectConstraint (d : ℕ) (v : BitStr) :
    ¬Satisfies (rejectConstraint d) (v ++ [true]) := by
  rintro ⟨hlen, heven⟩
  simp only [rejectConstraint, List.length_append, List.length_replicate, List.length_singleton]
    at hlen
  have hv : (List.replicate d false).length = v.length := by simp; omega
  rw [rejectConstraint, List.zipWith_append hv, List.count_append] at heven
  have h0 : (List.zipWith (· && ·) (List.replicate d false) v).count true = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hmem
    simp [List.getElem_zipWith] at he
  rw [h0] at heven
  simp at heven

/-! ## Tailored games -/

/-- A tailored game (II:1243) on the finite question set `X`. -/
structure TailoredGame (X : Type*) [Fintype X] where
  /-- The probability of the question pair `(x, y)`. -/
  μ : X → X → ℝ
  μ_nonneg : ∀ x y, 0 ≤ μ x y
  μ_sum_one : ∑ x, ∑ y, μ x y = 1
  /-- The number of readable variables at a question. -/
  lenR : X → ℕ
  /-- The number of linear variables at a question. -/
  lenL : X → ℕ
  /-- The controlled linear constraints `L_xy(a^R, b^R)`: vectors over the variables at `x`
  (readable, then linear), those at `y`, and the affine coordinate `J`. -/
  cons : X → X → BitStr → BitStr → List BitStr

namespace TailoredGame

variable {X : Type*} [Fintype X] (G : TailoredGame X)

/-- The number of variables at a question, the length of its answers. -/
def len (x : X) : ℕ := G.lenR x + G.lenL x

/-- The largest answer length. -/
def maxLen : ℕ := Finset.univ.sup G.len

/-- The canonical decider (II:1757–1787): both answers have their lengths, and every
constraint of `L_xy(a^R, b^R)` is satisfied by the two answers followed by `J = 1`. -/
def Accepts (x y : X) (a b : BitStr) : Prop :=
  a.length = G.len x ∧ b.length = G.len y ∧
    ∀ c ∈ G.cons x y (a.take (G.lenR x)) (b.take (G.lenR y)), Satisfies c (a ++ b ++ [true])

instance (x y : X) (a b : BitStr) : Decidable (G.Accepts x y a b) := by
  unfold Accepts; infer_instance

/-- The bipartite game: answers the bit strings of length at most `maxLen`, accepted by the
canonical decider. -/
noncomputable def toGame :
    Game X X (Verifier.Answers G.maxLen) (Verifier.Answers G.maxLen) where
  μ := G.μ
  μ_nonneg := G.μ_nonneg
  μ_sum_one := G.μ_sum_one
  D x y a b := decide (G.Accepts x y a.1 b.1)

/-- The quantum value of a tailored game. -/
noncomputable def valStar : ℝ := quantumValue G.toGame

/-- The game on the doubled question set: Alice is asked `(false, x)`, Bob `(true, y)`, with
the weight of `(x, y)`; every other pair has no weight. The variables and constraints are those
of the underlying questions. -/
def doubled : TailoredGame (Bool × X) where
  μ p q := if p.1 = false ∧ q.1 = true then G.μ p.2 q.2 else 0
  μ_nonneg p q := by split_ifs; exacts [G.μ_nonneg _ _, le_rfl]
  μ_sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [G.μ_sum_one]
  lenR p := G.lenR p.2
  lenL p := G.lenL p.2
  cons p q := G.cons p.2 q.2

end TailoredGame

/-! ## Z-aligned permutation strategies commuting along edges -/

/-- `(-1)^b`, as a complex number. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

/-- The signed permutation matrix `e_j ↦ (-1)^{s j} e_{σ j}` (II:1043–1053): the action of the
signed permutation `(σ, s)` of `Ω_± = {±} × Ω` on the anti-symmetric functions, in their
standard basis. The combinatorial object and its algebra are `MIPRE.Tailored.SignedPerm`. -/
def signedPermMatrix {Ω : Type*} [DecidableEq Ω] (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    Matrix Ω Ω ℂ :=
  fun i j => if σ j = i then bitSign (s j) else 0

/-- A signed permutation matrix. -/
def IsSignedPerm {Ω : Type*} [DecidableEq Ω] (M : Matrix Ω Ω ℂ) : Prop :=
  ∃ σ s, M = signedPermMatrix σ s

/-- The factor `(1 + (-1)^b u) / 2` of a Fourier transform: for an involution `u`, the
projection onto its `(-1)^b`-eigenspace. -/
noncomputable def fourierFactor {R : Type*} [Ring R] [Algebra ℂ R] (u : R) (b : Bool) : R :=
  (1 / 2 : ℂ) • (1 + bitSign b • u)

/-- The Fourier transform of a family of commuting involutions `U` (II:974, II:986): the
projective measurement `P_a = ∏_i (1 + (-1)^{a_i} U i) / 2`, for `a ∈ F₂^k`, which is the
projective form of the measurement whose observable form is `U` (`MIPRE.Tailored.Fourier`). -/
noncomputable def fourierProj {R : Type*} [Ring R] [Algebra ℂ R] {k : ℕ} (U : Fin k → R)
    (a : Fin k → Bool) : R :=
  ((List.finRange k).map fun i => fourierFactor (U i) (a i)).prod

variable {X : Type*} [Fintype X]

/-- A Z-aligned permutation strategy commuting along edges (II:1056, II:1279–1283) for a
tailored game: on `ℂ^m`, an observable `U x i` for each variable `i` at each question `x`, a
signed permutation matrix and an involution, the observables at a question commuting; the
observables of the readable variables are diagonal, and the observables at the two ends of an
edge of positive weight commute. -/
structure PermStrategy (G : TailoredGame X) where
  /-- The dimension. -/
  m : ℕ
  m_pos : 0 < m
  /-- The observables. -/
  U : (x : X) → Fin (G.len x) → Matrix (Fin m) (Fin m) ℂ
  signedPerm : ∀ x i, IsSignedPerm (U x i)
  invol : ∀ x i, U x i * U x i = 1
  comm : ∀ x i j, U x i * U x j = U x j * U x i
  zAligned : ∀ x (i : Fin (G.len x)), i.val < G.lenR x → (U x i).IsDiag
  commEdges : ∀ x y, 0 < G.μ x y → ∀ i j, U x i * U y j = U y j * U x i

namespace PermStrategy

variable {G : TailoredGame X} (S : PermStrategy G)

/-- The measurement at `x`, the Fourier transform of the observables (II:974):
`P^x_a = ∏_i (1 + (-1)^{a_i} U(x, i)) / 2`, for `a ∈ F₂^{len x}`. -/
noncomputable def proj (x : X) (a : Fin (G.len x) → Bool) : Matrix (Fin S.m) (Fin S.m) ℂ :=
  fourierProj (S.U x) a

/-- The value of a permutation strategy (II:1130): the players answer `(x, y)` with
`(a, b)` with probability `Tr(P^x_a P^y_b) / m`. -/
noncomputable def value : ℝ :=
  ∑ x, ∑ y, ∑ a : Fin (G.len x) → Bool, ∑ b : Fin (G.len y) → Bool,
    G.μ x y * (if G.Accepts x y (List.ofFn a) (List.ofFn b) then 1 else 0) *
      ((S.proj x a * S.proj y b).trace.re / (S.m : ℝ))

end PermStrategy

/-- The game has a perfect Z-aligned permutation strategy commuting along edges (II:1279). -/
def TailoredGame.HasPerfectZPC (G : TailoredGame X) : Prop := ∃ S : PermStrategy G, S.value = 1

/-! ## The trivial strategy -/

/-- `½(1 + 1) = 1`, a factor of the measurement at the answer bit `0` of an observable equal
to the identity. -/
theorem half_smul_one_add_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 / 2 : ℂ) • ((1 : Matrix n n ℂ) + (1 : ℂ) • 1) = 1 := by
  rw [one_smul, ← two_smul ℂ (1 : Matrix n n ℂ), smul_smul]
  norm_num

/-- `½(1 - 1) = 0`, the factor at the answer bit `1`. -/
theorem half_smul_one_add_neg_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 / 2 : ℂ) • ((1 : Matrix n n ℂ) + (-1 : ℂ) • 1) = 0 := by
  rw [neg_smul, one_smul, add_neg_cancel, smul_zero]

/-- The normalized trace of the identity is `1`. -/
theorem trace_one_mul_one_div {m : ℕ} (hm : 0 < m) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) * 1).trace.re / (m : ℝ) = 1 := by
  rw [mul_one, Matrix.trace_one, Fintype.card_fin]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [this]

/-- The trivial permutation strategy: one dimension, every observable the identity. -/
noncomputable def PermStrategy.trivial (G : TailoredGame X) : PermStrategy G where
  m := 1
  m_pos := one_pos
  U _ _ := 1
  signedPerm _ _ := ⟨Equiv.refl _, fun _ => false, by
    ext i j; fin_cases i; fin_cases j; simp [signedPermMatrix, bitSign]⟩
  invol _ _ := by simp
  comm _ _ _ := rfl
  zAligned _ _ _ := Matrix.isDiag_one
  commEdges _ _ _ _ _ := rfl

/-- The trivial strategy answers `0` to every variable with certainty. -/
theorem PermStrategy.trivial_proj (G : TailoredGame X) (x : X) (a : Fin (G.len x) → Bool) :
    (PermStrategy.trivial G).proj x a = if a = (fun _ => false) then 1 else 0 := by
  unfold PermStrategy.proj fourierProj
  split_ifs with ha
  · subst ha
    apply List.prod_eq_one
    intro M hM
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
    simp only [fourierFactor, bitSign, Bool.false_eq_true, ite_false]
    exact half_smul_one_add_one
  · obtain ⟨i, hi⟩ : ∃ i, a i = true := by
      by_contra hne
      push Not at hne
      exact ha (funext fun i => by simpa using hne i)
    apply List.prod_eq_zero
    refine List.mem_map.2 ⟨i, List.mem_finRange i, ?_⟩
    simp only [fourierFactor, bitSign, hi, ite_true]
    exact half_smul_one_add_neg_one

/-- **A game that accepts the all-zero answers has a perfect ZPC strategy** (II:1148, the
deterministic strategies): the trivial strategy. This is the case of the halting protocol in
which the machine has halted (II:1978, item 1), and it shows the definitions are not vacuous. -/
theorem hasPerfectZPC_of_accepts_zero (G : TailoredGame X)
    (h : ∀ x y, 0 < G.μ x y →
      G.Accepts x y (List.replicate (G.len x) false) (List.replicate (G.len y) false)) :
    G.HasPerfectZPC := by
  refine ⟨PermStrategy.trivial G, ?_⟩
  unfold PermStrategy.value
  have key : ∀ x y, (∑ a : Fin (G.len x) → Bool, ∑ b : Fin (G.len y) → Bool,
      G.μ x y * (if G.Accepts x y (List.ofFn a) (List.ofFn b) then 1 else 0) *
        (((PermStrategy.trivial G).proj x a * (PermStrategy.trivial G).proj y b).trace.re /
          ((PermStrategy.trivial G).m : ℝ))) = G.μ x y := by
    intro x y
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [Finset.sum_eq_single (fun _ => false)]
      · simp only [PermStrategy.trivial_proj, ite_true]
        rw [trace_one_mul_one_div (PermStrategy.trivial G).m_pos, mul_one]
        rcases (G.μ_nonneg x y).lt_or_eq with hpos | hzero
        · have hacc := h x y hpos
          simp [List.ofFn_const, hacc]
        · simp [← hzero]
      · intro b _ hb
        simp [PermStrategy.trivial_proj, hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [PermStrategy.trivial_proj, ha]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  simp only [key]
  exact G.μ_sum_one


end MIPRE.Tailored

end

/- MIPRE.Tailored.SignedPerm -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Signed permutations

Paper II, §2.2 (II:1008–1069): the signed permutations of a finite set `Ω`, as combinatorial
data and as matrices.

* `SignedPerm Ω`: a permutation `σ` of `Ω` with a sign at each point, the permutation
  `±j ↦ ±(-1)^{s j} σ j` of the signed set `Ω_± = {±} × Ω`, which commutes with the sign flip
  (II:1043). They form a group, `Sym(Ω) ⋉ F₂^Ω` (II:1057); the sign flip `-Id` is `negOne`, the
  `±1` diagonals are `diag`, and the action on a product of signed sets is `prod` (II:3062).
* `SignedPerm.toMatrix`: the matrix of the action on the anti-symmetric functions in the basis
  `B^-` (II:1049), the signed permutation matrix `e_j ↦ (-1)^{s j} e_{σ j}`. It is an injective
  monoid homomorphism (`toMatrixHom`, `toMatrix_injective`): an identity between products of
  signed permutation matrices is an identity in the group, which is decidable.
* `IsSignedPerm`: the matrices of this form. They are unitary, with real entries, so an
  involutive one is self-adjoint (`IsSignedPerm.isHermitian`); a diagonal one is a `±1`
  diagonal (`IsSignedPerm.isDiag_iff`); they are closed under products, `-`, adjoints,
  Kronecker products and reindexing.
-/

namespace MIPRE.Tailored

open Matrix
open scoped Kronecker

/-! ## `(-1)^b` -/

@[simp] theorem bitSign_false : bitSign false = 1 := rfl

@[simp] theorem bitSign_true : bitSign true = -1 := rfl

theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

@[simp] theorem star_bitSign (b : Bool) : star (bitSign b) = bitSign b := by
  cases b <;> simp [bitSign]

theorem bitSign_ne_zero (b : Bool) : bitSign b ≠ 0 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_injective : Function.Injective bitSign := by
  intro a b h
  revert h
  cases a <;> cases b <;> norm_num [bitSign]

/-! ## Signed permutation matrices -/

section Matrices

variable {Ω Ω' : Type*} [DecidableEq Ω] [DecidableEq Ω']

theorem signedPermMatrix_apply (σ : Equiv.Perm Ω) (s : Ω → Bool) (i j : Ω) :
    signedPermMatrix σ s i j = if σ j = i then bitSign (s j) else 0 := rfl

/-- The entry of column `j` in row `σ j`, its only nonzero entry. -/
theorem signedPermMatrix_apply_self (σ : Equiv.Perm Ω) (s : Ω → Bool) (j : Ω) :
    signedPermMatrix σ s (σ j) j = bitSign (s j) := by
  simp [signedPermMatrix_apply]

theorem signedPermMatrix_one_one : signedPermMatrix (1 : Equiv.Perm Ω) (fun _ => false) = 1 := by
  ext i j
  simp only [signedPermMatrix_apply, Equiv.Perm.coe_one, id_eq, bitSign_false, one_apply]
  exact if_congr eq_comm rfl rfl

/-- A signed permutation with trivial permutation is a `±1` diagonal. -/
theorem signedPermMatrix_one (s : Ω → Bool) :
    signedPermMatrix (1 : Equiv.Perm Ω) s = diagonal fun i => bitSign (s i) := by
  ext i j
  simp only [signedPermMatrix_apply, Equiv.Perm.coe_one, id_eq, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem neg_signedPermMatrix (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    -signedPermMatrix σ s = signedPermMatrix σ fun j => !s j := by
  ext i j
  rw [Matrix.neg_apply, signedPermMatrix_apply, signedPermMatrix_apply, bitSign_not]
  split_ifs <;> simp

theorem signedPermMatrix_conjTranspose (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    (signedPermMatrix σ s)ᴴ = signedPermMatrix σ⁻¹ fun i => s (σ⁻¹ i) := by
  ext i j
  rw [conjTranspose_apply, signedPermMatrix_apply, signedPermMatrix_apply]
  by_cases h : σ i = j
  · subst h
    simp
  · have h' : ¬σ⁻¹ j = i := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact fun h'' => h h''.symm
    rw [if_neg h, if_neg h', star_zero]

/-- Signed permutation matrices have real entries, so their adjoint is their transpose. -/
theorem signedPermMatrix_conjTranspose_eq_transpose (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    (signedPermMatrix σ s)ᴴ = (signedPermMatrix σ s)ᵀ := by
  ext i j
  simp only [conjTranspose_apply, transpose_apply, signedPermMatrix_apply]
  split_ifs <;> simp

theorem signedPermMatrix_mul [Fintype Ω] (σ τ : Equiv.Perm Ω) (s t : Ω → Bool) :
    signedPermMatrix σ s * signedPermMatrix τ t =
      signedPermMatrix (σ * τ) fun j => xor (s (τ j)) (t j) := by
  ext i k
  simp only [mul_apply, signedPermMatrix_apply, Equiv.Perm.mul_apply, bitSign_xor]
  rw [Finset.sum_eq_single (τ k)]
  · by_cases h : σ (τ k) = i <;> simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem signedPermMatrix_kronecker (σ : Equiv.Perm Ω) (s : Ω → Bool) (τ : Equiv.Perm Ω')
    (t : Ω' → Bool) :
    signedPermMatrix σ s ⊗ₖ signedPermMatrix τ t =
      signedPermMatrix (σ.prodCongr τ) fun p => xor (s p.1) (t p.2) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [kronecker_apply, signedPermMatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Prod.mk.injEq, bitSign_xor]
  by_cases h1 : σ j = i <;> by_cases h2 : τ j' = i' <;> simp [h1, h2]

theorem signedPermMatrix_reindex (e : Ω ≃ Ω') (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    reindex e e (signedPermMatrix σ s) = signedPermMatrix (e.permCongr σ) (s ∘ e.symm) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, signedPermMatrix_apply, Equiv.permCongr_apply,
    Function.comp_apply]
  exact if_congr ⟨fun h => by rw [h, Equiv.apply_symm_apply],
    fun h => by rw [← h, Equiv.symm_apply_apply]⟩ rfl rfl

/-- The diagonal signed permutation matrices are those with trivial permutation. -/
theorem isDiag_signedPermMatrix_iff (σ : Equiv.Perm Ω) (s : Ω → Bool) :
    (signedPermMatrix σ s).IsDiag ↔ σ = 1 := by
  constructor
  · intro h
    ext j
    by_contra hj
    have h2 : signedPermMatrix σ s (σ j) j = 0 := h (by simpa using hj)
    rw [signedPermMatrix_apply_self] at h2
    exact bitSign_ne_zero _ h2
  · rintro rfl
    rw [signedPermMatrix_one]
    exact isDiag_diagonal _

end Matrices

/-! ## Signed permutations as combinatorial data -/

/-- A signed permutation of `Ω` (II:1043): a permutation `perm` of `Ω` and a sign `(-1)^{sign j}`
at each point, the permutation `±j ↦ ±(-1)^{sign j} perm j` of `Ω_± = {±} × Ω`. -/
@[ext]
structure SignedPerm (Ω : Type*) where
  /-- The underlying permutation of `Ω`. -/
  perm : Equiv.Perm Ω
  /-- The signs, `true` for `-1`. -/
  sign : Ω → Bool

namespace SignedPerm

variable {Ω Ω' : Type*}

instance : Mul (SignedPerm Ω) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun j => xor (g.sign (h.perm j)) (h.sign j)⟩⟩

instance : One (SignedPerm Ω) := ⟨⟨1, fun _ => false⟩⟩

instance : Inv (SignedPerm Ω) := ⟨fun g => ⟨g.perm⁻¹, fun i => g.sign (g.perm⁻¹ i)⟩⟩

@[simp] theorem mul_perm (g h : SignedPerm Ω) : (g * h).perm = g.perm * h.perm := rfl

@[simp] theorem mul_sign (g h : SignedPerm Ω) (j : Ω) :
    (g * h).sign j = xor (g.sign (h.perm j)) (h.sign j) := rfl

@[simp] theorem one_perm : (1 : SignedPerm Ω).perm = 1 := rfl

@[simp] theorem one_sign (j : Ω) : (1 : SignedPerm Ω).sign j = false := rfl

@[simp] theorem inv_perm (g : SignedPerm Ω) : g⁻¹.perm = g.perm⁻¹ := rfl

@[simp] theorem inv_sign (g : SignedPerm Ω) (i : Ω) : g⁻¹.sign i = g.sign (g.perm⁻¹ i) := rfl

/-- The signed permutations form a group, `Sym(Ω) ⋉ F₂^Ω` (II:1057). -/
instance : Group (SignedPerm Ω) where
  mul_assoc g h k := by
    ext j
    · rfl
    · simp
  one_mul g := by ext j <;> simp
  mul_one g := by ext j <;> simp
  inv_mul_cancel g := by ext j <;> simp

/-- The signed permutations of `Ω` as pairs. -/
def equivProd : SignedPerm Ω ≃ Equiv.Perm Ω × (Ω → Bool) where
  toFun g := (g.perm, g.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype Ω] [DecidableEq Ω] : Fintype (SignedPerm Ω) :=
  Fintype.ofEquiv _ equivProd.symm

instance [Fintype Ω] [DecidableEq Ω] : DecidableEq (SignedPerm Ω) :=
  equivProd.decidableEq

/-- The sign flip `-Id` (II:1029). -/
def negOne : SignedPerm Ω := ⟨1, fun _ => true⟩

/-- The `±1` diagonal with signs `s`. -/
def diag (s : Ω → Bool) : SignedPerm Ω := ⟨1, s⟩

/-- The action on a product of signed sets (II:3062–3069), whose matrix is the Kronecker
product. -/
def prod (g : SignedPerm Ω) (h : SignedPerm Ω') : SignedPerm (Ω × Ω') :=
  ⟨g.perm.prodCongr h.perm, fun p => xor (g.sign p.1) (h.sign p.2)⟩

/-- Transport along a bijection of the underlying sets. -/
def map (e : Ω ≃ Ω') (g : SignedPerm Ω) : SignedPerm Ω' := ⟨e.permCongr g.perm, g.sign ∘ e.symm⟩

theorem negOne_mul (g : SignedPerm Ω) : negOne * g = ⟨g.perm, fun j => !g.sign j⟩ := by
  ext j
  · rfl
  · simp [negOne]

/-- The sign flip is central. -/
theorem negOne_comm (g : SignedPerm Ω) : negOne * g = g * negOne := by
  ext j
  · simp [negOne]
  · simp [negOne]

/-- The matrix of a signed permutation: of its action on the anti-symmetric functions, in the
basis `B^-` (II:1049). -/
def toMatrix [DecidableEq Ω] (g : SignedPerm Ω) : Matrix Ω Ω ℂ := signedPermMatrix g.perm g.sign

section Matrix

variable [DecidableEq Ω] [DecidableEq Ω']

theorem toMatrix_apply (g : SignedPerm Ω) (i j : Ω) :
    g.toMatrix i j = if g.perm j = i then bitSign (g.sign j) else 0 := rfl

theorem toMatrix_one [Fintype Ω] : (1 : SignedPerm Ω).toMatrix = 1 := signedPermMatrix_one_one

theorem toMatrix_mul [Fintype Ω] (g h : SignedPerm Ω) :
    (g * h).toMatrix = g.toMatrix * h.toMatrix :=
  (signedPermMatrix_mul _ _ _ _).symm

/-- The matrix interpretation, a monoid homomorphism (II:1043–1053). -/
def toMatrixHom [Fintype Ω] : SignedPerm Ω →* Matrix Ω Ω ℂ where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

@[simp] theorem toMatrixHom_apply [Fintype Ω] (g : SignedPerm Ω) : toMatrixHom g = g.toMatrix :=
  rfl

/-- A signed permutation is determined by its matrix. -/
theorem toMatrix_injective : Function.Injective (toMatrix : SignedPerm Ω → Matrix Ω Ω ℂ) := by
  intro g h hgh
  have key : ∀ j, h.perm j = g.perm j ∧ h.sign j = g.sign j := by
    intro j
    have := congrFun (congrFun hgh (g.perm j)) j
    rw [toMatrix_apply, toMatrix_apply, if_pos rfl] at this
    by_cases hj : h.perm j = g.perm j
    · rw [if_pos hj] at this
      exact ⟨hj, bitSign_injective this.symm⟩
    · rw [if_neg hj] at this
      exact absurd this (bitSign_ne_zero _)
  ext j
  · exact (key j).1.symm
  · exact (key j).2.symm

theorem toMatrix_inj {g h : SignedPerm Ω} : g.toMatrix = h.toMatrix ↔ g = h :=
  toMatrix_injective.eq_iff

theorem toMatrix_inv (g : SignedPerm Ω) : g⁻¹.toMatrix = g.toMatrixᴴ :=
  (signedPermMatrix_conjTranspose _ _).symm

theorem toMatrix_negOne : (negOne : SignedPerm Ω).toMatrix = -1 := by
  rw [show (negOne : SignedPerm Ω).toMatrix = signedPermMatrix 1 (fun _ => true) from rfl,
    signedPermMatrix_one, ← diagonal_one, diagonal_neg]
  congr 1

theorem toMatrix_diag (s : Ω → Bool) : (diag s).toMatrix = diagonal fun i => bitSign (s i) :=
  signedPermMatrix_one s

theorem toMatrix_prod (g : SignedPerm Ω) (h : SignedPerm Ω') :
    (g.prod h).toMatrix = g.toMatrix ⊗ₖ h.toMatrix :=
  (signedPermMatrix_kronecker _ _ _ _).symm

theorem toMatrix_map (e : Ω ≃ Ω') (g : SignedPerm Ω) :
    (g.map e).toMatrix = reindex e e g.toMatrix :=
  (signedPermMatrix_reindex _ _ _).symm

theorem toMatrix_mul_conjTranspose [Fintype Ω] (g : SignedPerm Ω) :
    g.toMatrix * g.toMatrixᴴ = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

theorem toMatrix_conjTranspose_mul [Fintype Ω] (g : SignedPerm Ω) :
    g.toMatrixᴴ * g.toMatrix = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, inv_mul_cancel, toMatrix_one]

theorem toMatrix_mem_unitaryGroup [Fintype Ω] (g : SignedPerm Ω) :
    g.toMatrix ∈ Matrix.unitaryGroup Ω ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact g.toMatrix_mul_conjTranspose

theorem isDiag_toMatrix_iff (g : SignedPerm Ω) : g.toMatrix.IsDiag ↔ g.perm = 1 :=
  isDiag_signedPermMatrix_iff _ _

end Matrix

end SignedPerm

/-! ## Signed permutation matrices, as a property -/

section IsSignedPerm

variable {Ω Ω' : Type*} [DecidableEq Ω] [DecidableEq Ω'] {M N : Matrix Ω Ω ℂ}

theorem isSignedPerm_iff : IsSignedPerm M ↔ ∃ g : SignedPerm Ω, g.toMatrix = M :=
  ⟨fun ⟨σ, s, h⟩ => ⟨⟨σ, s⟩, h.symm⟩, fun ⟨g, h⟩ => ⟨g.perm, g.sign, h.symm⟩⟩

theorem SignedPerm.isSignedPerm_toMatrix (g : SignedPerm Ω) : IsSignedPerm g.toMatrix :=
  isSignedPerm_iff.2 ⟨g, rfl⟩

namespace IsSignedPerm

theorem one [Fintype Ω] : IsSignedPerm (1 : Matrix Ω Ω ℂ) :=
  isSignedPerm_iff.2 ⟨1, SignedPerm.toMatrix_one⟩

theorem mul [Fintype Ω] (hM : IsSignedPerm M) (hN : IsSignedPerm N) : IsSignedPerm (M * N) := by
  obtain ⟨g, rfl⟩ := isSignedPerm_iff.1 hM
  obtain ⟨h, rfl⟩ := isSignedPerm_iff.1 hN
  exact isSignedPerm_iff.2 ⟨g * h, SignedPerm.toMatrix_mul g h⟩

theorem neg (hM : IsSignedPerm M) : IsSignedPerm (-M) := by
  obtain ⟨σ, s, rfl⟩ := hM
  exact ⟨σ, _, neg_signedPermMatrix σ s⟩

theorem neg_one [Fintype Ω] : IsSignedPerm (-1 : Matrix Ω Ω ℂ) := one.neg

theorem conjTranspose (hM : IsSignedPerm M) : IsSignedPerm Mᴴ := by
  obtain ⟨σ, s, rfl⟩ := hM
  exact ⟨σ⁻¹, _, signedPermMatrix_conjTranspose σ s⟩

theorem conjTranspose_eq_transpose (hM : IsSignedPerm M) : Mᴴ = Mᵀ := by
  obtain ⟨σ, s, rfl⟩ := hM
  exact signedPermMatrix_conjTranspose_eq_transpose σ s

theorem transpose (hM : IsSignedPerm M) : IsSignedPerm Mᵀ :=
  hM.conjTranspose_eq_transpose ▸ hM.conjTranspose

theorem diagonal (s : Ω → Bool) : IsSignedPerm (diagonal fun i => bitSign (s i)) :=
  ⟨1, s, (signedPermMatrix_one s).symm⟩

theorem kronecker {M' : Matrix Ω' Ω' ℂ} (hM : IsSignedPerm M) (hM' : IsSignedPerm M') :
    IsSignedPerm (M ⊗ₖ M') := by
  obtain ⟨σ, s, rfl⟩ := hM
  obtain ⟨τ, t, rfl⟩ := hM'
  exact ⟨_, _, signedPermMatrix_kronecker σ s τ t⟩

theorem reindex (e : Ω ≃ Ω') (hM : IsSignedPerm M) : IsSignedPerm (Matrix.reindex e e M) := by
  obtain ⟨σ, s, rfl⟩ := hM
  exact ⟨_, _, signedPermMatrix_reindex e σ s⟩

theorem conjTranspose_mul_self [Fintype Ω] (hM : IsSignedPerm M) : Mᴴ * M = 1 := by
  obtain ⟨g, rfl⟩ := isSignedPerm_iff.1 hM
  exact g.toMatrix_conjTranspose_mul

theorem mul_conjTranspose_self [Fintype Ω] (hM : IsSignedPerm M) : M * Mᴴ = 1 := by
  obtain ⟨g, rfl⟩ := isSignedPerm_iff.1 hM
  exact g.toMatrix_mul_conjTranspose

theorem mem_unitaryGroup [Fintype Ω] (hM : IsSignedPerm M) : M ∈ Matrix.unitaryGroup Ω ℂ :=
  Matrix.mem_unitaryGroup_iff.2 hM.mul_conjTranspose_self

/-- **An involutive signed permutation matrix is self-adjoint**: it is unitary and its own
inverse. -/
theorem isHermitian [Fintype Ω] (hM : IsSignedPerm M) (h : M * M = 1) : M.IsHermitian := by
  change Mᴴ = M
  calc Mᴴ = Mᴴ * (M * M) := by rw [h, Matrix.mul_one]
    _ = (Mᴴ * M) * M := (Matrix.mul_assoc _ _ _).symm
    _ = M := by rw [hM.conjTranspose_mul_self, Matrix.one_mul]

/-- A diagonal signed permutation matrix is a `±1` diagonal. -/
theorem isDiag_iff (hM : IsSignedPerm M) :
    M.IsDiag ↔ ∃ s : Ω → Bool, M = Matrix.diagonal fun i => bitSign (s i) := by
  obtain ⟨σ, s, rfl⟩ := hM
  rw [isDiag_signedPermMatrix_iff]
  constructor
  · rintro rfl
    exact ⟨s, signedPermMatrix_one s⟩
  · rintro ⟨t, ht⟩
    rw [← signedPermMatrix_one] at ht
    have := @SignedPerm.toMatrix_injective Ω _ ⟨σ, s⟩ ⟨1, t⟩ ht
    exact congrArg SignedPerm.perm this

end IsSignedPerm

end IsSignedPerm

end MIPRE.Tailored

end


