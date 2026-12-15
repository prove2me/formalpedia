-- Prove2me | Definitions.hex_26.hex_f0.Def_NCTBatch028
-- name    : NCTBatch028
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:02:15.913729+00:00
-- url     : https://prove2.me/theorems/26f079b4-69e6-5441-b552-fa919a25bc19
-- title:
--   Finite descriptions of verifier computations and repeated games
-- statement:
--   A verifier computation uses explicit configurations of a deterministic multitape machine, together with a bounded-step transition relation. Clause encodings describe Boolean tests. The formulas for matrix units and products over finite families express the tensor construction used for repeated games.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.Cnf, MIPRE.Cslib.Foundations.Data.RelatesInSteps, MIPRE.Foundations.Repeat.Dom, MIPRE.Foundations.MatUnits, MIPRE.Foundations.TensorFamily.

import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Language
import Mathlib.Data.Sign.Defs
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.SAT.Cnf -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# 3SAT and decoupled 5SAT formulas

Literals, clauses and satisfaction, for the succinct Cook–Levin theorem
(`planning/succinct-cook-levin.md`). A 3SAT formula is a *set* of clauses, each of exactly
three literals (a clause of fewer literals repeats one: `x ∨ x ∨ x`), and a decoupled 5SAT
formula (`answer_reduction.tex`, "Decoupled 5SAT and its succinct descriptions") is a set
of clauses with one literal from each of five blocks of variables, evaluated on five
separate assignments. The literal `x^o` of the paper is `⟨x, o⟩`: positive when `o = true`.
-/

namespace MIPRE.SAT

/-- A literal: a variable and its sign (`pos = true` for `x`, `false` for `¬x`). -/
structure Lit (V : Type*) where
  var : V
  pos : Bool
  deriving DecidableEq

/-- The value of a literal under an assignment. -/
def Lit.eval {V : Type*} (w : V → Bool) (l : Lit V) : Bool := if l.pos then w l.var else !w l.var

/-- A 3SAT clause. -/
structure Clause3 (V : Type*) where
  l₁ : Lit V
  l₂ : Lit V
  l₃ : Lit V
  deriving DecidableEq

/-- The value of a clause. -/
def Clause3.eval {V : Type*} (w : V → Bool) (c : Clause3 V) : Bool :=
  c.l₁.eval w || c.l₂.eval w || c.l₃.eval w

/-- A 3SAT formula on the variables `V`: a set of clauses. -/
abbrev Cnf3 (V : Type*) := Set (Clause3 V)

/-- `w` satisfies every clause of `φ`. -/
def Cnf3.Sat {V : Type*} (φ : Cnf3 V) (w : V → Bool) : Prop := ∀ c ∈ φ, c.eval w = true

/-- A decoupled 5SAT clause: one literal from each of five blocks. -/
structure Clause5 (V₁ V₂ V₃ V₄ V₅ : Type*) where
  l₁ : Lit V₁
  l₂ : Lit V₂
  l₃ : Lit V₃
  l₄ : Lit V₄
  l₅ : Lit V₅

/-- The value of a decoupled clause on five assignments. -/
def Clause5.eval {V₁ V₂ V₃ V₄ V₅ : Type*} (w₁ : V₁ → Bool) (w₂ : V₂ → Bool) (w₃ : V₃ → Bool)
    (w₄ : V₄ → Bool) (w₅ : V₅ → Bool) (c : Clause5 V₁ V₂ V₃ V₄ V₅) : Bool :=
  c.l₁.eval w₁ || c.l₂.eval w₂ || c.l₃.eval w₃ || c.l₄.eval w₄ || c.l₅.eval w₅

/-- A decoupled 5SAT formula. -/
abbrev Cnf5 (V₁ V₂ V₃ V₄ V₅ : Type*) := Set (Clause5 V₁ V₂ V₃ V₄ V₅)

/-- The five assignments satisfy every clause of `φ`. -/
def Cnf5.Sat {V₁ V₂ V₃ V₄ V₅ : Type*} (φ : Cnf5 V₁ V₂ V₃ V₄ V₅) (w₁ : V₁ → Bool)
    (w₂ : V₂ → Bool) (w₃ : V₃ → Bool) (w₄ : V₄ → Bool) (w₅ : V₅ → Bool) : Prop :=
  ∀ c ∈ φ, c.eval w₁ w₂ w₃ w₄ w₅ = true

end MIPRE.SAT

end

/- MIPRE.Cslib.Foundations.Data.RelatesInSteps -/
/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

/-
Vendored from CSLib (https://github.com/leanprover/cslib), upstream file
  Cslib/Foundations/Data/RelatesInSteps.lean
at commit 3aa9d4416c185e0b9faeb72bbd65abe85b95dbcc (2026-08-03); fetched 2026-08-05.

CSLib cannot currently be a Lake dependency of this project: its MultiTape development
requires Lean >= v4.33.0-rc1, while this project pins v4.32.0. See
`planning/tm-infrastructure.md` (decision D1). Delete this copy and `require` CSLib once
the toolchains align.

Adaptations (the only differences from upstream):
* module-system markers removed: the `module` line, `public import` -> `import`, and the
  `section` line (replaced by the `set_option` lines below);
* `set_option autoImplicit true` / `set_option relaxedAutoImplicit true` added to restore
  the upstream Lean defaults (this project's lakefile disables both);
* `import Cslib.Init` dropped (only needed under the module system); in its stead,
  `import Mathlib.Data.Nat.Notation` added — upstream receives the `ℕ` notation through
  `Cslib.Init`, and `Mathlib.Logic.Relation` alone does not provide it.
-/






section

/-! # Relations Across Steps

This file defines `Relation.RelatesInSteps` (and `Relation.RelatesWithinSteps`).
These are inductively defines propositions that communicate whether a relation forms a
chain of length `n` (or at most `n`) between two elements.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

variable {α : Type*} {r : α → α → Prop} {a b c : α}

namespace Relation

/--
A relation `r` relates two elements of `α` in `n` steps
if there is a chain of `n` pairs `(t_i, t_{i+1})` such that `r t_i t_{i+1}` for each `i`,
starting from the first element and ending at the second.
-/
inductive RelatesInSteps (r : α → α → Prop) : α → α → ℕ → Prop
  | refl (a : α) : RelatesInSteps r a a 0
  | tail (t t' t'' : α) (n : ℕ) (h₁ : RelatesInSteps r t t' n) (h₂ : r t' t'') :
      RelatesInSteps r t t'' (n + 1)

theorem RelatesInSteps.reflTransGen (h : RelatesInSteps r a b n) : ReflTransGen r a b := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ h ih => exact .tail ih h

theorem ReflTransGen.relatesInSteps (h : ReflTransGen r a b) : ∃ n, RelatesInSteps r a b n := by
  induction h with
  | refl => exact ⟨0, .refl a⟩
  | tail _ _ ih =>
    obtain ⟨n, _⟩ := ih
    exact ⟨n + 1, by grind [RelatesInSteps]⟩

lemma RelatesInSteps.single {a b : α} (h : r a b) : RelatesInSteps r a b 1 :=
  tail a a b 0 (refl a) h

theorem RelatesInSteps.head (t t' t'' : α) (n : ℕ) (h₁ : r t t')
    (h₂ : RelatesInSteps r t' t'' n) : RelatesInSteps r t t'' (n+1) := by
  induction h₂ with
  | refl =>
    exact single h₁
  | tail _ _ n _ hcd hac =>
    exact tail _ _ _ (n + 1) hac hcd

@[elab_as_elim]
theorem RelatesInSteps.head_induction_on {motive : ∀ (a : α) (n : ℕ), RelatesInSteps r a b n → Prop}
    {a : α} {n : ℕ} (h : RelatesInSteps r a b n) (hrefl : motive b 0 (.refl b))
    (hhead : ∀ {a c n} (h' : r a c) (h : RelatesInSteps r c b n),
      motive c n h → motive a (n + 1) (h.head a c b n h')) :
    motive a n h := by
  induction h with
  | refl => exact hrefl
  | tail t' b' m hstep hrt'b' hstep_ih =>
    apply hstep_ih
    · exact hhead hrt'b' _ hrefl
    · exact fun h1 h2 ↦ hhead h1 (.tail _ t' b' _ h2 hrt'b')

lemma RelatesInSteps.zero {a b : α} (h : RelatesInSteps r a b 0) : a = b := by
  cases h
  rfl

@[simp]
lemma RelatesInSteps.zero_iff {a b : α} : RelatesInSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesInSteps.zero
  · intro rfl
    exact RelatesInSteps.refl a

lemma RelatesInSteps.trans {a b c : α} {n m : ℕ}
    (h₁ : RelatesInSteps r a b n) (h₂ : RelatesInSteps r b c m) :
    RelatesInSteps r a c (n + m) := by
  induction h₂ generalizing a n with
  | refl => simp [h₁]
  | tail t' t'' k hsteps hstep ih =>
    rw [← Nat.add_assoc]
    exact .tail _ t' t'' (n + k) (ih h₁) hstep

lemma RelatesInSteps.succ {n : ℕ} (h : RelatesInSteps r a b (n + 1)) :
    ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  cases h with
  | tail t' _ _ hsteps hstep => exact ⟨t', hsteps, hstep⟩

lemma RelatesInSteps.succ_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  constructor
  · exact RelatesInSteps.succ
  · rintro ⟨t', h_steps, h_red⟩
    exact .tail _ t' b n h_steps h_red

lemma RelatesInSteps.succ' {a b : α} : ∀ {n : ℕ}, RelatesInSteps r a b (n + 1) →
    ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  intro n h
  obtain ⟨t', hsteps, hstep⟩ := succ h
  cases n with
  | zero =>
    rw [zero_iff] at hsteps
    subst hsteps
    exact ⟨b, hstep, .refl _⟩
  | succ k' =>
    obtain ⟨t''', h_red''', h_steps'''⟩ := succ' hsteps
    exact ⟨t''', h_red''', .tail _ _ b k' h_steps''' hstep⟩

lemma RelatesInSteps.succ'_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  constructor
  · exact succ'
  · rintro ⟨t', h_red, h_steps⟩
    exact h_steps.head a t' b n h_red

/--
If `h : α → ℕ` increases by at most 1 on each step of `r`,
then the value of `h` at the output is at most `h` at the input plus the number of steps.
-/
lemma RelatesInSteps.apply_le_apply_add {a b : α} {m : ℕ} (hevals : RelatesInSteps r a b m)
    (h : α → ℕ) (h_step : ∀ a b, r a b → h b ≤ h a + 1) :
    h b ≤ h a + m := by
  induction hevals with
  | refl => simp
  | tail t' t'' k _ hstep ih =>
    have h_step' := h_step t' t'' hstep
    lia

/--
If `g` is a homomorphism from `r` to `r'` (i.e., it preserves the reduction relation),
then `RelatesInSteps` is preserved under `g`.
-/
lemma RelatesInSteps.map {α α' : Type*}
    {r : α → α → Prop} {r' : α' → α' → Prop}
    (g : α → α') (hg : ∀ a b, r a b → r' (g a) (g b))
    {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    RelatesInSteps r' (g a) (g b) n := by
  induction h with
  | refl => exact RelatesInSteps.refl (g _)
  | tail t' t'' m _ hstep ih =>
    exact .tail (g _) (g t') (g t'') m ih (hg t' t'' hstep)

/--
`RelatesWithinSteps` is a variant of `RelatesInSteps` that allows for a loose bound.
It states that `a` relates to `b` in *at most* `n` steps.
-/
def RelatesWithinSteps (r : α → α → Prop) (a b : α) (n : ℕ) : Prop :=
  ∃ m ≤ n, RelatesInSteps r a b m

/-- `RelatesInSteps` implies `RelatesWithinSteps` with the same bound. -/
lemma RelatesWithinSteps.of_relatesInSteps {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    RelatesWithinSteps r a b n :=
  ⟨n, Nat.le_refl n, h⟩

lemma RelatesWithinSteps.refl (a : α) : RelatesWithinSteps r a a 0 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.refl a)

lemma RelatesWithinSteps.single {a b : α} (h : r a b) : RelatesWithinSteps r a b 1 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.single h)

lemma RelatesWithinSteps.zero {a b : α} (h : RelatesWithinSteps r a b 0) : a = b := by
  obtain ⟨m, hm, hevals⟩ := h
  have : m = 0 := Nat.le_zero.mp hm
  subst this
  exact RelatesInSteps.zero hevals

@[simp]
lemma RelatesWithinSteps.zero_iff {a b : α} : RelatesWithinSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesWithinSteps.zero
  · intro h
    subst h
    exact RelatesWithinSteps.refl a

/-- Transitivity of `RelatesWithinSteps` in the sum of the step bounds. -/
@[trans]
lemma RelatesWithinSteps.trans {a b c : α} {n₁ n₂ : ℕ}
    (h₁ : RelatesWithinSteps r a b n₁) (h₂ : RelatesWithinSteps r b c n₂) :
    RelatesWithinSteps r a c (n₁ + n₂) := by
  obtain ⟨m₁, hm₁, hevals₁⟩ := h₁
  obtain ⟨m₂, hm₂, hevals₂⟩ := h₂
  use m₁ + m₂
  constructor
  · lia
  · exact RelatesInSteps.trans hevals₁ hevals₂

lemma RelatesWithinSteps.of_le {a b : α} {n₁ n₂ : ℕ}
    (h : RelatesWithinSteps r a b n₁) (hn : n₁ ≤ n₂) :
    RelatesWithinSteps r a b n₂ := by
  obtain ⟨m, hm, hevals⟩ := h
  exact ⟨m, Nat.le_trans hm hn, hevals⟩

/-- If `h : α → ℕ` increases by at most 1 on each step of `r`,
then the value of `h` at the output is at most `h` at the input plus the step bound. -/
lemma RelatesWithinSteps.apply_le_apply_add {a b : α} {m : ℕ} (hevals : RelatesWithinSteps r a b m)
    (h : α → ℕ) (h_step : ∀ a b, r a b → h b ≤ h a + 1)
    :
    h b ≤ h a + m := by
  obtain ⟨m, hm, hevals_m⟩ := hevals
  have := RelatesInSteps.apply_le_apply_add hevals_m h h_step
  lia

/--
If `g` is a homomorphism from `r` to `r'` (i.e., it preserves the reduction relation),
then `RelatesWithinSteps` is preserved under `g`.
-/
lemma RelatesWithinSteps.map {α α' : Type*} {r : α → α → Prop} {r' : α' → α' → Prop}
    (g : α → α') (hg : ∀ a b, r a b → r' (g a) (g b))
    {a b : α} {n : ℕ} (h : RelatesWithinSteps r a b n) :
    RelatesWithinSteps r' (g a) (g b) n := by
  obtain ⟨m, hm, hevals⟩ := h
  exact ⟨m, hm, RelatesInSteps.map g hg hevals⟩

end Relation

end

/- MIPRE.Foundations.Repeat.Dom -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Domination by a monomial in the parameters and the input size

The time bounds of the repeated verifier (`thm:parallel-repetition`) have the shape
`c (W + 1)^m X^{e (K + 1)}`: `W` a number dominating all the parameters at index `n` (the
argument `MIPRE.Repetition.arg`), `X = |d| + 1` the size of the input and `K` the input's
degree. `Dom W X K c m e v` says `v` is below such a monomial. The costs of the programs are
sums and products of quantities each of which is below `W`, below `X`, or a constant, and the
combinators here — `add`, `mul`, `pow`, `ofLeW`, `ofLeX`, `const` — assemble the exponents,
so that the final `c, m, e` are produced by the chain rather than computed by hand. The
exponent of `X` is counted in units of `K + 1`, so that a bound `X^{e (K + 1)}` with `e`
independent of `K` is what comes out, as the degree clause of the theorem needs.
-/

namespace MIPRE.Repeat

/-- `v ≤ c (W + 1)^m X^{e (K + 1)}`. -/
def Dom (W X K c m e v : ℕ) : Prop := v ≤ c * (W + 1) ^ m * X ^ (e * (K + 1))

namespace Dom

variable {W X K : ℕ}

theorem le {c m e v : ℕ} (h : Dom W X K c m e v) : v ≤ c * (W + 1) ^ m * X ^ (e * (K + 1)) := h

theorem of_le {c m e v v' : ℕ} (h : Dom W X K c m e v) (hv : v' ≤ v) : Dom W X K c m e v' :=
  hv.trans h

theorem const (c : ℕ) : Dom W X K c 0 0 c := by simp [Dom]

theorem ofLeW {v : ℕ} (h : v ≤ W) : Dom W X K 1 1 0 v := by simp [Dom]; omega

/-- An affine function of `W` is dominated by `(a + b)(W + 1)`. -/
theorem ofAffine {a b v : ℕ} (h : v ≤ a * W + b) : Dom W X K (a + b) 1 0 v := by
  simp only [Dom, pow_one, zero_mul, pow_zero, mul_one]
  nlinarith

/-- An affine function of `X` is dominated by `(a + b) X^{K+1}`. -/
theorem ofAffineX (hX : 1 ≤ X) {a b v : ℕ} (h : v ≤ a * X + b) : Dom W X K (a + b) 0 1 v := by
  simp only [Dom, pow_zero, mul_one, one_mul]
  have h1 : X ≤ X ^ (K + 1) := Nat.le_self_pow (by omega) X
  have h2 : b ≤ b * X := Nat.le_mul_of_pos_right b hX
  nlinarith

theorem ofLeX (hX : 1 ≤ X) {v : ℕ} (h : v ≤ X) : Dom W X K 1 0 1 v := by
  simp only [Dom, one_mul, pow_zero, one_mul]
  exact h.trans (Nat.le_self_pow (by omega) X)

theorem mono (hX : 1 ≤ X) {c c' m m' e e' v : ℕ} (h : Dom W X K c m e v) (hc : c ≤ c') (hm : m ≤ m')
    (he : e ≤ e') : Dom W X K c' m' e' v := by
  unfold Dom at h ⊢
  refine h.trans ?_
  gcongr <;> first | omega | exact Nat.mul_le_mul_right _ he

theorem add (hX : 1 ≤ X) {c₁ c₂ m₁ m₂ e₁ e₂ v₁ v₂ : ℕ} (h₁ : Dom W X K c₁ m₁ e₁ v₁)
    (h₂ : Dom W X K c₂ m₂ e₂ v₂) : Dom W X K (c₁ + c₂) (max m₁ m₂) (max e₁ e₂) (v₁ + v₂) := by
  have h₁' := h₁.mono hX (c' := c₁) (m' := max m₁ m₂) (e' := max e₁ e₂) le_rfl (le_max_left _ _)
    (le_max_left _ _)
  have h₂' := h₂.mono hX (c' := c₂) (m' := max m₁ m₂) (e' := max e₁ e₂) le_rfl (le_max_right _ _)
    (le_max_right _ _)
  unfold Dom at h₁' h₂' ⊢
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem mul {c₁ c₂ m₁ m₂ e₁ e₂ v₁ v₂ : ℕ} (h₁ : Dom W X K c₁ m₁ e₁ v₁) (h₂ : Dom W X K c₂ m₂ e₂ v₂) :
    Dom W X K (c₁ * c₂) (m₁ + m₂) (e₁ + e₂) (v₁ * v₂) := by
  unfold Dom at h₁ h₂ ⊢
  calc v₁ * v₂ ≤ (c₁ * (W + 1) ^ m₁ * X ^ (e₁ * (K + 1))) * (c₂ * (W + 1) ^ m₂ * X ^ (e₂ * (K + 1))) :=
        Nat.mul_le_mul h₁ h₂
    _ = c₁ * c₂ * (W + 1) ^ (m₁ + m₂) * X ^ ((e₁ + e₂) * (K + 1)) := by
        rw [pow_add, Nat.add_mul, pow_add]; ring

theorem pow {c m e v : ℕ} (h : Dom W X K c m e v) (p : ℕ) :
    Dom W X K (c ^ p) (m * p) (e * p) (v ^ p) := by
  induction p with
  | zero => simpa using const 1
  | succ p ih =>
    have := ih.mul h
    simpa [pow_succ, Nat.mul_succ] using this

/-- `X^K` itself: one unit of the exponent. -/
theorem powK (hX : 1 ≤ X) : Dom W X K 1 0 1 (X ^ K) := by
  simp only [Dom, one_mul, pow_zero]
  exact Nat.pow_le_pow_right hX (by omega)

end Dom

end MIPRE.Repeat

end

/- MIPRE.Foundations.MatUnits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# Unital dyadic matrix units

The orthonormalization step of the C6b port (`planning/c6b-plan.md`, §1, item 2) applies only in
algebras without nonzero abelian projections, and the class of models it is run in is cut out by a
purely algebraic condition that excludes them: unital `2ⁿ × 2ⁿ` matrix units for every `n`
(`reports/c6b-paper-proofs.md`, §3). This file is that condition and its algebra; the trace
estimate that turns it into the absence of abelian projections is
`MIPRE/Foundations/DyadicPair.lean`.

* **`IsMatUnits e`**: a family `e : ι → ι → A` of a `⋆`-ring is a system of unital matrix units,
  `eᵢⱼ eₗₘ = [j = l] eᵢₘ`, `eᵢⱼ⋆ = eⱼᵢ`, `∑ᵢ eᵢᵢ = 1`.
* **`HasDyadicUnits A`**: `A` has unital matrix units indexed by `Fin n → Fin 2`, for every `n`.
  Indexing by bit strings, rather than by `Fin (2 ^ n)`, is what makes the tensor-product
  construction below a plain recursion.
* **Transports.** The condition passes along unital `⋆`-homomorphisms (`HasDyadicUnits.map`), to
  the opposite ring (`.op`, transposing), to square matrices over the ring (`.matrix`, as
  scalar diagonals: the first player's algebra of an ancilla extension `M.expand e`) and to
  products (`.prod`).
* **Pauli sites.** A `⋆`-algebra with a self-adjoint anticommuting pair of symmetries `(xₖ, zₖ)` at
  each site `k : ℕ`, pairs at distinct sites commuting (`PauliSites`), has dyadic units
  (`PauliSites.hasDyadicUnits`): the single-site units are `xᵃ p xᵇ` with `p = (1 + z)/2`, and
  the `2ⁿ × 2ⁿ` units are their products over the sites `0, …, n - 1`. This is how the twisted
  Pauli algebra of the value lemma's amplification gets its units.
-/

namespace MIPRE

/-! ## Unital matrix units -/

/-- **Unital matrix units** (`def:dyadic-units`) in a `⋆`-ring, indexed by a finite type `ι`:
`eᵢⱼ eₗₘ = [j = l] eᵢₘ`, `eᵢⱼ⋆ = eⱼᵢ` and `∑ᵢ eᵢᵢ = 1`. -/
structure IsMatUnits {A : Type*} [Ring A] [StarRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ι → A) : Prop where
  /-- The multiplication rule `eᵢⱼ eₗₘ = [j = l] eᵢₘ`. -/
  mul : ∀ i j l m, e i j * e l m = if j = l then e i m else 0
  /-- The adjoint rule `eᵢⱼ⋆ = eⱼᵢ`. -/
  star_eq : ∀ i j, star (e i j) = e j i
  /-- The units are unital: `∑ᵢ eᵢᵢ = 1`. -/
  sum_diag : ∑ i, e i i = 1

namespace IsMatUnits

variable {A : Type*} [Ring A] [StarRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {e : ι → ι → A}

/-- `eᵢⱼ eⱼₘ = eᵢₘ`. -/
theorem mul_cancel (he : IsMatUnits e) (i j m : ι) : e i j * e j m = e i m := by
  rw [he.mul, if_pos rfl]

/-- **Matrix units pass along a unital `⋆`-homomorphism** (`lem:dyadic-units-closure`). -/
theorem map (he : IsMatUnits e) {B F : Type*} [Ring B] [StarRing B] [FunLike F A B]
    [RingHomClass F A B] [StarHomClass F A B] (φ : F) : IsMatUnits fun i j => φ (e i j) where
  mul i j l m := by rw [← map_mul, he.mul]; split_ifs <;> simp
  star_eq i j := by rw [← map_star, he.star_eq]
  sum_diag := by rw [← map_sum, he.sum_diag, map_one]

/-- **Transposed matrix units in the opposite ring** (`lem:dyadic-units-closure`):
`eᵢⱼ ↦ op eⱼᵢ`. -/
theorem op (he : IsMatUnits e) : IsMatUnits fun i j => MulOpposite.op (e j i) where
  mul i j l m := by
    rw [← MulOpposite.op_mul, he.mul]
    by_cases h : j = l
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, MulOpposite.op_zero]
  star_eq i j := by rw [← MulOpposite.op_star, he.star_eq]
  sum_diag := by rw [← Finset.op_sum, he.sum_diag, MulOpposite.op_one]

/-- **Scalar-diagonal amplification** (`lem:dyadic-units-closure`): `eᵢⱼ ↦ diag(eᵢⱼ, …, eᵢⱼ)` in
the `α × α` matrices. -/
theorem diagonal (he : IsMatUnits e) (α : Type*) [Fintype α] [DecidableEq α] :
    IsMatUnits fun i j => Matrix.diagonal fun _ : α => e i j where
  mul i j l m := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [he.mul]
    split_ifs <;> simp
  star_eq i j := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Pi.star_def, he.star_eq]
  sum_diag := by
    rw [← Matrix.diagonal_one]
    ext a b
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [he.sum_diag]
    · simp

/-- **Componentwise matrix units in a product** (`lem:dyadic-units-closure`):
`eᵢⱼ ↦ (eᵢⱼ, fᵢⱼ)`. -/
theorem prod (he : IsMatUnits e) {B : Type*} [Ring B] [StarRing B] {f : ι → ι → B}
    (hf : IsMatUnits f) : IsMatUnits fun i j => (e i j, f i j) where
  mul i j l m := by rw [Prod.mk_mul_mk, he.mul, hf.mul]; split_ifs <;> rfl
  star_eq i j := by rw [Prod.star_def]; simp only [he.star_eq, hf.star_eq]
  sum_diag := by
    rw [Prod.ext_iff]
    simp only [Prod.fst_sum, Prod.snd_sum, he.sum_diag, hf.sum_diag, Prod.fst_one, Prod.snd_one,
      and_self]

end IsMatUnits

/-! ## Dyadic matrix units -/

/-- **Unital dyadic matrix units** (`def:dyadic-units`): a `⋆`-ring has unital matrix units of size
`2ⁿ` for every `n`, indexed by the bit strings `Fin n → Fin 2`. -/
def HasDyadicUnits (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ n : ℕ, ∃ e : (Fin n → Fin 2) → (Fin n → Fin 2) → A, IsMatUnits e

namespace HasDyadicUnits

variable {A : Type*} [Ring A] [StarRing A]

/-- **Dyadic units pass along a unital `⋆`-homomorphism** (`lem:dyadic-units-closure`). -/
theorem map (h : HasDyadicUnits A) {B F : Type*} [Ring B] [StarRing B] [FunLike F A B]
    [RingHomClass F A B] [StarHomClass F A B] (φ : F) : HasDyadicUnits B :=
  fun n => by obtain ⟨e, he⟩ := h n; exact ⟨_, he.map φ⟩

/-- **Dyadic units pass to the opposite ring** (`lem:dyadic-units-closure`). -/
theorem op (h : HasDyadicUnits A) : HasDyadicUnits Aᵐᵒᵖ :=
  fun n => by obtain ⟨e, he⟩ := h n; exact ⟨_, he.op⟩

/-- **Dyadic units pass to square matrices over the ring** (`lem:dyadic-units-closure`), as scalar
diagonals. -/
theorem matrix (h : HasDyadicUnits A) (α : Type*) [Fintype α] [DecidableEq α] :
    HasDyadicUnits (Matrix α α A) :=
  fun n => by obtain ⟨e, he⟩ := h n; exact ⟨_, he.diagonal α⟩

/-- **Dyadic units pass to products** (`lem:dyadic-units-closure`), componentwise. -/
theorem prod (h : HasDyadicUnits A) {B : Type*} [Ring B] [StarRing B] (hB : HasDyadicUnits B) :
    HasDyadicUnits (A × B) := fun n => by
  obtain ⟨e, he⟩ := h n
  obtain ⟨f, hf⟩ := hB n
  exact ⟨_, he.prod hf⟩

end HasDyadicUnits

/-! ## Dyadic units from Pauli sites -/

/-- **Pauli sites** (`lem:pauli-sites-units`) in a `⋆`-ring: at each site `k : ℕ` a self-adjoint
anticommuting pair of symmetries `(x k, z k)`, the pairs at distinct sites commuting. -/
structure PauliSites (R : Type*) [Ring R] [StarRing R] where
  /-- The `X` symmetry at each site. -/
  x : ℕ → R
  /-- The `Z` symmetry at each site. -/
  z : ℕ → R
  /-- `xₖ² = 1`. -/
  x_mul_self : ∀ k, x k * x k = 1
  /-- `zₖ² = 1`. -/
  z_mul_self : ∀ k, z k * z k = 1
  /-- `xₖ` and `zₖ` anticommute. -/
  z_mul_x : ∀ k, z k * x k = -(x k * z k)
  /-- `xₖ` is self-adjoint. -/
  star_x : ∀ k, star (x k) = x k
  /-- `zₖ` is self-adjoint. -/
  star_z : ∀ k, star (z k) = z k
  /-- The `X` symmetries at distinct sites commute. -/
  commute_x_x : ∀ k l, k ≠ l → Commute (x k) (x l)
  /-- The `X` and `Z` symmetries at distinct sites commute. -/
  commute_x_z : ∀ k l, k ≠ l → Commute (x k) (z l)
  /-- The `Z` symmetries at distinct sites commute. -/
  commute_z_z : ∀ k l, k ≠ l → Commute (z k) (z l)

namespace PauliSites

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (S : PauliSites R)

/-- The projection `pₖ = (1 + zₖ)/2`. -/
noncomputable def proj (k : ℕ) : R := (2⁻¹ : ℂ) • (1 + S.z k)

/-- The power `xₖᵃ`, for a bit `a`. -/
def xpow (k : ℕ) (a : Fin 2) : R := if a = 0 then 1 else S.x k

/-- **The single-site matrix units** `xₖᵃ pₖ xₖᵇ`. -/
noncomputable def unit (k : ℕ) (a b : Fin 2) : R := S.xpow k a * S.proj k * S.xpow k b

omit [StarModule ℂ R] in
/-- `pₖ` is idempotent. -/
theorem proj_mul_self (k : ℕ) : S.proj k * S.proj k = S.proj k := by
  simp only [proj, smul_mul_smul, add_mul, mul_add, one_mul, mul_one, S.z_mul_self]
  module

/-- `pₖ` is self-adjoint. -/
theorem star_proj (k : ℕ) : star (S.proj k) = S.proj k := by
  simp [proj, star_add, S.star_z]

omit [StarModule ℂ R] in
/-- Conjugating by `xₖ` exchanges `pₖ` and `1 - pₖ`. -/
theorem x_mul_proj_mul_x (k : ℕ) : S.x k * S.proj k * S.x k = 1 - S.proj k := by
  have hxzx : S.x k * S.z k * S.x k = -S.z k := by
    rw [mul_assoc, S.z_mul_x, mul_neg, ← mul_assoc, S.x_mul_self, one_mul]
  simp only [proj, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, S.x_mul_self, hxzx]
  module

omit [StarModule ℂ R] in
/-- `pₖ xₖ pₖ = 0`. -/
theorem proj_mul_x_mul_proj (k : ℕ) : S.proj k * S.x k * S.proj k = 0 := by
  calc S.proj k * S.x k * S.proj k = S.x k * (S.x k * S.proj k * S.x k) * S.proj k := by
        simp only [← mul_assoc, S.x_mul_self, one_mul]
    _ = 0 := by
        rw [x_mul_proj_mul_x, mul_assoc, sub_mul, one_mul, S.proj_mul_self, sub_self, mul_zero]

omit [Algebra ℂ R] [StarModule ℂ R] in
/-- `(xₖᵃ)² = 1`. -/
theorem xpow_mul_self (k : ℕ) (a : Fin 2) : S.xpow k a * S.xpow k a = 1 := by
  unfold xpow; split_ifs <;> simp [S.x_mul_self]

omit [Algebra ℂ R] [StarModule ℂ R] in
/-- `xₖᵃ xₖᵇ = xₖ` for distinct bits. -/
theorem xpow_mul_xpow_of_ne (k : ℕ) {a b : Fin 2} (h : a ≠ b) :
    S.xpow k a * S.xpow k b = S.x k := by
  unfold xpow
  split_ifs with ha hb hb
  · exact absurd (ha.trans hb.symm) h
  · simp
  · simp
  · exfalso; omega

omit [Algebra ℂ R] [StarModule ℂ R] in
/-- `xₖᵃ` is self-adjoint. -/
theorem star_xpow (k : ℕ) (a : Fin 2) : star (S.xpow k a) = S.xpow k a := by
  unfold xpow; split_ifs <;> simp [S.star_x]

omit [StarModule ℂ R] in
/-- The multiplication rule of the single-site units. -/
theorem unit_mul (k : ℕ) (a b c d : Fin 2) :
    S.unit k a b * S.unit k c d = if b = c then S.unit k a d else 0 := by
  unfold unit
  have e : S.xpow k a * S.proj k * S.xpow k b * (S.xpow k c * S.proj k * S.xpow k d) =
      S.xpow k a * (S.proj k * (S.xpow k b * S.xpow k c) * S.proj k) * S.xpow k d := by
    simp only [mul_assoc]
  rw [e]
  split_ifs with h
  · subst h; rw [xpow_mul_self, mul_one, proj_mul_self]
  · rw [xpow_mul_xpow_of_ne _ _ h, proj_mul_x_mul_proj, mul_zero, zero_mul]

/-- The adjoint rule of the single-site units. -/
theorem star_unit (k : ℕ) (a b : Fin 2) : star (S.unit k a b) = S.unit k b a := by
  simp [unit, star_mul, star_xpow, star_proj, mul_assoc]

omit [StarModule ℂ R] in
/-- The single-site units are unital: `pₖ + xₖ pₖ xₖ = 1`. -/
theorem sum_unit_diag (k : ℕ) : ∑ a, S.unit k a a = 1 := by
  have h0 : S.unit k 0 0 = S.proj k := by simp [unit, xpow]
  have h1 : S.unit k 1 1 = S.x k * S.proj k * S.x k := by simp [unit, xpow]
  rw [Fin.sum_univ_two, h0, h1, x_mul_proj_mul_x, add_sub_cancel]

/-- **The single-site units are unital `2 × 2` matrix units.** -/
theorem isMatUnits_unit (k : ℕ) : IsMatUnits (S.unit k) :=
  ⟨S.unit_mul k, S.star_unit k, S.sum_unit_diag k⟩

omit [StarModule ℂ R] in
/-- `xₖ` commutes with the projection at another site. -/
theorem commute_x_proj {k l : ℕ} (h : k ≠ l) : Commute (S.x k) (S.proj l) :=
  ((Commute.one_right _).add_right (S.commute_x_z k l h)).smul_right _

omit [StarModule ℂ R] in
/-- `zₖ` commutes with the projection at another site. -/
theorem commute_z_proj {k l : ℕ} (h : k ≠ l) : Commute (S.z k) (S.proj l) :=
  ((Commute.one_right _).add_right (S.commute_z_z k l h)).smul_right _

omit [StarModule ℂ R] in
/-- The projections at distinct sites commute. -/
theorem commute_proj_proj {k l : ℕ} (h : k ≠ l) : Commute (S.proj k) (S.proj l) :=
  ((Commute.one_left _).add_left (S.commute_z_proj h)).smul_left _

omit [Algebra ℂ R] [StarModule ℂ R] in
/-- The powers of `x` at distinct sites commute. -/
theorem commute_xpow_xpow {k l : ℕ} (h : k ≠ l) (a b : Fin 2) :
    Commute (S.xpow k a) (S.xpow l b) := by
  unfold xpow; split_ifs
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact S.commute_x_x k l h

omit [StarModule ℂ R] in
/-- A power of `xₖ` commutes with the projection at another site. -/
theorem commute_xpow_proj {k l : ℕ} (h : k ≠ l) (a : Fin 2) :
    Commute (S.xpow k a) (S.proj l) := by
  unfold xpow; split_ifs
  · exact Commute.one_left _
  · exact S.commute_x_proj h

omit [StarModule ℂ R] in
/-- The single-site units at distinct sites commute. -/
theorem commute_unit {k l : ℕ} (h : k ≠ l) (a b c d : Fin 2) :
    Commute (S.unit k a b) (S.unit l c d) := by
  have h1 : ∀ u, Commute u (S.xpow l c) → Commute u (S.proj l) → Commute u (S.xpow l d) →
      Commute u (S.unit l c d) := fun u h1 h2 h3 => (h1.mul_right h2).mul_right h3
  refine ((h1 _ ?_ ?_ ?_).mul_left (h1 _ ?_ ?_ ?_)).mul_left (h1 _ ?_ ?_ ?_)
  all_goals first
    | exact S.commute_xpow_xpow h _ _
    | exact S.commute_xpow_proj h _
    | exact (S.commute_xpow_proj (Ne.symm h) _).symm
    | exact S.commute_proj_proj h

/-- **The `2ⁿ × 2ⁿ` matrix units** on the sites `0, …, n - 1`: `e_{ij} = ∏ₖ unit k (iₖ) (jₖ)`, the
bit at index `0` read at site `n - 1`. -/
noncomputable def units : (n : ℕ) → (Fin n → Fin 2) → (Fin n → Fin 2) → R
  | 0, _, _ => 1
  | n + 1, i, j => S.unit n (i 0) (j 0) * units n (Fin.tail i) (Fin.tail j)

omit [StarModule ℂ R] in
/-- A single-site unit at site `m` commutes with the units on the sites below `n ≤ m`. -/
theorem commute_unit_units : ∀ n m, n ≤ m → ∀ (a b : Fin 2) (i j : Fin n → Fin 2),
    Commute (S.unit m a b) (S.units n i j)
  | 0, _, _, _, _, _, _ => Commute.one_right _
  | n + 1, m, hm, a, b, i, j =>
    (S.commute_unit (by omega) _ _ _ _).mul_right (commute_unit_units n m (by omega) a b _ _)

private theorem fin_tuple_eq_iff {n : ℕ} (j k : Fin (n + 1) → Fin 2) :
    j = k ↔ j 0 = k 0 ∧ Fin.tail j = Fin.tail k := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    rw [← Fin.cons_self_tail j, ← Fin.cons_self_tail k, h0, ht]

omit [StarModule ℂ R] in
/-- The multiplication rule of the `2ⁿ × 2ⁿ` units. -/
theorem units_mul : ∀ (n : ℕ) (i j k l : Fin n → Fin 2),
    S.units n i j * S.units n k l = if j = k then S.units n i l else 0
  | 0, i, j, k, l => by simp [units, Subsingleton.elim j k]
  | n + 1, i, j, k, l => by
    have hc : S.units n (Fin.tail i) (Fin.tail j) * S.unit n (k 0) (l 0) =
        S.unit n (k 0) (l 0) * S.units n (Fin.tail i) (Fin.tail j) :=
      (S.commute_unit_units n n le_rfl _ _ _ _).eq.symm
    calc S.units (n + 1) i j * S.units (n + 1) k l
        = S.unit n (i 0) (j 0) * (S.units n (Fin.tail i) (Fin.tail j) * S.unit n (k 0) (l 0)) *
            S.units n (Fin.tail k) (Fin.tail l) := by simp only [units, mul_assoc]
      _ = (S.unit n (i 0) (j 0) * S.unit n (k 0) (l 0)) *
            (S.units n (Fin.tail i) (Fin.tail j) * S.units n (Fin.tail k) (Fin.tail l)) := by
          rw [hc]; simp only [mul_assoc]
      _ = _ := by
          rw [S.unit_mul, units_mul n]
          by_cases h0 : j 0 = k 0 <;> by_cases ht : Fin.tail j = Fin.tail k <;>
            simp [h0, ht, units, fin_tuple_eq_iff j k]

/-- The adjoint rule of the `2ⁿ × 2ⁿ` units. -/
theorem star_units : ∀ (n : ℕ) (i j : Fin n → Fin 2), star (S.units n i j) = S.units n j i
  | 0, _, _ => by simp [units]
  | n + 1, i, j => by
    simp only [units, star_mul, star_units n, S.star_unit]
    exact (S.commute_unit_units n n le_rfl _ _ _ _).eq.symm

omit [StarModule ℂ R] in
/-- The `2ⁿ × 2ⁿ` units are unital. -/
theorem sum_units_diag : ∀ n : ℕ, ∑ i, S.units n i i = 1
  | 0 => by simp [units]
  | n + 1 => by
    have ht : ∀ (a : Fin 2) (t : Fin n → Fin 2),
        Fin.tail ((Fin.consEquiv fun _ => Fin 2) (a, t)) = t := fun _ _ => rfl
    rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, units, Fin.cons_zero, ht]
    rw [← Finset.sum_mul_sum, S.sum_unit_diag, sum_units_diag n, one_mul]

/-- **The `2ⁿ × 2ⁿ` units of Pauli sites are unital matrix units.** -/
theorem isMatUnits_units (n : ℕ) : IsMatUnits (S.units n) :=
  ⟨S.units_mul n, S.star_units n, S.sum_units_diag n⟩

include S in
/-- **A `⋆`-algebra with Pauli sites has unital dyadic matrix units** (`lem:pauli-sites-units`). -/
theorem hasDyadicUnits : HasDyadicUnits R := fun n => ⟨S.units n, S.isMatUnits_units n⟩

end PauliSites

end MIPRE

end

/- MIPRE.Foundations.TensorFamily -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# The Kronecker product of a family of matrices

The `k`-fold tensor product `M₁ ⊗ ⋯ ⊗ M_k` of matrices on `ℂ^ι`, as a matrix on
`ℂ^{Fin k → ι}`: `(⊗ᵢ Mᵢ) v w = ∏ᵢ Mᵢ (v i) (w i)`. This is what the `k`-fold tensor power of a
strategy measures with (`MIPRE.SyncStrategy.tensorPow`, `Background/Repetition/TensorPower.lean`),
and the four facts about it that the value and PCC computations use: it is multiplicative
(`tensorFamily_mul`), compatible with the adjoint (`tensorFamily_conjTranspose`), sends the
constant family `1` to `1` (`tensorFamily_one`), sums coordinatewise (`sum_tensorFamily`) and
has trace the product of the traces (`trace_tensorFamily`). All are `Fintype.prod_sum`, the
distributivity of a product of sums over `Fin k` into a sum over `Fin k → ι`.

Mathlib's `Matrix.kronecker` is the binary case with the product index `ι × ι`; the family
form is more convenient than iterating it, because `Fin k → ι` needs no reassociation.
-/

namespace MIPRE

open Matrix

variable {k : ℕ} {ι : Type*}

/-- The tensor product `⊗ᵢ Mᵢ` of a family of matrices, as a matrix indexed by `Fin k → ι`. -/
def tensorFamily (M : Fin k → Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun v w => ∏ i, M i (v i) (w i)

@[simp] theorem tensorFamily_apply (M : Fin k → Matrix ι ι ℂ) (v w : Fin k → ι) :
    tensorFamily M v w = ∏ i, M i (v i) (w i) := rfl

theorem tensorFamily_mul [Fintype ι] (M N : Fin k → Matrix ι ι ℂ) :
    tensorFamily M * tensorFamily N = tensorFamily fun i => M i * N i := by
  ext v w
  simp only [Matrix.mul_apply, tensorFamily_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm

theorem tensorFamily_conjTranspose (M : Fin k → Matrix ι ι ℂ) :
    (tensorFamily M)ᴴ = tensorFamily fun i => (M i)ᴴ := by
  ext v w
  simp only [Matrix.conjTranspose_apply, tensorFamily_apply, star_prod]

theorem tensorFamily_one [DecidableEq ι] : tensorFamily (fun _ : Fin k => (1 : Matrix ι ι ℂ)) = 1 := by
  ext v w
  simp only [tensorFamily_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_imp_iff]
  by_cases h : v = w
  · subst h; simp
  · have h' : ¬ ∀ i, v i = w i := fun h' => h (funext h')
    simp [h, h']

theorem trace_tensorFamily [Fintype ι] (M : Fin k → Matrix ι ι ℂ) :
    (tensorFamily M).trace = ∏ i, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorFamily_apply]
  rw [Fintype.prod_sum]

theorem sum_tensorFamily {A : Type*} [Fintype A] (M : Fin k → A → Matrix ι ι ℂ) :
    ∑ a : Fin k → A, tensorFamily (fun i => M i (a i)) = tensorFamily fun i => ∑ a, M i a := by
  ext v w
  simp only [Matrix.sum_apply, tensorFamily_apply]
  rw [Fintype.prod_sum]

/-- The tensor product of a family of idempotents is idempotent. -/
theorem tensorFamily_mul_self [Fintype ι] {M : Fin k → Matrix ι ι ℂ} (h : ∀ i, M i * M i = M i) :
    tensorFamily M * tensorFamily M = tensorFamily M := by
  rw [tensorFamily_mul]; congr 1; funext i; exact h i

/-- The tensor product of a family of self-adjoint matrices is self-adjoint. -/
theorem tensorFamily_star {M : Fin k → Matrix ι ι ℂ} (h : ∀ i, star (M i) = M i) :
    star (tensorFamily M) = tensorFamily M := by
  rw [Matrix.star_eq_conjTranspose, tensorFamily_conjTranspose]; congr 1; funext i
  rw [← Matrix.star_eq_conjTranspose]; exact h i

end MIPRE

end

/- MIPRE.Cslib.Computability.Machines.Turing.MultiTape.Deterministic -/
/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

/-
Vendored from CSLib (https://github.com/leanprover/cslib), upstream file
  Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean
at commit 3aa9d4416c185e0b9faeb72bbd65abe85b95dbcc (2026-08-03); fetched 2026-08-05.

CSLib cannot currently be a Lake dependency of this project: its MultiTape development
requires Lean >= v4.33.0-rc1, while this project pins v4.32.0. See
`planning/tm-infrastructure.md` (decision D1). Delete this copy and `require` CSLib once
the toolchains align.

Adaptations (the only differences from upstream):
* module-system markers removed: the `module` line, `public import` -> `import`, and the
  `section` line (replaced by the `set_option` lines below);
* `set_option autoImplicit true` / `set_option relaxedAutoImplicit true` added to restore
  the upstream Lean defaults (this project's lakefile disables both);
* the `RelatesInSteps` import redirected to the vendored copy (`MIPRE.Cslib...`);
* `open Cslib Relation` -> `open Relation` (the `Cslib` namespace is not vendored).
-/












section

/-!
# Deterministic Multi-Tape Turing Machines

Defines deterministic Turing machines with a read-only input tape, `k` work tapes and one write-only
output tape.
The tapes contain symbols from `Option Symbol` for a finite alphabet `Symbol` (where `none` is the
blank symbol).

## Design

The multi-tape Turing machine uses a read-only input tape, `k` work tapes and a write-only output
tape.
The input head can move freely on the input, but any move attempt beyond one cell outside the input
results in no movement.
The transition function can optionally output one symbol, which models the write-only output tape.
Because of these restrictions, we ignore the input and output tapes for space usage of the machine.
The space usage is defined as the total number of cells the work tape heads visited during
execution.

Restricting the movement of the input head is not essential, but useful because it allows
us to easily bound the number of possible configurations of a space-bounded machine. Most textbooks
have this restriction.

Instead of considering the cells _visited_ by the work tape heads, some textbooks
(including [AroraBarak09]) only consider the number of cells that contain
a non-blank symbol at some point in the execution or the number of cells written to. This allows
work tape heads to freely move at no cost as long as they do not write. It is
important to note that this causes `DSPACE(1)` to include `DSPACE(log log n)`, a class that
contains e.g. the non-regular language `{0^n 1^n | n ∈ ℕ}` (it is accepted by a TM that writes a
single marker on the work tape and then counts the number of symbols by work tape head movement
without writing).
Defining space usage via "cells visited" thus yields the more fine-grained "complexity world" in
which `DSPACE(1)` is exactly the class of regular languages.

This definition is adapted from the one in [Papadimitriou94], chapter 2.3 including
the sub-linear space modifications from chapter 2.5 with the following changes:
- We allow Turing machines to choose to not write on a tape. This is equivalent to
  writing the read symbol again but makes it easier to reason about the semantics.
- Our tapes are infinite in both directions instead of just to the right. This definition is
  equivalent (see [AroraBarak09], Claim 1.4). It saves us from having to add a "start marker" to
  the alphabet.
- We only have a single halting state. The different ways to halt (accepting, rejecting, etc) can
  be distinguished based on the output.
- The way to prevent the input head to move outside the input is enforced by the interpretation
  and not by a restriction on the transition function. The two definitions are equivalent, but
  not restricting the transition function makes it easier to define a universal machine.

## Important Declarations

We define a number of structures and concepts related to multi-tape Turing machine computation:

* `MultiTapeTM`: the TM itself
* `Cfg`: the configuration of a TM: the internal state, the work tape contents and head positions
* `spaceUsed`: the number of work tape cells touched by the heads until a certain step
* `TransitionRelation`: the transition relation from one configuration to the next
* `spaceUsed`: the number of tape cells touched by work tape heads, our main space measure
* `ComputesInTimeAndSpace`: a proof that a specific TM computes an output from an input in a certain
    number of steps and using a certain number of tape cells
* `ComputableInTimeAndSpace`: a proof that there is a multi-tape TM that computes a function
    (on strings) respecting a time and space bound in the input length.
* `DecidableInTimeAndSpace`: a proof that a TM decides a language within a certain time
    and space bound.

There are two ways to talk about the behaviour of a multi-tape Turing machine, and they are
proven to be equivalent.

* `MultiTapeTM.configs`: a sequence of configurations by execution step
* `RelatesInSteps tm.TransitionRelation cfg cfg' t`: a proof that `tm` transforms the configuration
    `cfg` into `cfg'` in exactly `t` steps

## References

* [C. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]

-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Relation

namespace Turing

variable {k : ℕ} {State Symbol : Type*}

/-- The output of the transition function. -/
structure TransitionOut (k : ℕ) (Symbol State : Type*) where
  /-- The movement (attempt) of the input head. -/
  inputMove : SignType
  /-- Actions on the work tapes: optionally a symbol to write and the head movement. -/
  workActions : Fin k → (Option (Option Symbol)) × SignType
  /-- An optional symbol to output. -/
  outS : Option Symbol
  /-- The successor state or none to halt. -/
  q' : Option State

/--
A multi-tape Turing machine with `k` work tapes over the alphabet of `Option Symbol` (where `none`
is the blank `BiTape` symbol). Note that it is not required that `Symbol` or `State` are finite
to keep the definition more general. The restriction will be introduced once we start talking about
computability by Turing machines in general.
-/
structure MultiTapeTM (k : ℕ) (Symbol State : Type*) where
  /-- initial state -/
  q₀ : State
  /-- transition function, mapping a state, the current input symbol and a tuple of work head
  symbols to a movement for the input head, actions on the work tape, optionally a symbol to output
  and the successor state -/
  tr (q : State) (input : Option Symbol) (work : Fin k → Option Symbol) :
    TransitionOut k Symbol State

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State}

section Cfg

/-!
## Configurations of a Turing Machine

This section defines the configurations of a Turing machine,
the step function that lets the machine transition from one configuration to the next,
the resulting sequence of configurations and the initial configuration.
-/

/--
The configurations of a Turing machine is relative to the input of the machine and consist of:
- an `Option`al state (or none for the halting state),
- the position of the input head (shifted by one),
- the contents of the work tape,
- the positions of the work tape heads.
-/
@[ext]
structure Cfg (k : ℕ) (Symbol State : Type*) (input : List Symbol) where
  /-- the state of the TM (or none for the halting state) -/
  state : Option State
  /-- the position of the input head, shifted by one -/
  inputPos : Fin (input.length + 2)
  /-- the work tapes -/
  workTapes : Fin k → ℤ → Option Symbol
  /-- the positions of the heads on the work tapes -/
  workTapePos : Fin k → ℤ
deriving Inhabited

/-- Attempt to move the input tape head.
The machine can only read one empty cell outside of the input,
any attempted movement beyond that results in no movement.

The addition is performed in `ℤ` before clamping. Performing it in `Fin (n + 2)` would wrap an
outward boundary move to the opposite end of the input. -/
@[scoped grind =]
def moveInputPos {n : ℕ} (pos : Fin (n + 2)) (m : SignType) : Fin (n + 2) :=
  let p := ((pos.val : ℤ) + (m.cast : ℤ)).toNat
  if h : p < n + 2 then ⟨p, h⟩ else ⟨n + 1, by omega⟩

@[simp]
lemma moveInputPos_zero {n : ℕ} (pos : Fin (n + 2)) :
    moveInputPos pos 0 = pos := by
  apply Fin.ext
  simp [moveInputPos, pos.isLt]

@[simp]
lemma moveInputPos_leftBoundary {n : ℕ} :
    moveInputPos (0 : Fin (n + 2)) (-1) = 0 := by
  apply Fin.ext
  simp [moveInputPos]

@[simp]
lemma moveInputPos_rightBoundary {n : ℕ} :
    moveInputPos (⟨n + 1, by omega⟩ : Fin (n + 2)) 1 = ⟨n + 1, by omega⟩ := by
  unfold moveInputPos
  rw [dif_neg (by simp; omega)]

/-- A left move away from the left input boundary decrements the native input position. -/
lemma moveInputPos_neg_of_ne_left {n : ℕ} (p : Fin (n + 2)) (h : p ≠ 0) :
    moveInputPos p .neg = ⟨p.val - 1, by have := p.isLt; omega⟩ := by
  have hp : 0 < p.val := Nat.pos_of_ne_zero (fun hz => h (Fin.ext hz))
  unfold moveInputPos
  apply Fin.ext
  rw [dif_pos] <;> simp <;> omega

/-- A right move away from the right input boundary increments the native input position. -/
lemma moveInputPos_pos_of_ne_right {n : ℕ} (p : Fin (n + 2)) (h : p.val ≠ n + 1) :
    moveInputPos p .pos = ⟨p.val + 1, by have := p.isLt; omega⟩ := by
  unfold moveInputPos
  rw [dif_pos]
  · apply Fin.ext
    simp
  · simp
    omega

/-- The symbol currently under the input tape head. -/
def Cfg.inputSymbol (cfg : Cfg k Symbol State input) : Option Symbol :=
  if h₁ : cfg.inputPos = 0 then none
  else if h₂ : cfg.inputPos = input.length + 1 then none
  else input[cfg.inputPos.val - 1]'(by grind)

@[simp]
lemma inputSymbolInner {cfg : Cfg k Symbol State input} (p : ℕ)
    (h₁ : cfg.inputPos.val = 1 + p)
    (h₂ : p < input.length) :
    cfg.inputSymbol = some input[p] := by
  grind [Cfg.inputSymbol]

/-- The symbol read by work tape `i`. -/
def Cfg.workTapeSymbols (cfg : Cfg k Symbol State input) (i : Fin k) : Option Symbol :=
  cfg.workTapes i (cfg.workTapePos i)

/-- The step function corresponding to a `MultiTapeTM`. -/
def step (cfg : Cfg k Symbol State input) : Cfg k Symbol State input :=
  match cfg.state with
  -- in the halting state, we stay at the configuration
  | none => cfg
  | some q =>
    let {inputMove, workActions, q', ..} := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    {
      state := q',
      inputPos := moveInputPos cfg.inputPos inputMove,
      workTapes i := match (workActions i).1 with
        | none => cfg.workTapes i
        | some s => Function.update (cfg.workTapes i) (cfg.workTapePos i) s
      workTapePos i := (cfg.workTapePos i) + (workActions i).2
    }

/-- The symbol (optionally) output when executing one step starting from configuration `cfg`. -/
def outputSymbol (cfg : Cfg k Symbol State input) : Option Symbol :=
  match cfg.state with
  | none => none
  | some q => (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).outS

/-- The initial configuration corresponding to an input string. -/
@[simp]
def initCfg (input : List Symbol) : Cfg k Symbol State input :=
  ⟨some tm.q₀, 1, fun _ _ => none, fun _ => 0⟩

@[simp]
lemma step_of_halt {cfg : Cfg k Symbol State input} (h : cfg.state = none) :
    tm.step cfg = cfg := by
  unfold step
  rw [h]

/-- The sequence of configurations of the Turing machine starting from `cfg`.
If the Turing machine halts, it will stay at the halting configuration. -/
def configs (cfg : Cfg k Symbol State input) (t : ℕ) : Cfg k Symbol State input := tm.step^[t] cfg

@[simp]
lemma configs_zero {cfg : Cfg k Symbol State input} :
    tm.configs cfg 0 = cfg := by
  simp [configs]

lemma configs_succ_eq_step {cfg : Cfg k Symbol State input} {t : ℕ} :
    tm.configs cfg (t + 1) = tm.configs (tm.step cfg) t := by
  simp [configs, Function.iterate_succ_apply]

lemma configs_succ_eq_step' {cfg : Cfg k Symbol State input} {t : ℕ} :
    tm.configs cfg (t + 1) = tm.step (tm.configs cfg t) := by
  simp [configs, Function.iterate_succ_apply']

/-- Running `a + d` steps equals running `a` steps from the configuration reached after `d`. -/
lemma configs_add (cfg : Cfg k Symbol State input) (a b : ℕ) :
    tm.configs cfg (a + b) = tm.configs (tm.configs cfg a) b := by
  unfold configs
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- The sequence of configurations from a halting state is constant. -/
@[simp]
lemma configs_of_halts (cfg : Cfg k Symbol State input) (h : cfg.state = none) {n : ℕ} :
    tm.configs cfg n = cfg := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [configs_succ_eq_step', ih, step_of_halt h]

@[simp]
lemma outputSymbol_of_halt {cfg : Cfg k Symbol State input} (h_halt : cfg.state = none) :
    tm.outputSymbol cfg = none := by
  simp [outputSymbol, h_halt]

/-- The work-tape head moves by at most one cell in a single step. -/
lemma workTapePos_step_le (c : Cfg k Symbol State input) (i : Fin k) :
    |(tm.step c).workTapePos i - c.workTapePos i| ≤ 1 := by
  unfold step
  cases hstate : c.state with
  | none => simp
  | some q =>
    simp only [add_sub_cancel_left, abs_le, SignType.cast]
    grind

end Cfg

section Space
/-! Now we define space usage and add some helper lemmas. -/

/-- The set of positions visited by the head of work tape `i` in the computation starting from
configuration `cfg` up to step `t`. -/
def visitedByTapeHead (cfg : Cfg k Symbol State input) (t : ℕ) (i : Fin k) : Finset ℤ :=
  (Finset.range (t + 1)).image fun t' => (tm.configs cfg t').workTapePos i

/--
The number of work tape cells touched by the head of tape `i` in the computation starting from
configuration `cfg` up to step `t`.
-/
def spaceUsedByTape (cfg : Cfg k Symbol State input) (t : ℕ) (i : Fin k) : ℕ :=
  (tm.visitedByTapeHead cfg t i).card

/--
The number of work tape cells touched by a computation starting from configuration
`cfg` up to step `t`.
-/
def spaceUsed (cfg : Cfg k Symbol State input) (t : ℕ) : ℕ := ∑ i, tm.spaceUsedByTape cfg t i

/-- A zero-tape Turing machine uses zero space. -/
@[simp]
lemma spaceUsed_zero_tapes_eq_zero (cfg : Cfg k Symbol State input) (t : ℕ) (h_zero : k = 0) :
    tm.spaceUsed cfg t = 0 := by
  unfold spaceUsed
  subst h_zero
  simp

/-- Each tape's space usage is bounded by the total space used. -/
lemma spaceUsedByTape_le_spaceUsed (cfg : Cfg k Symbol State input) (t : ℕ) (i : Fin k) :
    tm.spaceUsedByTape cfg t i ≤ tm.spaceUsed cfg t :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end Space

open Cfg

/--
The `TransitionRelation` corresponding to a `MultiTapeTM k Symbol`
is defined by the `step` function,
which maps a configuration to its next configuration.
-/
@[scoped grind =]
def TransitionRelation (c₁ c₂ : Cfg k Symbol State input) : Prop := tm.step c₁ = c₂

/-- The string output by the Turing machine `tm` starting in configuration `cfg₀`, executing for
`t` steps. It is the concatenation of the symbols (optionally) emitted at each of the first `t`
steps. -/
def outputString
    (tm : MultiTapeTM k Symbol State)
    (cfg₀ : Cfg k Symbol State input) (t : ℕ) : List Symbol :=
  (List.range t).flatMap fun t' => (tm.outputSymbol (tm.configs cfg₀ t')).toList

/-- The output produced in `t + 1` steps is the output produced in `t` steps followed by the symbol
(optionally) emitted at step `t`. -/
lemma outputString_succ
    (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (t : ℕ) :
    tm.outputString cfg (t + 1) =
      tm.outputString cfg t ++ (tm.outputSymbol (tm.configs cfg t)).toList := by
  simp [outputString, List.range_succ, List.flatMap_append]

/-- From a halting configuration, a TM does not output anything. -/
lemma outputString_halt
    (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input)
    (h_halt : cfg.state = none)
    (t : ℕ) :
    tm.outputString cfg t = [] := by
  induction t with
  | zero => simp [outputString]
  | succ t ih => simp [outputString_succ, ih, h_halt]

lemma outputString_add_eq_append
    (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) (t₁ t₂ : ℕ) :
    tm.outputString cfg (t₁ + t₂) =
      tm.outputString cfg t₁ ++ tm.outputString (tm.configs cfg t₁) t₂ := by
  induction t₂ with
  | zero => simp [outputString]
  | succ t ih =>
    rw [show (t₁ + (t + 1)) = (t₁ + t) + 1 by omega]
    simp [outputString_succ, ih, configs, ← Function.iterate_add_apply, Nat.add_comm]

/-- The output does not change after the machine has halted. -/
lemma outputString_eq_of_halt
    (tm : MultiTapeTM k Symbol State)
    (cfg : Cfg k Symbol State input) {τ t : ℕ} (hle : τ ≤ t)
    (hhalt : (tm.configs cfg τ).state = none) :
    tm.outputString cfg t = tm.outputString cfg τ := by
  conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.add_comm]
  rw [outputString_add_eq_append, outputString_halt _ _ hhalt]
  simp

/-- A proof that the Turing machine `tm` on input `input` outputs `output` in at most `t` steps
and uses exactly `s` space.
Note that this does not require the alphabet or state set to be finite. -/
def ComputesInTimeAndSpace
    (tm : MultiTapeTM k Symbol State)
    (input output : List Symbol)
    (t s : ℕ) : Prop :=
  (tm.configs (tm.initCfg input) t).state = none ∧
  tm.outputString (tm.initCfg input) t = output ∧
  tm.spaceUsed (tm.initCfg input) t = s

/-- A proof that the Turing machine `tm` computes the function `f` such that on all inputs of
length `n` it uses at most `t n` steps and `s n` space. It assumes an embedding function
from the input/output alphabet into the machine alphabet.
Note that this does not require the alphabet or state set to be finite. -/
def ComputesFunInTimeAndSpace
    (tm : MultiTapeTM k Symbol State)
    {IOSymbol : Type*}
    (f : List IOSymbol → List IOSymbol)
    (toMachineSymbol : IOSymbol ↪ Symbol)
    (t s : ℕ → ℕ) : Prop :=
  ∀ input, ∃ t' ≤ t input.length, ∃ s' ≤ s input.length,
  ComputesInTimeAndSpace tm (input.map toMachineSymbol) ((f input).map toMachineSymbol) t' s'

/-- The main definition of complexity of multi-tape Turing machines:
A proof that the function `f` is computable by some multi-tape Turing machine `tm` (with finite
work alphabet and finite state set) via an alphabet embedding function `toMachineSymbol`,
such that on all inputs of length `n`, `tm` uses at most `t n` steps and at most `s n` space. -/
def ComputableInTimeAndSpace
    {IOSymbol : Type*}
    (f : List IOSymbol → List IOSymbol)
    (t s : ℕ → ℕ) : Prop :=
  ∃ (k sym state : ℕ) (toMachineSymbol : _) (tm : MultiTapeTM k (Fin sym) (Fin state)),
  ComputesFunInTimeAndSpace tm f toMachineSymbol t s

open Classical in
/-- The indicator function of a language. -/
noncomputable def indicator {Symbol : Type*} [Inhabited Symbol] (L : Language Symbol) :
    List Symbol → List Symbol
  | x => if x ∈ L then [default] else []

/-- A language is decidable in time `t` and space `s` if and only if its indicator function
is computable in time `t` and space `s`. -/
def DecidableInTimeAndSpace
    {IOSymbol : Type} [Inhabited IOSymbol]
    (L : Language IOSymbol)
    (t s : ℕ → ℕ) : Prop :=
  ComputableInTimeAndSpace (indicator L) t s

/-- This lemma translates between the relational notion and the iterated step notion. The latter
can be more convenient especially for deterministic machines as we have here. -/
@[scoped grind =]
lemma relatesInSteps_iff_configs_eq
    (tm : MultiTapeTM k Symbol State)
    (cfg₁ cfg₂ : Cfg k Symbol State input)
    (t : ℕ) :
    RelatesInSteps tm.TransitionRelation cfg₁ cfg₂ t ↔ tm.configs cfg₁ t = cfg₂ := by
  unfold configs
  induction t generalizing cfg₁ cfg₂ with
  | zero => simp
  | succ t ih =>
    rw [RelatesInSteps.succ_iff, Function.iterate_succ_apply']
    constructor
    · grind
    · intro h_configs
      use tm.step^[t] cfg₁
      grind

/-- The Turing machine `tm` halts after exactly `t` steps on input `input`
if its state is `none` at step `t` and non-none at step `t - 1`.
Note that every Turing machine hast to perform at least one step to halt. -/
def haltsAtStep (tm : MultiTapeTM k Symbol State) (input : List Symbol) (t : ℕ) : Bool :=
  (tm.configs (tm.initCfg input) t).state.isNone &&
  !(tm.configs (tm.initCfg input) (t - 1)).state.isNone

/-- If a Turing machine halts, the time step is uniquely determined. -/
lemma halting_step_unique
    {tm : MultiTapeTM k Symbol State}
    {input : List Symbol}
    {t₁ t₂ : ℕ}
    (h_halts₁ : tm.haltsAtStep input t₁)
    (h_halts₂ : tm.haltsAtStep input t₂) :
    t₁ = t₂ := by
  wlog h : t₁ ≤ t₂
  · exact (this h_halts₂ h_halts₁ (Nat.le_of_not_le h)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  cases d with
  | zero => rfl
  | succ d =>
    have halts₁ : (tm.configs (tm.initCfg input) t₁).state = none := by
      simp [haltsAtStep] at h_halts₁
      exact h_halts₁.left
    have halts₂ : (tm.configs (tm.initCfg input) (d + t₁)).state ≠ none := by
      grind [haltsAtStep, configs]
    refine absurd ?_ halts₂
    rw [Nat.add_comm, configs_add, tm.configs_of_halts _ halts₁]
    exact halts₁

/-- If a deterministic machine repeats a non-halting configuration, it never halts,
because the sequence between the two configurations will loop forever.
Note that this can be applied to two arbitrary and different time steps `t` and `t + Δ`
using `tm.configs_add`. -/
lemma not_halts_of_repeat_nonhalt
    (cfg : Cfg k Symbol State input)
    (h_not_halt : cfg.state ≠ none)
    (t : ℕ)
    (heq : tm.configs cfg (t + 1) = cfg) :
    ∀ t', (tm.configs cfg t').state ≠ none := by
  intro t'
  -- The configuration will repeat every `t + 1` steps.
  have hloop : ∀ n, tm.configs cfg (n * (t + 1)) = cfg := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n + 1) * (t + 1) = n * (t + 1) + (t + 1) by grind, tm.configs_add, ih, heq]
  by_contra hnh
  -- Assuming the machine halts at step `t'`, it is also halted at step `t' * (t + 1)`
  have h₁ : (tm.configs cfg (t' * (t + 1))).state = none := by
    have hle : t' ≤ t' * (t + 1) := by grind
    obtain ⟨tΔ , htΔ⟩ := Nat.exists_eq_add_of_le hle
    rw [htΔ, tm.configs_add]
    simp [hnh]
  simp [hloop t', h_not_halt] at h₁

end MultiTapeTM

end Turing

end


