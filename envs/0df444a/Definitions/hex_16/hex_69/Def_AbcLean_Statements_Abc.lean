-- Prove2me | Definitions.hex_16.hex_69.Def_AbcLean_Statements_Abc
-- name    : AbcLean_Statements_Abc
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T12:57:38.795566+00:00
-- url     : https://prove2.me/theorems/1669a633-5e62-537c-b2d7-52972f9e5c65
-- title:
--   abc-lean statements - the Abc section
-- statement:
--   This module publishes the four propositions of the `Abc` section of the `Statements.lean` file of the abc-lean release, copied verbatim from that file, inside the namespace `AbcLean.Statements`. They are:
--
--   1. `abc` — the `abc` conjecture in its usual form, with an unspecified constant.
--   2. `abc_explicit` — the same inequality with the constant `\exp(2^{2^{12n+89}})` and the exponent `1 + 1/(n+1)`.
--   3. `abc_finite` — the equivalent finiteness form.
--   4. `abc_int` — the sign-symmetric form over the integers.
--
--   Each declaration is a `def … : Prop`, so the module states propositions and proves nothing; it is sorry-free. It imports Mathlib only: every constant the four statements mention — `radical`, `Real.exp`, `Nat.Coprime`, `IsCoprime` and `Set.Finite` — is a Mathlib constant, so no definition of the release is needed in order to read them. Its purpose is to give the mission's fidelity certificates something to check against: each published card is proved, by `rfl`, to have the type of the corresponding declaration here.
--
--   **Formalization Note** The namespace is `AbcLean.Statements` rather than the release's `Statements`, so that these declarations cannot collide with other content on the board. The text of each declaration, including its docstring, is byte-identical to the release's.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L60-L95 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib

/-!
# The statements of `src/Theorems/Abc.lean`, on Mathlib alone

This module carries the four propositions of the `Abc` section of the release's
`Statements.lean`, copied verbatim from that file, inside the namespace
`AbcLean.Statements`. It imports nothing but Mathlib: every constant these
statements mention is a Mathlib constant. It exists so that the fidelity
certificates can machine-check each published card against the release's own
declaration.
-/

open UniqueFactorizationMonoid

namespace AbcLean.Statements

/-- **The `abc` conjecture** (Masser and Oesterlé, 1985). For every `ε > 0` there is a constant `K`
such that `c ≤ K * rad (a b c) ^ (1 + ε)` for all coprime positive integers with `a + b = c`. -/
def abc : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

/-- **The `abc` conjecture with an explicit constant.** For coprime positive integers with
`a + b = c` and `ε = 1 / (n + 1)`, we have `c ≤ K * rad (a b c) ^ (1 + ε)` with
`K = exp (2 ^ 2 ^ (12 n + 89))`. The sharper explicit forms conjectured by Baker are not claimed. -/
def abc_explicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

/-- **The `abc` conjecture, as a finiteness statement.** For every `ε > 0` only finitely many
triples of coprime positive integers with `a + b = c` have `c > rad (a b c) ^ (1 + ε)`. -/
def abc_finite : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

/-- **The `abc` conjecture for integers.** For nonzero coprime integers with `a + b = c`, each of
`|a|`, `|b|`, `|c|` is at most `K * rad (a b c) ^ (1 + ε)`, where `K` depends only on `ε > 0`. -/
def abc_int : Prop :=
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε)

end AbcLean.Statements


