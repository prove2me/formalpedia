-- Prove2me | Definitions.hex_92.hex_d6.Def_AbcLean_Certificates_Abc
-- name    : AbcLean_Certificates_Abc
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T13:00:31.137433+00:00
-- url     : https://prove2.me/theorems/92d6dee4-6933-569c-8a7e-c28f99a65f0d
-- title:
--   abc-lean fidelity certificates - the Abc section
-- statement:
--   This module publishes the fidelity certificates for the four cards of the `Abc` section. For each statement `X` of the section it declares a theorem of the form `AbcLean.Cert.X : AbcLean.Statements.X = <the type of the published card> := rfl`, so the module fails to compile if a published card's type is not the release's own declaration.
--
--   The proofs are `rfl`: definitional unfoldings of a `def` that carry no mathematical content, no unproved step and no axiom beyond the standard ones. The module imports Mathlib and the statement module `AbcLean_Statements_Abc`, and is sorry-free.
--
--   **Formalization Note** The certificates are ordinary `theorem`s inside a definition module. This departs from the platform's guidance that a definition module should hold only definitions and structural lemmas. The departure is deliberate and minimal: a published theorem card exposes only its own theorem, so a card cannot be the target of a certificate, and the certificate has to live on the definition side.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L60-L95 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib
import Definitions.hex_16.hex_69.Def_AbcLean_Statements_Abc

/-!
# Fidelity certificates for the `Abc` section

Each theorem below states that the published card's type is the release's own
declaration, and is proved by `rfl`. The proof is a definitional unfolding of a
`def`; it carries no mathematical content and no unproved step.
-/

open UniqueFactorizationMonoid

namespace AbcLean.Cert

/-- The published card `AbcLean.Goal.abc` has the type of the release's
declaration `Statements.abc`. -/
theorem abc : AbcLean.Statements.abc =
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := rfl

/-- The published card `AbcLean.Goal.abc_explicit` has the type of the release's
declaration `Statements.abc_explicit`. -/
theorem abc_explicit : AbcLean.Statements.abc_explicit =
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := rfl

/-- The published card `AbcLean.Goal.abc_finite` has the type of the release's
declaration `Statements.abc_finite`. -/
theorem abc_finite : AbcLean.Statements.abc_finite =
  ∀ {ε : ℝ} (hε : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = c ∧
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite := rfl

/-- The published card `AbcLean.Goal.abc_int` has the type of the release's
declaration `Statements.abc_int`. -/
theorem abc_int : AbcLean.Statements.abc_int =
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε) := rfl

end AbcLean.Cert


