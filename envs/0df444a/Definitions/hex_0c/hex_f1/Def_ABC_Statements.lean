-- Prove2me | Definitions.hex_0c.hex_f1.Def_ABC_Statements
-- name    : ABC_Statements
-- status  : Definition
-- author  : @LG
-- created : 2026-12-11T01:48:44.499169+00:00
-- url     : https://prove2.me/theorems/0cf14552-f6de-5a00-9350-f33a0bc88a96
-- title:
--   ABC conjecture statements + IUT Corollary 3.12 variant
-- statement:
--   The classical ABC conjecture over N (ClassicalABC) and its symmetric form over Z (ClassicalABCInt), transplanted verbatim from the source using Mathlib's radical; plus the IUT Corollary 3.12 variant data and the variant inequality. The variant data are a campaign-seed abstraction of the source's genuine Theta-data.
-- source:
--   https://github.com/lana-agents/iut/blob/a6f2bedbcec772a606d3d902039cd6e7cba76b15/Iut/MainTheorem.lean

import Mathlib

namespace IutABC

open UniqueFactorizationMonoid

/-- The classical ABC conjecture (Masser-Oesterle), over N. Verbatim from source. -/
def ClassicalABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ C * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- The classical ABC conjecture, symmetric form over Z. Verbatim from source. -/
def ClassicalABCInt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b →
    a + b + c = 0 →
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ C * ((radical (a * b * c) : ℤ) : ℝ) ^ (1 + ε)

/-- IUT Corollary 3.12 variant data (campaign-seed abstraction). -/
structure Corollary312VariantData where
  lhs : ℝ
  rhs : ℝ

/-- The variant of IUT III, Corollary 3.12: -|log(q)| <= -|log(Theta)|. Conjectural boundary. -/
def Corollary312Variant (X : Corollary312VariantData) : Prop := X.lhs ≤ X.rhs

end IutABC


