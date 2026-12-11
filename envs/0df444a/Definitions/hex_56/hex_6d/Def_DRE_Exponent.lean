-- Prove2me | Definitions.hex_56.hex_6d.Def_DRE_Exponent
-- name    : DRE_Exponent
-- status  : Definition
-- author  : @Marshall
-- created : 2026-12-11T17:05:42.635425+00:00
-- url     : https://prove2.me/theorems/566d3349-594c-5c15-90c2-918fa30c9f5e
-- title:
--   Endpoint power bounds and the DRE exponent
-- statement:
--   $P(n)=O(n^α)$ means that for one fixed positive constant $C$, every sufficiently large input length and every truth table admit a DRE of total length at most $Cn^α$. The exponent milestone allows slack on both sides: for every $ε>0$, the worst-case optimum eventually lies between $n^{α-ε}$ and $n^{α+ε}$.
-- source:
--   Mission and Lean formalization credits: Marshall Ball, Vladimir Podolskii, and Morgan Prior.

import Definitions.hex_a3.hex_52.Def_DRE_Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Communication exponent for DRE (multiparty PSM)
Mission and Lean formalization credits: Marshall Ball, Vladimir Podolskii, and Morgan Prior.
-/
namespace DRE
open TightPrivate.SharingAndMessages

/-- A universal O(n^α) communication bound, including the endpoint exponent.
The multiplicative constant is uniform over lengths and truth tables. -/
def PowerUpper (α : ℝ) : Prop :=
  ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, ∀ f : Task n 1,
    ∃ b : ℕ, psmFits (arbitraryCoins n) f b ∧ (b : ℝ) ≤ A * (n : ℝ) ^ α

/-- The worst-case minimum total width is n^(α + o(1)).
For every positive tolerance the upper bound holds for every truth table and
one hard truth table at each sufficiently large length gives the lower bound. -/
def HasExponent (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∀ f : Task n 1, ∃ b : ℕ, psmFits (arbitraryCoins n) f b ∧
      (b : ℝ) ≤ (n : ℝ) ^ (α + ε)) ∧
    (∃ f : Task n 1, ∀ b : ℕ, psmFits (arbitraryCoins n) f b →
      (n : ℝ) ^ (α - ε) ≤ (b : ℝ))

end DRE


