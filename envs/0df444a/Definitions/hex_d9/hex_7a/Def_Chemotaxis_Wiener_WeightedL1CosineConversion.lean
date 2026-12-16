-- Prove2me | Definitions.hex_d9.hex_7a.Def_Chemotaxis_Wiener_WeightedL1CosineConversion
-- name    : Chemotaxis_Wiener_WeightedL1CosineConversion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:49.022035+00:00
-- url     : https://prove2.me/theorems/d97a6f06-0261-54a9-8d91-31c07dc9786c
-- title:
--   Bilateral representation of real cosine coefficients
-- statement:
--   For a real sequence $(c_k)_{k\in\mathbb N}$ and $r\in\mathbb N$, the definitions introduce an even complex sequence $(a_n)_{n\in\mathbb Z}$ and a weighted sum on the cosine coefficients.
--   $$
--   a_0=c_0,\qquad a_n=\frac12c_{|n|}\quad(n\ne 0),\qquad \|c\|_{r,\cos}=\sum_{k\ge 0}(1+k)^r|c_k|.
--   $$
--
--   The bilateral representation keeps the constant coefficient intact and splits each positive cosine mode equally between the corresponding positive and negative indices. The weighted sum records coefficient size in the original cosine indexing.
-- source:
--   Chemotaxis/Wiener/WeightedL1CosineConversion.lean, lines 22-29, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
namespace Chemotaxis.Wiener
/-- The even ℤ-bilateral embedding of real cosine coefficients:
`a₀ = c₀` and `aₙ = a₋ₙ = ½ c_{|n|}` for `n ≠ 0`. -/
noncomputable def ofCosineCoeffs (c : ℕ → ℝ) : ℤ → ℂ :=
  fun n => if n = 0 then (c 0 : ℂ) else ((c n.natAbs : ℝ) / 2 : ℂ)
/-- The cosine-side weighted ℓ¹ norm `∑_{k≥0} (1+k)^r |c k|`. -/
noncomputable def cosineWNorm (r : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 + (k : ℝ)) ^ r * |c k|
end Chemotaxis.Wiener
end


