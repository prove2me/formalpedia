-- Prove2me | Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
-- name    : Helfgott_Schar
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T13:01:49.187738+00:00
-- url     : https://prove2.me/theorems/a99b09f2-9559-5523-b9c2-e8fa4c863100
-- title:
--   Dirichlet-character twisted exponential sum S_psi
-- statement:
--   For a Dirichlet character psi mod q and a : N -> C, Schar psi a alpha = sum_n a n * psi(n) * fourier n alpha, the character-twisted exponential sum on the circle.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/Bombieri.lean, definition Schar (line 73)

import Mathlib

open scoped BigOperators

namespace Helfgott

/-- A Dirichlet-character twisted exponential sum `S_ψ(α) = Σ aₙ ψ(n) e(nα)` on the circle. -/
noncomputable def Schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ)
    (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * fourier (n : ℤ) α

end Helfgott


