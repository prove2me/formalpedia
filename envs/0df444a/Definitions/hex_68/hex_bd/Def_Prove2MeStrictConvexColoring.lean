-- Prove2me | Definitions.hex_68.hex_bd.Def_Prove2MeStrictConvexColoring
-- name    : Prove2MeStrictConvexColoring
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:54:47.762681+00:00
-- url     : https://prove2.me/theorems/68bd5e68-710f-5a6b-ab1f-19ea555786d6
-- title:
--   Frankl–Gehér–Sagdeev–Tóth countable coloring in a strictly convex norm — definitions
-- statement:
--   A strictly convex norm is a nonnegative, definite, absolutely homogeneous and subadditive real function whose midpoint of any two distinct unit vectors has norm strictly below one.
-- source:
--   Frankl–Gehér–Sagdeev–Tóth, question after Theorem 2.1 and §3.2, https://doi.org/10.1007/s00454-024-00702-5

import Mathlib

namespace Prove2MeStrictConvexColoring

abbrev Point := Fin 5 → ℝ

def StrictNorm (N : Point → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  (∀ x y, N (x+y) ≤ N x + N y) ∧
  (∀ x y, x ≠ y → N x = 1 → N y = 1 → N ((1/2 : ℝ) • (x+y)) < 1)

end Prove2MeStrictConvexColoring


