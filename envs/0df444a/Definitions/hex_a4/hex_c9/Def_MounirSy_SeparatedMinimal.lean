-- Prove2me | Definitions.hex_a4.hex_c9.Def_MounirSy_SeparatedMinimal
-- name    : MounirSy_SeparatedMinimal
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:20:48.70182+00:00
-- url     : https://prove2.me/theorems/a4c97242-0b59-557f-a4ee-ae846a062482
-- title:
--   Separated permutations, their shift and the characteristic polynomial
-- statement:
--   Count permutations of $2n+k$ integers with successive absolute differences greater than $n$. The tail starts at the nonnegative part of $k-3$. The operator $E$ shifts this sequence forward one step.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/001-separated-permutations/SeparatedComplete.lean#L1619-L2046

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/001-separated-permutations/SeparatedComplete.lean


import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Separated
open Polynomial
abbrev V := ℕ → ℚ
end Separated

namespace Separated
open Polynomial
def E : Module.End ℚ V where
  toFun s n := s (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Separated

namespace Separated
open Polynomial
def jump {N : ℕ} (x y : Fin N) : ℕ :=
  (x.val-y.val) + (y.val-x.val)
end Separated

namespace Separated
open Polynomial
open scoped Classical in
def count (k n : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin (2*n+k) → Fin (2*n+k) =>
    Function.Bijective f ∧ ∀ a b, b.val = a.val + 1 → n < jump (f a) (f b))).card
end Separated

namespace Separated
open Polynomial
def Pk (k : ℕ) : ℚ[X] :=
  ∏ a ∈ Finset.range ((k+1)/2), (X-C ((a+1:ℚ)*(k-(a+1))))
end Separated

namespace Separated
open Polynomial
def tailCount (f : ℕ → ℕ → ℕ) (k : ℕ) : V :=
  fun m => f k (k-3+m)
end Separated

end


