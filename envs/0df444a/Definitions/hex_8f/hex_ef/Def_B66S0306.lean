-- Prove2me | Definitions.hex_8f.hex_ef.Def_B66S0306
-- name    : B66S0306
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:39:20.131137+00:00
-- url     : https://prove2.me/theorems/8fef3ee6-76bd-5934-9523-db541292b592
-- title:
--   Normalized monotone transcript cells, jumps, and finite query allocations
-- statement:
--   Encode query spacings and reported value increments by nonnegative vectors summing to one. A transcript cell allows any position of the jump between its two given boundary values. Budget allocations are finite and may leave queries unused.
-- source:
--   Formalized research result, inventory entry S03-06.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Order

noncomputable section

namespace MonotoneTranscript

/-- A transcript mesh for a normalized segment: its `k` distinct interior
queries cut it into `k+1` cells whose lengths are nonnegative and sum to one.
Allowing zero-length cells leaves the lower bound valid. -/
structure Mesh (k : ℕ) where
  gap : Fin (k+1) → ℝ
  nonneg : ∀ j, 0 ≤ gap j
  total : ∑ j, gap j = 1

/-- A sequence of increasing endpoint values is encoded by its successive
increments. The affine reply has increments equal to the cell lengths. -/
abbrev Reply (k : ℕ) := Mesh k

def leftValue {k : ℕ} (y : Reply k) (j : Fin (k+1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => i < j), y.gap i

/-- With endpoint values `l` and `l+d`, a monotone function in a cell has
normalized average between `l` and `l+d`. Every value in this interval is
realized by one jump at the appropriate fraction of the cell. The independent
cell choices concatenate monotonically because neighboring cells share their
endpoint value. This expression is the integral contribution from the jumps. -/
def area {k : ℕ} (x : Mesh k) (y : Reply k) (jump : Fin (k+1) → Set.Icc (0:ℝ) 1) : ℝ :=
  ∑ j, x.gap j * (leftValue y j + (jump j : ℝ) * y.gap j)

def width {k : ℕ} (x : Mesh k) (y : Reply k) : ℝ := ∑ j, x.gap j * y.gap j

structure Budget (I : Type*) [Fintype I] (q : ℕ) where
  count : I → Fin (q+1)
  bound : ∑ i, (count i : ℕ) ≤ q

def objective {I : Type*} [Fintype I] {q : ℕ} (W : I → ℝ) (k : Budget I q) : ℝ :=
  ∑ i, W i / ((k.count i : ℕ)+1 : ℝ)

def jointWidth {I : Type*} [Fintype I] {q : ℕ} (W : I → ℝ) (k : Budget I q)
    (x y : (i : I) → Mesh (k.count i)) : ℝ :=
  ∑ i, W i * width (x i) (y i)

end MonotoneTranscript


