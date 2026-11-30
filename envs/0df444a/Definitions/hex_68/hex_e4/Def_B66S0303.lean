-- Prove2me | Definitions.hex_68.hex_e4.Def_B66S0303
-- name    : B66S0303
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:39:19.994529+00:00
-- url     : https://prove2.me/theorems/68e4b122-b444-5658-82a2-ba548f70aaa2
-- title:
--   Finite clipped separable quadratic model
-- statement:
--   Positive coefficients, finite coordinate-wise box bounds, fixed weighted total, multiplier slopes, and a strong-convexity certificate expressed as convexity after subtracting a quadratic.
-- source:
--   Formalized research result, inventory entry S03-03.

import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace S0303

structure Box (ι : Type*) where
  w : ι→ℝ
  a : ι→ℝ
  center : ι→ℝ
  l : ι→ℝ
  u : ι→ℝ
  wpos : ∀ i, 0<w i
  apos : ∀ i, 0<a i
  le : ∀ i, l i≤u i

variable {ι : Type*} [Fintype ι] (b : Box ι)

def total (y : ι→ℝ) : ℝ := ∑ i,b.w i*y i

noncomputable def cost (y : ι→ℝ) : ℝ := ∑ i,b.w i*b.a i*(y i-b.center i)^2/2

def targets : Set ℝ := Set.Icc (total b b.l) (total b b.u)

noncomputable def value (m : ℝ) : ℝ := sInf {z : ℝ | ∃ y : ι→ℝ,
  (∀ i, b.l i≤y i ∧ y i≤b.u i) ∧ total b y=m ∧ cost b y=z}

def leftKnee (i : ι) : ℝ := b.a i*(b.l i-b.center i)
def rightKnee (i : ι) : ℝ := b.a i*(b.u i-b.center i)

noncomputable def clip (s : ℝ) (i : ι) : ℝ := min (b.u i) (max (b.l i) (b.center i+s/b.a i))

noncomputable def active (s : ℝ) : Finset ι :=
  Finset.univ.filter fun i => leftKnee b i≤s ∧ s<rightKnee b i

noncomputable def slope (s : ℝ) : ℝ := ∑ i∈active b s,b.w i/b.a i

def admissibleCurvatures : Set ℝ :=
  {μ : ℝ | ConvexOn ℝ (targets b) (fun m => value b m-μ*m^2/2)}

end S0303


