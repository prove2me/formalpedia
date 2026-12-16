-- Prove2me | Definitions.hex_6b.hex_a5.Def_Chemotaxis_HigherDim_ConcaveCap
-- name    : Chemotaxis_HigherDim_ConcaveCap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:19.293895+00:00
-- url     : https://prove2.me/theorems/6ba5112d-3102-5b46-b3d4-37495c03ed8c
-- title:
--   Weighted cap and normalized primitive
-- statement:
--   Let $a,d,b,t\in\mathbb R$ and $J\in\mathbb N$. Let $\theta$ be the smooth transition from zero on $(-\infty,0]$ to one on $[1,\infty)$. Define a nonnegative cap weight with a polynomial left factor, and for a real-valued weight $w$ define its oriented primitive, slope profile, and cap by
--   $$
--   W(t)=(t-a)_+^J\theta\!\left(\frac{b-t}{b-d}\right),\qquad I_a(f;t)=\int_a^t f(s)\,ds,\qquad e(t)=1-\frac{I_a(w;t)}{I_a(w;b)},\qquad C(t)=t e(t)+\frac{I_a(sw;t)}{I_a(w;b)}.
--   $$
--   In the last term, $sw$ is the function $s\mapsto s w(s)$. The formulas use the convention that division by zero gives zero.
--
--   The transition supplies the cutoff in the weight. The normalized accumulated weight specifies the cap slope, and the normalized first moment supplies the correction to the term $t e(t)$.
-- source:
--   Chemotaxis/HigherDim/ConcaveCap.lean, lines 81-225, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter MeasureTheory
open Laplacian
open scoped Topology BigOperators
namespace Chemotaxis.HigherDim
noncomputable section
/-- A compactly supported nonnegative cap weight with a polynomial left end. -/
def vdWeight (a d b : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  (max (t - a) 0) ^ J * Real.smoothTransition ((b - t) / (b - d))
/-- An oriented interval primitive. -/
def vdInt (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, f s
/-- The derivative of the cap. -/
def vdEta (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - vdInt a w t / vdInt a w b
/-- The cap is a weighted mean of the input and its integrated moment. -/
def vdCap (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * vdEta a b w t + vdInt a (fun s => s * w s) t / vdInt a w b
end
end Chemotaxis.HigherDim
end


