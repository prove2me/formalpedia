-- Prove2me | Definitions.hex_9b.hex_66.Def_Prove2MeKovalevHardyDuality
-- name    : Prove2MeKovalevHardyDuality
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:25.582817+00:00
-- url     : https://prove2.me/theorems/9b66940e-05ab-51ce-b6e1-d31fe911dc1f
-- title:
--   Uniform diagonal counterexamples to Kovalev’s spherical Hardy-norm lower bound — definitions
-- statement:
--   The standard Gaussian vector has independent unit-variance coordinates. Normalizing by its Euclidean length gives the spherical direction. The trace pairing is the sum of entrywise matrix products divided by the dimension.
-- source:
--   Leonid V. Kovalev, Hardy-type norms of matrices, Conjecture 6.1, printed page 9, https://arxiv.org/abs/2607.17373

import Mathlib

namespace Prove2MeKovalevHardyDuality

open MeasureTheory
open scoped BigOperators

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def gauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 1)

noncomputable def euclidean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (v i)^2)

noncomputable def unit {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => u i / euclidean u

noncomputable def hardy {n : ℕ} (p : ℝ) (a : Mat n) : ℝ :=
  (∫ u : Fin n → ℝ, (euclidean (a.mulVec (unit u)))^p ∂(gauss n))^(1/p)

noncomputable def dualHone {n : ℕ} (a : Mat n) : ℝ :=
  sSup {v : ℝ | ∃ b : Mat n, hardy 1 b ≤ 1 ∧
    v=(∑ i : Fin n, ∑ j : Fin n, a i j*b i j)/(n : ℝ)}

noncomputable def sourceConstant (n : ℕ) : ℝ :=
  (2:ℝ)^((5:ℝ)/4)/Real.sqrt Real.pi *
    (Real.Gamma (((n:ℝ)+1)/2)/Real.Gamma ((n:ℝ)/2)) *
    ((n:ℝ)+2)^((1:ℝ)/4)/(n:ℝ)^((3:ℝ)/4)

end Prove2MeKovalevHardyDuality


