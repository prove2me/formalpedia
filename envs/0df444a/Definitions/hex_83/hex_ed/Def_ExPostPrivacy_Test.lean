-- Prove2me | Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test
-- name    : ExPostPrivacy_Test
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T03:52:36.416188+00:00
-- url     : https://prove2.me/theorems/83edb975-04af-50c7-bd23-47cf75645e01
-- title:
--   Private threshold tests on a finite horizon
-- statement:
--   Test the candidate sequence with a shared Laplace refinement for the threshold and fresh Laplace noise on each score. Retain the first hit, its flag and the observed prefix, with a separate no-hit outcome.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 Algorithm 2, Whitehouse et al. https://arxiv.org/pdf/2206.07234 Algorithm 1

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

variable {X Y : Type} [MeasurableSpace Y]

open Classical in
def tested (k : ℕ) (u : Y → X → ℝ) (τ : ℝ) (x : X)
    (z : (ℕ → Y) × Trace 1 × (Fin (k+1) → ℝ)) : ℕ × Bool × (ℕ → Y) :=
  let hits := univ.filter fun i : Fin (k+1) =>
    τ + z.2.1 i.val 0 ≤ u (z.1 i.val) x + z.2.2 i
  if h : hits.Nonempty then
    let i := (hits.min' h).val
    (i, true, clip i z.1)
  else (k, false, clip k z.1)

def testLaw (k : ℕ) (M : X → Measure (ℕ → Y)) (u : Y → X → ℝ)
    (τ : ℝ) (g : Schedule) (ν : Measure (Trace 1)) (x : X) :=
  let noise := Measure.pi fun i : Fin (k+1) => PrivLearn.Generic.laplace (2 * g.t i.val)
  ((M x).prod (ν.prod noise)).map (tested k u τ x)

end
end ExPostPrivacy


