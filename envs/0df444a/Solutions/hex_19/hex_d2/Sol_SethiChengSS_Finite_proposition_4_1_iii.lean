-- Prove2me | solution 1 for SethiChengSS.Finite.proposition_4_1_iii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:00:41.794595+00:00
-- url     : https://prove2.me/submissions/13b617ab-0ea2-436b-b03b-540acbbfbde4

import Mathlib
import Definitions.hex_39.hex_da.Def_BertsekasKConvex
import Definitions.hex_cf.hex_6d.Def_SethiChengSS_Finite_KConvexity
open MeasureTheory Filter Topology

theorem solution (K : ℝ) (g : ℝ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hK : 0 ≤ K) (hg : BertsekasKConvex K g) (hint : ∀ x, Integrable (fun z => g (x - z)) μ) :
    BertsekasKConvex K (fun x => ∫ z, g (x - z) ∂μ) := by
  intro z b y hz hb
  have h1 := hint y
  have h2 := hint (y - b)
  have h3 := hint (z + y)
  have hL : Integrable (fun w => g (y - w) + (z / b) * (g (y - w) - g (y - b - w))) μ :=
    h1.add ((h1.sub h2).const_mul _)
  have hR : Integrable (fun w => K + g (z + y - w)) μ := (integrable_const K).add h3
  have hm := integral_mono hL hR (fun w => by
    have := hg z b (y - w) hz hb
    have e : y - w - b = y - b - w := by ring
    have e2 : z + (y - w) = z + y - w := by ring
    simp only [e, e2] at this
    exact this)
  have h4 : Integrable (fun w => (z / b) * (g (y - w) - g (y - b - w))) μ := (h1.sub h2).const_mul _
  rw [integral_add h1 h4, integral_const_mul, integral_sub h1 h2,
    integral_add (integrable_const K) h3] at hm
  simpa using hm
