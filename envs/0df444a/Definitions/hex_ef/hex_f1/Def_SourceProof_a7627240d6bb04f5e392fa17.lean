-- Prove2me | Definitions.hex_ef.hex_f1.Def_SourceProof_a7627240d6bb04f5e392fa17
-- name    : SourceProof_a7627240d6bb04f5e392fa17
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-20T18:00:22.477177+00:00
-- url     : https://prove2.me/theorems/eff14e78-9070-4d0f-835a-6314804ac441
-- title:
--   LevyStochCalc source module: SourceProof_a7627240d6bb04f5e392fa17
-- statement:
--   The original source theorem `LevyStochCalc.Probability.tendsto_integral_mul_of_tendsto_eLpNorm_real` comes from the `LevyStochCalc.Poisson.CompensatedProductMoments` module. The staged Lean declaration includes its source proof and dependency references.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_55.hex_9a.Def_LevyStochCalc_Poisson_CompensatedProduct_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Moments of the compensated product of two bounded mark profiles

For bounded square-integrable mark profiles `f, g : E → ℝ` and the compensated integral `J` over
the step `(a, b]` against a Poisson random measure with intensity `ν`, the compensated product
`Q(f, g) = J(f) J(g) − J(f g) − (b − a) ∫ f g dν` is square integrable and centred, it is
orthogonal in `L²(P)` to `J(h)` for every square-integrable profile `h`, and, with
`⟨u, v⟩ = ∫ u v dν`,

  `E[Q(f, g) Q(f', g')] = (b − a)² (⟨f, f'⟩ ⟨g, g'⟩ + ⟨f, g'⟩ ⟨g, f'⟩)`.

The profiles `f, g` are arbitrary bounded square-integrable functions; their supports may
overlap, and no independence of their compensated integrals enters.

Each of `f, g` is approximated in `L²(ν)` by simple profiles obeying the same bound, and at simple
profiles the identities hold by `Poisson/CompensatedProduct.lean`. The Gram at simple profiles
writes the `L²(P)` distance of two compensated products through `L²(ν)` pairings, so the
compensated products of the approximants form a Cauchy sequence in `L²(P)`. The compensated
integrals of the approximants and of their products converge in `L²(P)` by the isometry
`‖J(f) − J(g)‖_{L²(P)} = √(b − a) ‖f − g‖_{L²(ν)}` at square-integrable profiles; along a
subsequence all of them converge almost surely, which identifies the `L²(P)` limit with
`Q(f, g)`. The identities then pass to the limit by continuity of the `L²` pairing, so no third or
fourth moment of the compensated integral of a general profile is needed.

## Main statements

* `LevyStochCalc.Poisson.integral_compensatedProfile_sub_sq`,
  `LevyStochCalc.Poisson.eLpNorm_compensatedProfile_sub` — the isometry at square-integrable
  profiles.
* `LevyStochCalc.Poisson.memLp_compensatedProduct` — square integrability.
* `LevyStochCalc.Poisson.integral_compensatedProduct` — the mean.
* `LevyStochCalc.Poisson.integral_compensatedProduct_mul` — the Gram.
* `LevyStochCalc.Poisson.integral_compensatedProduct_mul_compensatedProfile` — orthogonality to
  the first chaos.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Probability

/-! ### `L²` facts -/


theorem _root_.Prove2MeSourceProof.h_a7627240d6bb04f5e392fa17 {α ι : Type*} [MeasurableSpace α]
    {m : Measure α} {l : Filter ι} {X Y : ι → α → ℝ} {X' Y' : α → ℝ} (hX : ∀ i, MemLp (X i) 2 m)
    (hY : ∀ i, MemLp (Y i) 2 m) (hX' : MemLp X' 2 m) (hY' : MemLp Y' 2 m)
    (hXc : Tendsto (fun i => eLpNorm (fun x => X i x - X' x) 2 m) l (𝓝 0))
    (hYc : Tendsto (fun i => eLpNorm (fun x => Y i x - Y' x) 2 m) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, X i x * Y i x ∂m) l (𝓝 (∫ x, X' x * Y' x ∂m)) := by
  have key : ∀ (F G : α → ℝ) (hF : MemLp F 2 m) (hG : MemLp G 2 m),
      ∫ x, F x * G x ∂m = inner ℝ (hF.toLp F) (hG.toLp G) := by
    intro F G hF hG
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
    rw [h1, h2, Real.inner_apply]
  have hu := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX X' hX').2 hXc
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y hY Y' hY').2 hYc
  rw [key X' Y' hX' hY']
  exact (hu.inner hv).congr fun i => (key _ _ (hX i) (hY i)).symm
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

end LevyStochCalc.Probability

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-! ### The isometry -/

/-! ### Passage to the limit -/

/-! ### The moments -/

end LevyStochCalc.Poisson


