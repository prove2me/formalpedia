-- Prove2me | Definitions.hex_14.hex_77.Def_Kyprianou_Ch10_LevyStochCalc_Coupling_SmallJump
-- name    : Kyprianou_Ch10_LevyStochCalc_Coupling_SmallJump
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T08:25:23.965987+00:00
-- url     : https://prove2.me/theorems/1477ae8b-df59-54c7-83f7-65b7e56f0954
-- title:
--   Small-jump coupling interface between the KLS Poisson random measure and a LeanLevy Poisson point family (Kyprianou Ch10, D3a-via-coupling route)
-- statement:
--   The coupling interface between the two sides of the small-jump component of the corrected Levy-Ito decomposition. On the KLS side is the Poisson random measure $N$ on the space $(\Omega_0, P)$ together with its small-jump process $X^{\mathrm{small}}$; on the LeanLevy side is a Poisson point family $(K, X)$ with intensity $\mathrm{volume} \otimes \nu$ on the same space $(\Omega_0, P)$, extracted from $N$. The structure records that the two sides share atoms: the PRM counts are the point-family counts on non-negative-time rectangles of finite intensity, the compensated band integrals agree as $L^2$ elements, and the two $L^2$ limits agree per time almost everywhere.
--
--   The structure is parameterized by the extracted family $(K, X)$: the agreement fields are statements about the extracted family, not about an arbitrary Poisson point family (an independent family with the same intensity would share the law but not the atoms). The count agreement is restricted to non-negative-time rectangles because $N$'s intensity vanishes on negative-time sets while the point-family intensity does not. The $L^2$-limit field is the C2 identification, to be proved by the C0/C1 construction.
--
--   **Formalization Note** This module imports only the KLS Poisson random measure definition, the LeanLevy point-family, compensated-integral and time-space Poisson definitions, the Levy measure and compensated integrand definitions, and Mathlib. It never imports the jump-path definition: path-level statements live in the C3/C4 theorems, not in this definition.
-- source:
--   Ch10 Build 11 Phase 1 step (a); SCOPE.md section 2b (Def sketch), section 7 (falsify-first plan for the Def). Publishability probe (trivial True theorem on this exact preamble) PUBLISHED, job 5730c80a-e831-4f65-b0bd-073cca1f1959, theorem c19f4682-812c-5d8e-bced-ecbe2d504142.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
# The small-jump coupling interface (Ch10, D3a-via-coupling route)

This module packages the coupling between the KLS side and the LeanLevy
point-family side for the small-jump component of the corrected Lévy–Itô
decomposition. The KLS side is the Corrected theorem's Poisson random
measure `N` on the space `(Ω₀, P)` together with its small-jump process
`Xsmall`; the point-family side is a Poisson point family `(K, X)` with
intensity `volume.prod ν` on the *same* space `(Ω₀, P)`, extracted from `N`
(C0/C1). The structure records that the two sides share atoms: the PRM
counts are the point-family counts on non-negative-time rectangles
(`count_agree`), the compensated band integrals agree as `L²` elements
(`band_agree`), and the two `L²` limits agree per time almost everywhere
(`limit_agree`, C2 as a field, once proved).

The structure is parameterized by the extracted family `(K, X)`: the
agreement fields are statements about *the* extracted family, not about
an arbitrary Poisson point family (an independent family with the same
intensity would share the law but not the atoms, so a universal form would
be false). C1 proves `∃ K X, IsSmallJumpCoupling N Xsmall K X`.

This module imports only the KLS Poisson random measure definition, the
LeanLevy point-family / compensated-integral / time-space Poisson
definitions, the Lévy measure and compensated integrand definitions, and
Mathlib. It never imports `LevyJumpPath`: any statement mentioning
`levySmallJumpPath` / `levyBandPath` is unpublishable while the
`LevyKhintchineProof` chain is broken, so the path-level fields live in
the C3/C4 theorems, not in this definition.

## Main definitions

* `Kyprianou.Ch10.Levy.IsSmallJumpCoupling` — the coupling interface:
  the extracted point family plus count, band-integral, and limit
  agreement with the KLS Poisson random measure and its small-jump process.
-/

namespace Kyprianou
namespace Ch10
namespace Levy

/-- The small-jump coupling between a KLS Poisson random measure `N` and
its small-jump process `Xsmall` on the space `(Ω₀, P)`, and a Poisson
point family `(K, X)` with intensity `volume.prod ν` on the same space.

* `pointFamily` — the extracted point family on the SAME space `(Ω₀, P)`.
* `count_agree` — the PRM counts are the point-family counts, almost
  everywhere, on non-negative-time rectangles of finite intensity. The
  restriction to `0 ≤ s` is load-bearing: `N`'s intensity is
  `(volume.restrict (Ici 0)).prod ν`, which vanishes on negative-time
  sets, while the point-family intensity `volume.prod ν` does not.
* `band_agree` — the compensated band integrals agree as `L²` elements:
  the pathwise Bochner integral against `N.N ω` over the band
  `(0, t] × A`, minus the compensator `t * ∫ x in A, x ∂ν`, equals almost
  everywhere the point-family compensated Poisson integral of the band
  test function.
* `limit_agree` — the `L²`-limit identification (C2 as a field, once
  proved): `Xsmall t` equals the compensated small-jump integral
  `levyCompensatedSmallJump` almost everywhere, at each time `t`. -/
structure IsSmallJumpCoupling
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (Xsmall : ℝ≥0 → Ω₀ → ℝ)
    (K : ℕ → Ω₀ → ℕ) (X : ℕ → ℕ → Ω₀ → ℝ × ℝ) : Prop where
  /-- The extracted point family on the SAME space (Ω₀, P). -/
  pointFamily : ProbabilityTheory.IsPoissonPointFamily K X
    ((volume : Measure ℝ).prod ν) P
  /-- Count agreement: the PRM counts are the point-family counts, a.e.,
  on non-negative-time rectangles of finite intensity. -/
  count_agree : ∀ (s t : ℝ) (B : Set ℝ), 0 ≤ s → MeasurableSet B →
    ((volume : Measure ℝ).prod ν) (Set.Ioc s t ×ˢ B) < ⊤ →
    ∀ᵐ ω ∂P, N.N ω (Set.Ioc s t ×ˢ B) =
      ProbabilityTheory.poissonRandomMeasure K X ω (Set.Ioc s t ×ˢ B)
  /-- Band-integral agreement: the compensated band integrals agree as `L²`
  elements (stated as a pointwise a.e. equality of the representing
  functions). -/
  band_agree : ∀ (A : Set ℝ) (t : ℝ≥0)
    (hf : MemLp ((Set.Ioc 0 (t : ℝ) ×ˢ A).indicator fun p : ℝ × ℝ => p.2)
      2 ((volume : Measure ℝ).prod ν)),
    ∀ᵐ ω ∂P,
      (∫ p in Set.Ioc 0 (t : ℝ) ×ˢ A, p.2 ∂(N.N ω)) -
        (t : ℝ) * ∫ x in A, x ∂ν =
      ⇑(ProbabilityTheory.compensatedPoissonIntegral pointFamily
        (hf.toLp ((Set.Ioc 0 (t : ℝ) ×ˢ A).indicator
          fun p : ℝ × ℝ => p.2))) ω
  /-- The `L²`-limit identification (C2 as a field, once proved). -/
  limit_agree : ∀ (hν : ProbabilityTheory.IsLevyMeasure ν) (t : ℝ≥0),
    ∀ᵐ ω ∂P, Xsmall t ω =
      ⇑(ProbabilityTheory.levyCompensatedSmallJump pointFamily hν (t : ℝ)) ω

end Levy
end Ch10
end Kyprianou


