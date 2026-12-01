-- Prove2me | Definitions.hex_53.hex_7a.Def_Kyprianou_Ch08_StoppingTimeLevels
-- name    : Kyprianou_Ch08_StoppingTimeLevels
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-01T03:45:12.133429+00:00
-- url     : https://prove2.me/theorems/537a6894-d306-5a86-875d-c135b9c60c31
-- title:
--   The stopping-time measurability capability
-- statement:
--   The measurability capability that the Exercise 8.10(iii) restart identity needs, packaged as a platform definition.
--
--   Let $X: [0,\infty) \to \Omega \to \mathbb{R}$ be a path on a filtered probability space $(\Omega, \mathcal{F}, P)$, let $\tau: \Omega \to [0,\infty]$ be a time, and let $q$ be a discount rate.  The definition bundles three facts.
--
--   First, $\tau$ is a stopping time for the filtration: the event $\{\tau \le t\}$ is measurable at time $t$.
--
--   Second, the discount factor at the stopping time, $\omega \mapsto e^{-q \tau(\omega)}$ with the value $0$ where $\tau(\omega) = \infty$, is measurable with respect to the past at every time.
--
--   Third, the value of the path at the stopping time, shifted by a level, $\omega \mapsto a + X(\tau(\omega))(\omega)$ with the value $a$ where $\tau(\omega) = \infty$, is measurable with respect to the past at every time.
--
--   Together with `Kyprianou_Ch08_StrongMarkovTop`, this makes the Exercise 8.10(iii) restart identity well posed: the restart law supplies the conditional law of the future after the stopping time, and this definition supplies the measurability of the two quantities that carry the stopping time.  Neither is available in the platform's `SpectrallyNegativeModel`, which has no filtration at all.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, Exercise 8.10(iii), physical PDF page 234.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- **The stopping-time measurability capability.**

`StrongMarkovRestartTop` says that the future of the path after a stopping time has the law
of a fresh copy of the process.  To use that law, the two quantities that carry the
stopping time must be measurable with respect to the past at that time: the discount factor
`exp (-q τ)` and the level `y + X τ`.

`StoppingTimeLevels` says exactly that.  It bundles three facts:

1. `τ` is a stopping time for the filtration — the platform's own `IsStoppingTime`;
2. the discount factor at `τ` is measurable with respect to the past at every time;
3. the value of the path at `τ`, shifted by a level, is measurable with respect to the past
   at every time.

On the event where the stopping time is infinite, the discount factor is `0` and the level
is the bare `a`, so that the two are defined everywhere.

This is the second half of the capability that Kyprianou (2006), Exercise 8.10(iii), needs
and that the platform's `SpectrallyNegativeModel` cannot carry: that structure has no
filtration, so neither a stopping time nor the measurability of a path at a stopping time
can even be written down against it. -/
def StoppingTimeLevels {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (τ : Ω → WithTop ℝ≥0) : Prop :=
  IsStoppingTime mΩ 𝓕 τ ∧
  (∀ t : ℝ≥0,
    @Measurable Ω ℝ (𝓕 t) inferInstance
      (fun ω : Ω =>
        match τ ω with
        | ⊤ => (0 : ℝ)
        | (u : ℝ≥0) => Real.exp (-q * (u : ℝ)))) ∧
  (∀ t : ℝ≥0, ∀ a : ℝ,
    @Measurable Ω ℝ (𝓕 t) inferInstance
      (fun ω : Ω =>
        match τ ω with
        | ⊤ => a
        | (u : ℝ≥0) => a + X u ω))

end Kyprianou.Ch08.StageB


