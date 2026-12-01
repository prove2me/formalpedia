-- Prove2me | Definitions.hex_a0.hex_ae.Def_Kyprianou_Ch08_StrongMarkovLaw
-- name    : Kyprianou_Ch08_StrongMarkovLaw
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-01T03:49:11.746315+00:00
-- url     : https://prove2.me/theorems/a0aee52f-b4ac-5667-ad57-817f6ea6eef3
-- title:
--   The strong Markov restart law at a bounded stopping time
-- statement:
--   The strong Markov restart law for a spectrally negative Levy process at a bounded stopping time, packaged as a platform definition so that statements about a restart at a stopping time can be written down at all.
--
--   Let $X: [0,\infty) \to \Omega \to \mathbb{R}$ be a path on a filtered probability space $(\Omega, \mathcal{F}, P)$, let $\tau: \Omega \to [0,\infty)$ be a stopping time with $\tau \le T$, let $c: \Omega \to \mathbb{R}$ be a level, let $w: \Omega \to \mathbb{R}$ be a non-negative weight, and let $f: \mathbb{R} \to ([0,\infty) \to \mathbb{R}) \to \mathbb{R}$ be a functional of a path shifted by a level.
--
--   The law says that the future of $X$ after $\tau$, relative to the past at a time $t \le T$, has the law of a **fresh independent copy** of $X$.  The path restarted at $\tau$ is $s \mapsto c(\omega) + X(\tau(\omega) + s)(\omega) - X(\tau(\omega))(\omega)$: the level plus the increments after $\tau$.  The fresh copy is $s \mapsto c(\omega) + X(s)(\eta)$: the level plus the increments from the origin, at a **fresh** sample point $\eta$ — the inner integral over $\eta$ is exactly what makes the copy independent of the past.
--
--   Concretely, on every event $A$ measurable at time $t \le T$, and for every level $c$ and weight $w$ measurable at time $t$ — so that they are determined by the past and not by the future —
--
--   $$\int_\Omega w(\omega) \, f\big(c(\omega),\, s \mapsto c(\omega) + X(\tau(\omega) + s)(\omega) - X(\tau(\omega))(\omega)\big)\, dP(\omega)\big|_A
--   = P(A) \int_\Omega \left( \int_\Omega w(\omega) \, f\big(c(\omega),\, s \mapsto c(\omega) + X(s)(\eta)\big)\, dP(\eta) \right) dP(\omega).$$
--
--   This is the capability that Kyprianou (2006), Exercise 8.10(iii), needs.  The platform's `SpectrallyNegativeModel` carries no filtration, so no statement about a restart at a stopping time can be written down against it; the `AvramDividend.Classical.SpectrallyNegativeLevy` structure does carry a filtration, and this definition is the hypothesis that makes its Exercise 8.10(iii) statements well posed.
--
--   It replaces the earlier `Kyprianou_Ch08_StrongMarkov` and `Kyprianou_Ch08_StrongMarkovTop`, which are retired: they stated the right-hand side with the same sample point rather than a fresh copy, and did not restrict the past time.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, Exercise 8.10(iii), physical PDF page 234.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- **The strong Markov restart law at a bounded stopping time.**

Let `X : ℝ≥0 → Ω → ℝ` be a path on a filtered probability space `(Ω, 𝓕, P)`, let
`τ : Ω → ℝ≥0` be a stopping time bounded by `T`, let `c : Ω → ℝ` be a level, let `w : Ω → ℝ`
be a non-negative weight, and let `f : ℝ → (ℝ≥0 → ℝ) → ℝ` be a functional of a path shifted by
a level.

The law says that the future of `X` after `τ`, **relative to the past at a time `t ≤ T`**,
has the law of a *fresh independent copy* of `X`:

* on the left, the path restarted at `τ` is `s ↦ c ω + X (τ ω + s) ω - X (τ ω) ω` — the level,
  plus the increments of `X` after `τ`;
* on the right, the fresh copy is `s ↦ c ω + X s η` — the level, plus the increments of `X`
  from the origin, at a **fresh** sample point `η`.  The inner integral over `η` is what makes
  the copy independent of the past; using the same sample point would be false.

Concretely, on every event `A` that is measurable at time `t ≤ T`, and for every level `c` and
weight `w` that are measurable at time `t` — so that they are determined by the past and not
by the future — the expectation of the weight times `f` applied to the restarted path, over
`A`, is the probability of `A` times the expectation of the weight times `f` applied to the
fresh copy.

This is the capability that Kyprianou (2006), Exercise 8.10(iii), needs and that the
platform's `SpectrallyNegativeModel` cannot carry: that structure has no filtration, so no
statement about a restart at a stopping time can even be written down there. -/
def StrongMarkovRestartLaw {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0) : Prop :=
  (∀ ω, τ ω ≤ T) ∧
  ∀ (c w : Ω → ℝ) (f : ℝ → (ℝ≥0 → ℝ) → ℝ),
    (∀ a : ℝ, Measurable (f a)) → (∀ ω, 0 ≤ w ω) →
    ∀ (t : ℝ≥0) (A : Set Ω),
      t ≤ T →
      @MeasurableSet Ω (𝓕 t) A →
      @Measurable Ω ℝ (𝓕 t) inferInstance c →
      @Measurable Ω ℝ (𝓕 t) inferInstance w →
      (∫ ω, w ω * f (c ω)
          (fun s : ℝ≥0 => c ω + X (τ ω + s) ω - X (τ ω) ω) ∂P.restrict A) =
        (P A).toReal *
          (∫ ω, (∫ η, w ω * f (c ω) (fun s : ℝ≥0 => c ω + X s η) ∂P) ∂P)

end Kyprianou.Ch08.StageB


