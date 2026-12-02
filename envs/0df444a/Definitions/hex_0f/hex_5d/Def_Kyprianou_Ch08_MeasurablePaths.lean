-- Prove2me | Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
-- name    : Kyprianou_Ch08_MeasurablePaths
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-01T07:20:58.136157+00:00
-- url     : https://prove2.me/theorems/0f5df96f-d9e9-5551-bce2-5f98d0c564d4
-- title:
--   Measurable and right-continuous path families
-- statement:
--   The standing hypothesis on the sample paths of a Levy-type process, packaged as a platform definition.
--
--   Let $X: [0,\infty) \to \Omega \to \mathbb{R}$ be a path family on a measurable space $(\Omega, \mathcal{F})$.  The definition $HasMeasurableRightContinuousPaths$ bundles the two path properties that Kyprianou (2006), Chapter 8, assumes throughout, and that the platform's $SpectrallyNegativeModel$ cannot express.
--
--   First, **measurability of the time slices**: for every $t \ge 0$ the map $\omega \mapsto X(t)(\omega)$ is $\mathcal{F}$-measurable.  Without it even the level-crossing event of a single time, $\{\omega \mid X(t)(\omega) < a\}$, need not be measurable, so no passage-time event can be.
--
--   Second, **pointwise right-continuity**: for every $t \ge 0$, every $\omega$, and every $\eta > 0$ there is $\delta > 0$ such that $\lvert X(s)(\omega) - X(t)(\omega) \rvert < \eta$ whenever $t < s < t + \delta$.  Equivalently, for each $\omega$ the map $s \mapsto X(s)(\omega)$ is right-continuous at every $t$.
--
--   Right-continuity is not decoration: it is what makes the last exit time and the first passage time measurable at all.  The last exit event $\{\tau^- \le t\}$ is an intersection over an *uncountable* index set, and a $\sigma$-algebra is not closed under uncountable intersections, so measurability of the time slices alone does not suffice.  Right-continuity repairs it.  If the path is strictly negative at a time $s$, then it is strictly negative on a whole right-neighbourhood of $s$; that neighbourhood contains a rational time, so the event "the path is negative at some time after $t$" is a *countable* union of measurable events, and its complement - the last exit event - is measurable.  The same argument, propagating a crossing of a level to the right, handles the first passage time.
--
--   The platform's $SpectrallyNegativeModel$ carries the law, the Levy-process structure and the Levy-Khintchine triple, but $IsLevyProcess$ asserts only $start_zero$, $indep_increments$, $stationary_increments$ and $cadlag_ae$; the last is an almost-sure statement about the path and the other three say nothing about how the path depends on the sample point.  The structure also has no filtration, so the phrase "the event is measurable at time $t$" cannot even be written down against it.  This definition supplies both.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, the standing hypothesis on the sample paths of a Levy-type process (measurable paths, right-continuous sample paths).

/-
Copyright (c) 2026 LeanLevy Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: LeanLevy Contributors.
-/
import Mathlib

/-!
# Measurable and right-continuous path families

Kyprianou (2006) works throughout with a Lévy-type process whose sample paths are
measurable functions of the sample point and are right-continuous (in fact càdlàg,
almost surely).  The platform's `Kyprianou.Ch08.SpectrallyNegativeModel` carries the
law, the Lévy-process structure and the Lévy-Khintchine triple, but it carries
**neither** of those two path properties:

* `ProbabilityTheory.IsLevyProcess` asserts `start_zero`, `indep_increments`,
  `stationary_increments` and `cadlag_ae`.  The last of these is an *almost sure*
  statement about the path, and the other three say nothing at all about how the path
  depends on the sample point.  In particular the map `t ↦ X t ω` is never assumed to
  be measurable.

* the structure has no filtration, so even the phrase "the event is measurable at
  time `t`" cannot be written down against it.

This module supplies the missing capability as a single reusable definition.  It is
the hypothesis under which the *last exit time* and the *first passage time* of the
path become measurable events, i.e. under which the platform's `lastNegativeVisit`
and `tauPlus` become stopping times.

The right-continuity hypothesis is stated in the ε-δ form

```
∀ t, ∀ ω, ∀ η > 0, ∃ δ > 0, ∀ s, t < s → s < t + δ → |X s ω - X t ω| < η
```

which is exactly pointwise right-continuity of the map `s ↦ X s ω`, and which is the
form in which it is used: negativity of the path at a time propagates to a whole
right-neighbourhood of that time, and that is what turns an *uncountable* union of
measurable events into a *countable* one.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08

/-- **Measurable and right-continuous path family.**

`X : ℝ≥0 → Ω → ℝ` is a *measurable right-continuous path family* on the measurable
space `Ω` when

1. every time slice `t ↦ X t` is a measurable map `Ω → ℝ`, and
2. every sample path `ω ↦ (s ↦ X s ω)` is right-continuous, in the ε-δ sense that
   for every `t`, every `ω` and every `η > 0` there is `δ > 0` such that
   `|X s ω - X t ω| < η` whenever `t < s < t + δ`.

This is the standing hypothesis on the sample paths of Kyprianou (2006) for a
Lévy-type process, and it is the hypothesis that the platform's
`SpectrallyNegativeModel` does not carry.

The two components are needed for different reasons.

Measurability of the time slices makes the events `{ω | X t ω < a}` measurable for
every fixed `t` and `a`; without it not even the level-crossing event of a *single*
time is measurable.

Right-continuity is what makes the *last exit* and *first passage* events measurable.
Those events are intersections over an uncountable index set — the path may cross a
level at a time that is not rational — and a σ-algebra is not closed under
uncountable intersections.  Right-continuity repairs this: if the path is strictly
negative at a time `s`, then it is strictly negative on a whole right-neighbourhood
of `s`, and that neighbourhood contains a rational time, so the event "the path is
negative at some time after `t`" is a *countable* union of measurable events.  The
same argument, propagating the crossing to the right, handles the first passage.
-/
def HasMeasurableRightContinuousPaths {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t : ℝ≥0, Measurable (X t)) ∧
  (∀ t : ℝ≥0, ∀ ω : Ω, ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0,
      (t : ℝ) < (s : ℝ) → (s : ℝ) < (t : ℝ) + δ →
      |X s ω - X t ω| < η)

end Kyprianou.Ch08


