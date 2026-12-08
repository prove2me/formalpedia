-- Prove2me | Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
-- name    : Kyprianou_Ch10_Round21_TiltedFamily
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T03:06:52.084214+00:00
-- url     : https://prove2.me/theorems/195715db-3318-597a-9001-c3071bacaa17
-- title:
--   Round-21 tilted family for Theorem 10.12
-- statement:
--   This is the interface for the survival-conditioned (tilted) population of Theorem 10.12 of Kyprianou, Chapter 10.
--
--   Let $Y$ be a continuous-state branching process on a space $\Omega$, let $\rho \geq 0$ be the right slope of the branching mechanism, and let $x > 0$ be the initial population. A tilted family packages the time-indexed family of tilted measures $\mathrm{tilted}(t)$ on the original space $\Omega$, together with the single global candidate law they descend to. At each time $t$, the tilted measure is the original law tilted by the population density $e^{\rho t} Y_t / x$ on the natural past, it is a probability measure, and the family is compatible across times: on earlier natural-past events the later tilted law agrees with the earlier one. The global law starts from the original law, is filtered by the natural past, has total mass one, agrees with the family on every finite-time event, and gives mass zero to finite extinction.
--
--   The three residual clauses of Theorem 10.12 over the proved donor $\mathrm{result\_10\_12\_v2}$ are one field each: mass-one is the per-time probability field together with the global conditioned-probability field; the filtration clause is the field stating the global law is filtered by the natural past; no-extinction is the field stating the global tilted law gives mass zero to finite extinction. No-extinction is a global field only: a per-time version is false, since in the Feller model extinction is almost surely finite while the time-$t$ tilted law still has full mass.
--
--   The space is $\Omega : \mathrm{Type}$, not $\mathrm{Type}^*$, because the donor $\mathrm{result\_10\_12\_v2}$ and the compatibility and horizon-law donors it is built over are stated at $\mathrm{Type}$, and a $\mathrm{Type}$-only theorem cannot be applied at $\mathrm{Type}^*$.
--
--   **Formalization Note** The structure is `Kyprianou.Ch10.Round21.TiltedFamily`, with fields `tilted`, `prob`, `density`, `compatible`, `law`, `law_original`, `law_filtration`, `law_conditioned`, `law_agrees`, and `law_noExtinction`, plus the two projection lemmas `TiltedFamily.tilted_univ` and `TiltedFamily.law_tilted_univ`. The platform branching mechanism `Mechanism.psi` uses the negative sign convention; the density is the platform `populationDensity` verbatim.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12; Round-21 interface repair over Proved donor result_10_12_v2 (82b57164).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity extinction)

namespace Kyprianou.Ch10.Round21

/-- Round-21 interface for the survival-conditioned (tilted) population of
Theorem 10.12 (Kyprianou, Ch. 10).

A `TiltedFamily Y ρ x` packages, on the ORIGINAL sample space `Ω`, the
time-indexed tilted family `tilted : Time → Measure Ω` together with the
single global candidate law that the family descends to. The three residual
clauses of `result_10_12` over the Proved donor `result_10_12_v2`
(82b57164-4b49-5f98-9300-83f8f9c4548d) are one field each:

* mass-one: `prob` (per time; `tilted t univ = 1`, discharged at each `t` by
  `Round9.population_density_integrates_to_one`, 025b6553, given the Bochner
  mean identity) and `law_conditioned` (global,
  `HasConditionedProbability law`, i.e. `law.tilted univ = 1`);
* filtration: `law_filtration` (`law.filtration t = naturalPast Y t`,
  statable here because the global law carries its filtration as data);
* no-extinction: `law_noExtinction` (`law.tilted {extinction < ⊤} = 0`).

Two design facts, both falsify-checked in `lane2/falsify_lane2.py`:

* No-extinction is a GLOBAL field only. A per-time version
  `∀ t, tilted t {extinction < ⊤} = 0` is FALSE: in the Feller model
  `P_x(extinction < ⊤) = 1`, so `tilted t {extinction < ⊤} = E_x[M_t] = 1`,
  not `0`. The global tilted law is a different measure (the projective
  limit on `F_∞`), not `tilted t`.
* `HasConditionedProbability` per time is carried as `prob`:
  `IsProbabilityMeasure (tilted t)` is exactly `tilted t univ = 1`, the
  content of `HasConditionedProbability` for the per-time candidate.
  A per-time `CandidateLaw` is not packaged here because its
  `filtration_increases` field would need `Monotone (naturalPast Y)` as a
  term — that is Lane 3's L0 build step (40–80 lines), not interface data.
  Constructing the global `law` field likewise consumes L0, via
  `law.filtration_increases` transported along `law_filtration`.

Compatibility (`compatible`) is the martingale-consistency of the family,
discharged by `Grey.finite_horizon_size_biased_laws_compatible`
(4b2c2e4e) given the `OriginalLawMartingaleClause`; the horizon laws it
packages exist by `Grey.canonical_population_horizon_laws` (095b72d6).

Universe: `Ω : Type`, not `Type*`. The donor `result_10_12_v2` and the
compatibility / horizon donors 4b2c2e4e and 095b72d6 are all stated at
`Type`, and a `Type`-only theorem cannot be applied at `Type*`; every
`Type*` input used here (the Core definitions, 025b6553) instantiates at
`Type 0`. A `Type*` interface could not consume the donor it is built over.

`Mechanism.psi` is the platform (NEGATIVE) sign convention for the
branching mechanism; the density below uses the platform `populationDensity`
verbatim, so no sign translation is needed inside this module. -/
structure TiltedFamily {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time) where
  /-- The time-indexed tilted family: `tilted t` is the survival-conditioned
  law at time `t`, as a measure on the original space `Ω`. -/
  tilted : Time → Measure Ω
  /-- Mass-one at each time (per-time `HasConditionedProbability`). -/
  prob : ∀ t, IsProbabilityMeasure (tilted t)
  /-- Finite-time density: on the natural past at `t`, `tilted t` is the
  original law tilted by the population density. -/
  density : ∀ (t : Time) (A : Set Ω),
    MeasurableSet[naturalPast Y t] A →
    tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x
  /-- Martingale consistency: on earlier natural-past events, the later
  tilted law agrees with the earlier one. -/
  compatible : ∀ (s t : Time), s ≤ t → ∀ A : Set Ω,
    MeasurableSet[naturalPast Y s] A → tilted t A = tilted s A
  /-- The single global candidate law the family descends to. -/
  law : Conditioning.CandidateLaw Ω
  /-- The global law starts from the original law. -/
  law_original : law.original = Y.law x
  /-- Filtration clause: the global law is filtered by the natural past. -/
  law_filtration : ∀ t : Time, law.filtration t = naturalPast Y t
  /-- Mass-one of the global law. -/
  law_conditioned : Conditioning.HasConditionedProbability law
  /-- The global law agrees with the family on every finite-time event. -/
  law_agrees : ∀ (t : Time) (A : Set Ω),
    MeasurableSet[naturalPast Y t] A → law.tilted A = tilted t A
  /-- No-extinction: the global tilted law gives mass `0` to finite
  extinction. (Global only — see the header comment.) -/
  law_noExtinction : law.tilted {ω | extinction Y ω < ⊤} = 0

/-- Per-time mass-one, as an equation: the per-time form of
`HasConditionedProbability`. -/
theorem TiltedFamily.tilted_univ {Ω : Type} [MeasurableSpace Ω]
    {Y : CSBPRaw Ω} {ρ : ℝ} {x : Time} (Fam : TiltedFamily Y ρ x)
    (t : Time) :
    Fam.tilted t Set.univ = 1 := by
  haveI : IsProbabilityMeasure (Fam.tilted t) := Fam.prob t
  exact IsProbabilityMeasure.measure_univ

/-- Global mass-one, as an equation. -/
theorem TiltedFamily.law_tilted_univ {Ω : Type} [MeasurableSpace Ω]
    {Y : CSBPRaw Ω} {ρ : ℝ} {x : Time} (Fam : TiltedFamily Y ρ x) :
    Fam.law.tilted Set.univ = 1 :=
  Fam.law_conditioned

end Kyprianou.Ch10.Round21


