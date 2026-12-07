-- Prove2me | Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
-- name    : Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T07:19:44.326974+00:00
-- url     : https://prove2.me/theorems/029b76f9-c758-5cee-8626-7b895ca30ca5
-- title:
--   Atomicity pi-system for the KLS Poisson random measure (KLS-side mirror of the F000 atomicity module)
-- statement:
--   A countable pi-system generating the sigma-algebra of the time-mark space, for the KLSModular Poisson random measure. Let E be a countably generated measurable mark space. The set markPiSystem E is the collection of finite intersections of the countable generating sequence of the product space (real numbers times E); it is a pi-system, and the sigma-algebra it generates is the product sigma-algebra. This is the pi-system infrastructure used to prove that a Poisson random measure restricted to a window of finite intensity is integer-valued almost surely, by a Dynkin-system argument.
--
--   This module mirrors Def_LevyStochCalc_Poisson_Atomic_F000, re-proved natively for the KLSModular Poisson random measure. The F000 original cannot be imported alongside the KLS definition, because both modules declare the Poisson random measure structure under the same name, so this mirror imports only the KLS Poisson random measure definition, the integer-valued-measure definitions, and the source proof of the pi-system fact.
--
--   **Formalization Note** The pi-system fact is cited from the SourceProof definition, which imports only the integer-valued-measure F001 definition.
-- source:
--   Mirror of Def_LevyStochCalc_Poisson_Atomic_F000 (Prove2Me definition 1cf5b480-...), re-proved natively for Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure (92289c3b-...); Ch10 Build 10 Phase 0 SCOPE section 2 Part (1), step N0.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_7c.hex_73.Def_LevyStochCalc_Probability_IntegerValuedMeasure_F002
import Definitions.hex_31.hex_98.Def_LevyStochCalc_Probability_IntegerValuedMeasure_F003
import Definitions.hex_c6.hex_2a.Def_SourceProof_adf2db00933ba5955625daf4

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Atomicity of a Poisson random measure on a finite-activity window (KLS side)

Mirror of the F000 atomicity module, re-proved natively for the
KLSModular Poisson random measure (`Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure`).
The F000 original cannot be imported alongside the KLS definition: both modules declare
`LevyStochCalc.Poisson.PoissonRandomMeasure` (and `poissonMeasureENN`,
`referenceIntensity`, `PoissonRandomMeasure.compensated`) with textually identical
bodies, so importing both in one file fails. This mirror defines the same countable
generating π-system infrastructure — `markPiSystem`, `generateFrom_markPiSystem`,
`isPiSystem_markPiSystem` — while importing only the KLS PRM Def, the
`IntegerValuedMeasure` F002/F003 Defs, and the `SourceProof` def for the π-system
fact, none of which transitively touches any F000 PRM module.

A Poisson random measure carries a natural mass on each measurable set of finite intensity, one
set at a time and only almost surely. Over a window of finite intensity the counts on a countable
generating π-system are simultaneously natural on a single event of full measure, and the sets of
natural mass form a Dynkin system, so on that event the restricted measure is integer-valued. On
a countably separated mark space it is then a finite sum of Dirac masses.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section CountablyGenerated

variable [MeasurableSpace.CountablyGenerated E]

/-- A countable π-system generating the σ-algebra of the time–mark space. -/
noncomputable def markPiSystem (E : Type v) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] : Set (Set (ℝ × E)) :=
  Probability.finInters (MeasurableSpace.natGeneratingSequence (ℝ × E))
theorem generateFrom_markPiSystem :
    MeasurableSpace.generateFrom (markPiSystem E)
      = (inferInstance : MeasurableSpace (ℝ × E)) := by
  rw [markPiSystem, Probability.generateFrom_finInters,
    MeasurableSpace.generateFrom_natGeneratingSequence]
theorem isPiSystem_markPiSystem : IsPiSystem (markPiSystem E) :=
  _root_.Prove2MeSourceProof.h_adf2db00933ba5955625daf4 _
end CountablyGenerated

section Atomic

variable [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]

end Atomic

end LevyStochCalc.Poisson


