-- Prove2me | Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:53:48.601134+00:00
-- url     : https://prove2.me/theorems/93b0d18c-0619-5efe-a134-a86363a2579c
-- title:
--   Fib Uniq
-- statement:
--   Definitions and structural lemmas for Fib Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FibUniq.lean

import Mathlib
import Definitions.hex_4f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensGen
import Definitions.hex_d9.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibDis
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.FibUniq
open MeasureTheory Topology Set Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped ENNReal
section Gen
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  [LocallyCompactSpace X]
  {μ : Measure V} {ν : Measure X} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [ν.IsOpenPosMeasure]
  {f : V → Y} {ι : X → Y} {U : Set V} {fib1 fib2 : X → Measure V}
end Gen
section Tens
open scoped TensorProduct
open PI.VolStabS PI.VolStabS.TensAllW
end Tens
end PI.VolStabS.FibUniq


