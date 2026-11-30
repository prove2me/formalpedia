-- Prove2me | Definitions.hex_23.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabU
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabU
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:14.708482+00:00
-- url     : https://prove2.me/theorems/23332262-7456-52b5-8078-0c6aa4fa73f2
-- title:
--   Ex Stab U
-- statement:
--   Definitions and structural lemmas for Ex Stab U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExStabU.lean

import Definitions.hex_0f.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct ENNReal NNReal Pointwise
section AbstractU
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end AbstractU
section OrbitU
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MulAction G X] [TopologicalSpace X] [MeasurableSpace X]
end OrbitU
end PI.VolStabS


