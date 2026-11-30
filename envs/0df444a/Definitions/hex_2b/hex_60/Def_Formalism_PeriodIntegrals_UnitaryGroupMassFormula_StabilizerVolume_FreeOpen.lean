-- Prove2me | Definitions.hex_2b.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FreeOpen
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FreeOpen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:43:36.807585+00:00
-- url     : https://prove2.me/theorems/2b601a0a-bf8b-5334-902d-f706297b535a
-- title:
--   Free Open
-- statement:
--   Definitions and structural lemmas for Free Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FreeOpen.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibTop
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
namespace PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW TensAllW
end PI.VolStabS


