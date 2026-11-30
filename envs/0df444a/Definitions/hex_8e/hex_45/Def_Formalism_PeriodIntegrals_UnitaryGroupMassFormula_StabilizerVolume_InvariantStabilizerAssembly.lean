-- Prove2me | Definitions.hex_8e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvariantStabilizerAssembly
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvariantStabilizerAssembly
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:46:11.006084+00:00
-- url     : https://prove2.me/theorems/8e4550d5-cf16-5f8f-8575-402fe0e9e177
-- title:
--   Invariant Stabilizer Assembly
-- statement:
--   Definitions and structural lemmas for Invariant Stabilizer Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/InvariantStabilizerAssembly.lean

import Mathlib
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
import Definitions.hex_c5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStabFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.InvariantStabilizerAssembly
open PI.VolStabS MeasureTheory Measure Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField PI.VolFromSW
open scoped TensorProduct
end PI.VolStabS.InvariantStabilizerAssembly


