-- Prove2me | Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:34.145931+00:00
-- url     : https://prove2.me/theorems/3095674f-75e8-5676-a02d-01f407e0152f
-- title:
--   Dens VDx
-- statement:
--   Definitions and structural lemmas for Dens VDx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVDx.lean

import Mathlib
import Definitions.hex_1e.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDxSt
import Definitions.hex_1b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSecSt
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct
end PI.VolStabS


