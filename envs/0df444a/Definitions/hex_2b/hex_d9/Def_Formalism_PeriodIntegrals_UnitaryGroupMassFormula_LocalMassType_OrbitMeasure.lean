-- Prove2me | Definitions.hex_2b.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OrbitMeasure
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OrbitMeasure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:04:53.322698+00:00
-- url     : https://prove2.me/theorems/2bd9b32f-13b4-5ed6-9eb7-521f8dfc9d74
-- title:
--   Orbit Measure
-- statement:
--   Definitions and structural lemmas for Orbit Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/OrbitMeasure.lean

import Definitions.hex_34.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
end PI.LocMassTypM


