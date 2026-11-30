-- Prove2me | Definitions.hex_e7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightInvariantCompact
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightInvariantCompact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:26:23.19956+00:00
-- url     : https://prove2.me/theorems/e74f0dae-c4fe-56bb-90cc-4b8e1ed5ab12
-- title:
--   Right Invariant Compact
-- statement:
--   Definitions and structural lemmas for Right Invariant Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/RightInvariantCompact.lean

import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypR
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
open PI.LocMassTypW
end PI.LocMassTypR


