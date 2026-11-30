-- Prove2me | Definitions.hex_a0.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_EntAtDOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_EntAtDOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:42:34.993665+00:00
-- url     : https://prove2.me/theorems/a0a0b609-9938-5673-915c-fc74b7712260
-- title:
--   Ent At DOf
-- statement:
--   Definitions and structural lemmas for Ent At DOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/EntAtDOf.lean

import Mathlib
import Definitions.hex_82.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_CardCellsEqSumRowLen
import Definitions.hex_f4.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_CoreTermLe
import Definitions.hex_d9.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Expand
import Definitions.hex_86.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Vanish
import Definitions.hex_ca.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_HeartPderivMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.EntAtD.W
open PI.EntAtD
end PI.EntAtD.W


