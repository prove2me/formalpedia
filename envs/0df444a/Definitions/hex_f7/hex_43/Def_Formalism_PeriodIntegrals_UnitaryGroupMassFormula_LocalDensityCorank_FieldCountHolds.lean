-- Prove2me | Definitions.hex_f7.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_FieldCountHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_FieldCountHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:16:44.228299+00:00
-- url     : https://prove2.me/theorems/f743fa6b-a484-44e5-b78f-3aecf0a1727d
-- title:
--   Field Count Holds
-- statement:
--   Definitions and structural lemmas for Field Count Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/FieldCountHolds.lean

import Mathlib
import Definitions.hex_da.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardCount
import Definitions.hex_c9.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalDensityIntegral
import Definitions.hex_21.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCount
import Definitions.hex_49.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlatBasisOf
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.LocDensCorank
open Formalism.MainNotions.S ValuativeRel PI.UnitaryGroupMassFormula.CntFormula
open Classical
end PI.UnitaryGroupMassFormula.LocDensCorank


