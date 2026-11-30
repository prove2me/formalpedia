-- Prove2me | Definitions.hex_c1.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:55.157603+00:00
-- url     : https://prove2.me/theorems/c16d159a-8916-5b21-adae-3045f6e366a5
-- title:
--   Positive Weight Holds
-- statement:
--   Definitions and structural lemmas for Positive Weight Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/PositiveWeightHolds.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.UnitaryGroupMassFormula.BetaModX
section D7
open PI.UnitaryGroupMassFormula.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.UnitaryGroupMassFormula.BetaModX


