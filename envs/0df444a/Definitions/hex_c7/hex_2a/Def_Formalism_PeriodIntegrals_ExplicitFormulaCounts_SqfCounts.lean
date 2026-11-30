-- Prove2me | Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
-- name    : Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:21.398694+00:00
-- url     : https://prove2.me/theorems/c72ac55d-9cd9-4ffc-9490-5eff82beaa04
-- title:
--   Sqf Counts
-- statement:
--   Definitions and structural lemmas for Sqf Counts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/SqfCounts.lean

import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_22.hex_d5.Def_Formalism_PeriodIntegrals_SqfRootsInj
import Definitions.hex_0c.hex_3c.Def_Formalism_PeriodIntegrals_SqfRootShift
import Definitions.hex_19.hex_57.Def_Formalism_PeriodIntegrals_SqfDivDeg
import Definitions.hex_fb.hex_90.Def_Formalism_PeriodIntegrals_SqfPrimeFactor
import Definitions.hex_18.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootsInj
import Definitions.hex_15.hex_ad.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfRootShift
import Definitions.hex_02.hex_12.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqfDivDeg
import Definitions.hex_38.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimesDyadicRS
import Definitions.hex_3b.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreePrimeFactor_SqfPrimeFactorOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
end Formalism.MainNotions.N.LocalShareBounds


