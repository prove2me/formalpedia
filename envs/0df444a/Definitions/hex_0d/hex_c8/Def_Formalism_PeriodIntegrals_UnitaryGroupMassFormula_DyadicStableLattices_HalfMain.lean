-- Prove2me | Definitions.hex_0d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:35.167527+00:00
-- url     : https://prove2.me/theorems/0dc8e6dc-d78d-4124-a44f-6cb1aaf2fc14
-- title:
--   Half Main
-- statement:
--   Definitions and structural lemmas for Half Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/HalfMain.lean

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.GoodTwo.HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
end PI.GoodTwo.HalfW


