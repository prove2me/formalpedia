-- Prove2me | Definitions.hex_e0.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MinkFix
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MinkFix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:26:04.002052+00:00
-- url     : https://prove2.me/theorems/e076e8dc-0dce-5c61-9961-c545fe649693
-- title:
--   Mink Fix
-- statement:
--   Definitions and structural lemmas for Mink Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/MinkFix.lean

import Mathlib
import Definitions.hex_93.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MapEqOfIff
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module
namespace PI.UnitaryGroupMassFormula.BetaModX
section Q4
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Q : Type} [AddCommGroup Q] [Module E Q] [Module (𝓞 E) Q] [IsScalarTower (𝓞 E) E Q]
end Q4
end PI.UnitaryGroupMassFormula.BetaModX


