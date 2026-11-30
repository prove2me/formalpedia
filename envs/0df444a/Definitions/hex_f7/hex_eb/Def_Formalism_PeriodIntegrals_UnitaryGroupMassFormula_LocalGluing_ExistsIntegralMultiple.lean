-- Prove2me | Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:44:21.100973+00:00
-- url     : https://prove2.me/theorems/f7eb8659-e5c8-5cb5-9617-08f65b45b7b1
-- title:
--   Exists Integral Multiple
-- statement:
--   Definitions and structural lemmas for Exists Integral Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/ExistsIntegralMultiple.lean

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm.Glue
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end
end PI.LocHerm.Glue


