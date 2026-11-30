-- Prove2me | Definitions.hex_44.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:44:18.583272+00:00
-- url     : https://prove2.me/theorems/4405605d-b2c7-50f1-830c-02d0b2b8e317
-- title:
--   Is Field Of Nonsq
-- statement:
--   Definitions and structural lemmas for Is Field Of Nonsq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/IsFieldOfNonsq.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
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
namespace PI.LocHerm.OProj
section Fld
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end Fld
end PI.LocHerm.OProj


