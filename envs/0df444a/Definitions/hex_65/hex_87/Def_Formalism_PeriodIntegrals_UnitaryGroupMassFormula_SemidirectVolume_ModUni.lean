-- Prove2me | Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:12:04.498055+00:00
-- url     : https://prove2.me/theorems/65870c4d-212a-491f-951f-ead04f9d857b
-- title:
--   Mod Uni
-- statement:
--   Definitions and structural lemmas for Mod Uni, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModUni.lean

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
namespace Dat
variable {D : Dat A n r}
end Dat
end PI.VolSemiDirect.W.PG


