-- Prove2me | Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
-- name    : GroundTheory_AutomorphicForms_UnitaryAdmissible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:51:37.032073+00:00
-- url     : https://prove2.me/theorems/9140e190-6926-5293-afcb-aa4d671c5a9b
-- title:
--   Unitary Admissible
-- statement:
--   Definitions and structural lemmas for Unitary Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible.lean

import Mathlib
import Definitions.hex_b1.hex_c6.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_FiltrationCocycleLiftCriterion
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic
namespace UnitaryAdmissible
open AutomorphicForm Module Set GKTensor CompactRep
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end UnitaryAdmissible
end GroundTheory.Automorphic


