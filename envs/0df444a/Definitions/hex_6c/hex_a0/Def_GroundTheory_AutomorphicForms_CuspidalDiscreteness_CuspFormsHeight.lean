-- Prove2me | Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:21:12.937132+00:00
-- url     : https://prove2.me/theorems/6ca08750-1bd4-59ff-b4d8-776a7dfd85d7
-- title:
--   Cusp Forms Height
-- statement:
--   Definitions and structural lemmas for Cusp Forms Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsHeight.lean

import Mathlib
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end CuspidalSpectrum
end
end GroundTheory.Automorphic


