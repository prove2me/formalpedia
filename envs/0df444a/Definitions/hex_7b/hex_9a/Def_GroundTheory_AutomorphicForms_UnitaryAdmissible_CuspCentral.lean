-- Prove2me | Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
-- name    : GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:22:33.775938+00:00
-- url     : https://prove2.me/theorems/7b9a3f72-da9e-5b8f-bc0f-e5f9ff3c114f
-- title:
--   Cusp Central
-- statement:
--   Definitions and structural lemmas for Cusp Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspCentral.lean

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n) in

def centralExp : ℝ := ((n * Module.finrank ℚ K : ℝ))⁻¹
variable (K n) in

def centralZ : (isExpLieAlgebra K n).lieSubalgebra :=
  ⟨algebraMap ℝ (ArchMatrix K n) (centralExp K n), Submodule.mem_top⟩
end UnitaryAdmissible
end GroundTheory.Automorphic


