-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:24.348299+00:00
-- url     : https://prove2.me/submissions/8b77c93d-1b6c-4071-8e9e-ae9440d8c046

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {A : ArchUnits K n} (hA : archIncl K n A ∈ normOneGL K n) :
    archProj K n A = ⟨archIncl K n A, hA⟩ := by
  ext1
  rw [coe_archProj, (mem_normOneGL_iff_detModule).1 hA, map_one, inv_one, mul_one]
end GroundTheory.Automorphic.CuspidalSpectrum
