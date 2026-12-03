-- Prove2me | solution 1 for GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:07.096762+00:00
-- url     : https://prove2.me/submissions/c053e521-a529-4b0f-9b7f-594e688dcffe

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
variable [FiniteDimensional K E]
variable [IsGalois K Ω]

theorem solution
    (σ : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) (x : Ω) :
    fixingSubgroupHomeomorph E σ x = (σ : Ω ≃ₐ[K] Ω) x := by
  rfl
