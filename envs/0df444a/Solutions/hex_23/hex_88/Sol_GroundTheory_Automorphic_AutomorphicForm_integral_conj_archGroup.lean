-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.integral_conj_archGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:25.953907+00:00
-- url     : https://prove2.me/submissions/17c0ac62-8bbb-4c68-816f-a7b35a2a9e25

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Theorems.hex_a8.hex_d7.Thm_GroundTheory_Automorphic_AutomorphicForm_isMulRightInvariant_archGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Filter Set IsDedekindDomain NumberField
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : archGroup K n → E) (k : archGroup K n) :
    ∫ a, f (k * a * k⁻¹) ∂ν = ∫ a, f a ∂ν := by
  have := isMulRightInvariant_archGroup ν
  simp_rw [mul_assoc]
  rw [integral_mul_right_eq_self (fun a => f (k * a)) k⁻¹, integral_mul_left_eq_self]
end GroundTheory.Automorphic.AutomorphicForm
