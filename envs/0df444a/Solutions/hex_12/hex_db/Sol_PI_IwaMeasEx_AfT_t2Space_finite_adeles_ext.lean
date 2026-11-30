-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.t2Space_finite_adeles_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:45:45.111732+00:00
-- url     : https://prove2.me/submissions/fb8abbd7-659a-49cb-8ed4-ef84c6233069

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_68.hex_b6.Thm_PI_IwaMeasEx_AfT_hasBasis_nhds_zero_tAf
import Theorems.hex_24.hex_d3.Thm_PI_IwaMeasEx_AfT_isTopologicalRing_tAf
import Theorems.hex_9a.hex_f3.Thm_PI_IwaMeasEx_AfT_eq_zero_of_forall_bsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution : @T2Space (AEf I) (tAf I) := by
  letI := tAf I
  haveI := isTopologicalRing_tAf I
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro x hx
  by_contra hcon
  push_neg at hcon
  apply hx
  apply eq_zero_of_forall_bsub I x
  intro N hN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  exact hcon _ ((hasBasis_nhds_zero_tAf I).mem_of_mem trivial)
end PI.IwaMeasEx.AfT
