-- Prove2me | solution 4 for GroundTheory.PAdicHodge.nrm_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.201125+00:00
-- url     : https://prove2.me/submissions/d19781ee-70b0-499a-815c-77c2f2179508

import Mathlib
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable {K}
theorem solution (x : Ω) : nrm K x = (letI := algebraicNormedField K Ω; ‖x‖) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
