-- Prove2me | solution 4 for PI.BesselDerivW.liftA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:59.284468+00:00
-- url     : https://prove2.me/submissions/fec78f4d-5729-4802-84c1-5fc3b312cf0f

import Mathlib
import Definitions.hex_dd.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_LiftAOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section
open PI PI.BesselDerivW
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution (a : E →L[ℝ] E) (p : ℝ × E) : liftA a p = (0, a p.2) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold liftA; first | rfl | simp_all | ring | omega | grind | aesop)
