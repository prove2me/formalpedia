-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_Ioi_zero_fin_three_6422cebaa51c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:56:17.348583+00:00
-- url     : https://prove2.me/submissions/c1d0b069-0089-42c0-8945-881e4e342d2b

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
theorem solution : Finset.Ioi (0 : Fin 3) = {1, 2} := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
