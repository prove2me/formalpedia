-- Prove2me | Definitions.hex_cc.hex_48.Def_OAI_Analysis_CoulombTransport_CenterAxis
-- name    : OAI_Analysis_CoulombTransport_CenterAxis
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T19:33:45.409858+00:00
-- url     : https://prove2.me/theorems/cc48e519-7af6-4855-af33-869d5768da58
-- title:
--   The five centers in terms of the axis vectors
-- statement:
--   Let $e_0=(1,0,0)$ and $e_1=(0,1,0)$ denote the first two axis vectors of $\mathbb{R}^3$. The five centers of the construction satisfy
--   $$
--   P_0=0,\quad P_1=e_0,\quad P_2=-e_0,\quad P_3=e_1,\quad P_4=-e_1 .
--   $$
--
--   The finite center certificate and the analytic branch construction therefore use the same points.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/CenterAxis.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/CenterAxis.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the CoulombCounterexample mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward
import Definitions.hex_1a.hex_fc.Def_OAI_Analysis_CoulombTransport_GluedCertificate
import Definitions.hex_b5.hex_64.Def_OAI_Analysis_CoulombTransport_GoodTypePermutation
import Definitions.hex_9c.hex_5d.Def_OAI_Analysis_CoulombTransport_IsometryTransport
import Definitions.hex_98.hex_49.Def_OAI_Analysis_CoulombTransport_SmoothBranchMarginal
import Definitions.hex_8c.hex_7d.Def_OAI_Analysis_CoulombTransport_StateDual
import Definitions.hex_f7.hex_09.Def_OAI_Analysis_CoulombTransport_CoulombSupportExistence
import Definitions.hex_c9.hex_9c.Def_OAI_Analysis_CoulombTransport_FiveComponentGeometry

namespace OAI

noncomputable section

namespace Problem356.CenterAxis

open CenterCertificate CoulombCalculus

/-- The finite certificate and the analytic construction use the same central point. -/
@[simp] theorem point_zero : point 0 = (0 : E3) := by
  simp [point]

/-- The first positive component is the first analytic axis. -/
@[simp] theorem point_one : point 1 = axisVector 0 := by
  ext i
  fin_cases i <;> norm_num [point, axisVector]

/-- The first negative component is opposite to the first analytic axis. -/
@[simp] theorem point_two : point 2 = -axisVector 0 := by
  change (!₂[-1, 0, 0] : E3) = -axisVector 0
  ext i
  fin_cases i <;> norm_num [point, axisVector]

/-- The second positive component is the second analytic axis. -/
@[simp] theorem point_three : point 3 = axisVector 1 := by
  change (!₂[0, 1, 0] : E3) = axisVector 1
  ext i
  fin_cases i <;> norm_num [point, axisVector]

/-- The second negative component is opposite to the second analytic axis. -/
@[simp] theorem point_four : point 4 = -axisVector 1 := by
  change (!₂[0, -1, 0] : E3) = -axisVector 1
  ext i
  fin_cases i <;> norm_num [point, axisVector]

end Problem356.CenterAxis

end

end OAI


