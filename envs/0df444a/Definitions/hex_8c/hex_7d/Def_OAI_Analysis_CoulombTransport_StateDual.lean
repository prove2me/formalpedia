-- Prove2me | Definitions.hex_8c.hex_7d.Def_OAI_Analysis_CoulombTransport_StateDual
-- name    : OAI_Analysis_CoulombTransport_StateDual
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T19:26:07.489719+00:00
-- url     : https://prove2.me/theorems/8c7de282-948a-48db-aacd-76b35724cb2c
-- title:
--   The pairing of a state vector with a state gradient
-- statement:
--   For real inner product spaces $E$ and $F$, the state dual is the continuous bilinear map on $E\times F$
--   $$
--   \bigl((u_1,u_2),(v_1,v_2)\bigr)\mapsto\langle u_1,v_1\rangle+\langle u_2,v_2\rangle .
--   $$
--
--   No inner product structure on the product is needed. It turns the two components of a gradient into the corresponding Fréchet derivative.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/StateDual.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/StateDual.lean by skeleton subtraction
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

namespace OAI

universe uE uF uP

noncomputable section

open Set
open scoped InnerProductSpace

namespace Problem356

variable (E : Type uE) (F : Type uF) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum of the two component inner products, bundled for the usual
(max-norm) product. No inner-product-space instance on the product is used. -/
def stateDual : (E × F) →L[ℝ] ((E × F) →L[ℝ] ℝ) :=
  (((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip
      (ContinuousLinearMap.fst ℝ E F)).comp
    ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ E F))) +
  (((ContinuousLinearMap.compL ℝ (E × F) F ℝ).flip
      (ContinuousLinearMap.snd ℝ E F)).comp
    ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ E F)))

@[simp] theorem stateDual_apply (u v : E × F) :
    stateDual E F u v = ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ := by
  rfl

end Problem356

end

end OAI


