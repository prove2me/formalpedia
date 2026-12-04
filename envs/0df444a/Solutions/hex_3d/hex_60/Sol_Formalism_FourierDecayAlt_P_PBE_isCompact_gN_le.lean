-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.isCompact_gN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:31:54.109703+00:00
-- url     : https://prove2.me/submissions/d58f4b53-f5e5-4dd5-a9e9-b723d0e7d487

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_cb.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfCk
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Theorems.hex_10.hex_d5.Thm_CCRuleCW_entry_le_gN
import Theorems.hex_81.hex_52.Thm_Formalism_FourierDecayAlt_P_B6_gN_continuous
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx3_entry_le_gN
import Theorems.hex_7d.hex_93.Thm_Formalism_FourierDecayAlt_P_ListSumSplittings_entry_le_gN
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN
import Theorems.hex_05.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_entry_le_gN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution (k r : ℕ) (R : ℝ) : IsCompact {g : B.Mat k r | B.gN g ≤ R} := by
  have hcl : IsClosed {g : B.Mat k r | B.gN g ≤ R} := isClosed_le Formalism.FourierDecayAlt.P.B6.gN_continuous continuous_const
  refine (isCompact_closedBall (0 : B.Mat k r) R).of_isClosed_subset hcl ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Matrix.norm_le_iff ((norm_nonneg _).trans ((Formalism.FourierDecayAlt.P.Dx3.entry_le_gN g 0 0).trans hg))).2 ?_
  intro i j
  exact (Formalism.FourierDecayAlt.P.Dx3.entry_le_gN g i j).trans hg
end Formalism.FourierDecayAlt.P.PBE
