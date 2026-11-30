-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.BoxIntegration.actP_inv_actP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:45.35737+00:00
-- url     : https://prove2.me/submissions/6c400b1d-de09-4aef-aa12-234d5a104325

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
import Theorems.hex_cd.hex_d2.Thm_P2M_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_one__2f1c231a33f8
import Theorems.hex_9c.hex_d6.Thm_PositivityTheory_RgUd_AB_BoxIntegration_polyAction_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.BoxIntegration
open PositivityTheory.RgUd.AB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}
namespace PositivityTheory.RgUd.AB.BoxIntegration
theorem _root_.solution (g : GL (Fin (n + 1)) k) (p : Mx k n × Vc k n) : actP g⁻¹ (actP g p) = p := by
  rw [← polyAction_mul, mul_inv_cancel, polyAction_one₂]
end PositivityTheory.RgUd.AB.BoxIntegration
