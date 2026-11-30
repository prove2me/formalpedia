-- Prove2me | Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
-- name    : OAI_Analysis_CoulombTransport_LocalBranchMeasure
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T19:10:53.569963+00:00
-- url     : https://prove2.me/theorems/f0453740-8bfa-4b59-83dc-09377dbd98b5
-- title:
--   Extending a local branch by a constant
-- statement:
--   For a local homeomorphism $e$ between topological spaces and a point $z$, the extended branch is the total function
--   $$
--   \tilde e(x)=\begin{cases}e(x),&x\in\mathrm{source}(e),\\z,&\text{otherwise}.\end{cases}
--   $$
--   It agrees with $e$ on the source.
--
--   Extended branches are measurable total maps, so they can be used to push measures forward.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/LocalBranchMeasure.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/LocalBranchMeasure.lean by skeleton subtraction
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

namespace OAI

universe uAlpha uBeta

noncomputable section

open MeasureTheory Set

namespace Problem356
namespace LocalBranchMeasure

variable {α : Type uAlpha} {β : Type uBeta} [TopologicalSpace α] [TopologicalSpace β]
  [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]

/-- A local branch extended by a fixed value outside its source. -/
def extendedBranch (e : OpenPartialHomeomorph α β) (z : β) : α → β := by
  classical
  exact e.source.piecewise e (fun _ => z)

omit [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β] in
@[simp] theorem extendedBranch_apply_of_mem
    (e : OpenPartialHomeomorph α β) (z : β) {x : α} (hx : x ∈ e.source) :
    extendedBranch e z x = e x := by
  classical
  simp [extendedBranch, hx]

end LocalBranchMeasure
end Problem356

end

end OAI


