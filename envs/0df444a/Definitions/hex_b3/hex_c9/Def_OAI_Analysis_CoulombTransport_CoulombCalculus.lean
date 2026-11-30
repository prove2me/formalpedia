-- Prove2me | Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
-- name    : OAI_Analysis_CoulombTransport_CoulombCalculus
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T18:57:52.62707+00:00
-- url     : https://prove2.me/theorems/b3c9bf48-8363-4088-891d-d55eae3e92bc
-- title:
--   Derivatives of the radial Coulomb interaction
-- statement:
--   In a real inner product space, away from the origin:
--
--   1. the pair interaction is $\phi(x)=|x|^{-1}$;
--   2. its gradient is $\nabla\phi(x)=-x/|x|^3$;
--   3. its Hessian is
--   $$
--   D^2\phi(x)=-\frac{I}{|x|^3}+\frac{3\,x\otimes x}{|x|^5} .
--   $$
--   The interaction and Hessian are even, $\phi(-x)=\phi(x)$, and the gradient is odd.
--
--   At a unit vector $e_k$ the Hessian has eigenvalue $2$ along $e_k$ and $-1$ transversely.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/CoulombCalculus.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/CoulombTransport/CoulombCalculus.lean by skeleton subtraction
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

namespace OAI

universe uE

noncomputable section

open scoped RealInnerProductSpace

namespace Problem356.CoulombCalculus

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued radial Coulomb interaction, used only away from the origin. -/
def pairCost (x : E) : ℝ := ‖x‖⁻¹

/-- The gradient of the real radial Coulomb interaction. -/
def pairGradient (x : E) : E := -(‖x‖ ^ 3)⁻¹ • x

/-- The Hessian of the real radial Coulomb interaction. -/
def pairHessian (x : E) : E →L[ℝ] E :=
  -(‖x‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E +
    (3 * (‖x‖ ^ 5)⁻¹) • (innerSL ℝ x).smulRight x

omit [InnerProductSpace ℝ E] in
@[simp] lemma pairCost_neg (x : E) : pairCost (-x) = pairCost x := by
  simp [pairCost]

@[simp] lemma pairGradient_neg (x : E) : pairGradient (-x) = -pairGradient x := by
  simp [pairGradient]

@[simp] lemma pairHessian_neg (x : E) : pairHessian (-x) = pairHessian x := by
  ext y
  simp [pairHessian]

end Problem356.CoulombCalculus

end

end OAI


