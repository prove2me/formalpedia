-- Prove2me | Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
-- name    : OAI_Analysis_TriangularHilbert_PlaneDom
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T23:30:27.780444+00:00
-- url     : https://prove2.me/theorems/8d193a79-1c81-4919-b580-d2e91d314cc8
-- title:
--   Root coefficients for dominating heat weights
-- statement:
--   The Gaussian density is $\phi_\sigma(t)=(2\pi\sigma)^{-1/2}e^{-t^2/(2\sigma)}$, and the heat weight of a grid point $u$ with mesh $h$, centre $p$ and variance $\sigma$ is $h\,\phi_\sigma(u-p)$.
--
--   For real parameters $h,a,b,u$ the root coefficient is
--   $$
--   \mathrm{rootCoefficient}(h,a,b,u)=\sqrt{\frac{h}{\sqrt{2\pi a}}\,e^{u^2/(2b)}} .
--   $$
--   It arises when the square root of a heat weight $h\,\phi_\sigma(u-p)$ is bounded, uniformly for $\sigma$ in a compact range, by a constant depending on $u$ times a Gaussian in the centre $p$. Such domination makes heat energies integrable over the plane of centres.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/TriangularHilbert/PlaneDom.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/PlaneDom.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the TriangularHilbert mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart

namespace OAI

universe uι

section
namespace TriangularHilbert.Heat
open MatrixEnergy MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

def rootCoefficient (h a b u : ℝ) : ℝ :=
  Real.sqrt (h * (Real.sqrt (2*Real.pi*a))⁻¹ * Real.exp (u^2/(2*b)))

end
end TriangularHilbert.Heat
end

end OAI


