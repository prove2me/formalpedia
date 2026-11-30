-- Prove2me | Definitions.hex_62.hex_db.Def_OAI_Analysis_TriangularHilbert_CyclicHomogeneity
-- name    : OAI_Analysis_TriangularHilbert_CyclicHomogeneity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T01:26:11.003851+00:00
-- url     : https://prove2.me/theorems/62db580c-69f8-43af-8504-695be3781893
-- title:
--   The $L^{3/2}$ norm of the cyclic maximal function
-- statement:
--   For functions $B,C$ on the plane, let $\mathrm{cyclicMax}(B,C)(z)$ be the supremum over rational truncations $0<q_1<q_2$ of $\bigl|\int B(z_2,c)C(c,z_1)\frac{\mathbf 1_{q_1<|t|\le q_2}}t\,dc\bigr|$ with $t=z_1+z_2+c$.
--
--   The cyclic norm is
--   $$
--   \mathrm{cyclicNorm}(B,C)=\Bigl(\int_{\mathbb R^2}\mathrm{cyclicMax}(B,C)(z)^{3/2}\,dz\Bigr)^{2/3}\in[0,\infty],
--   $$
--   computed as a lower Lebesgue integral. It vanishes when $B=0$ or $C=0$, and it is the quantity bounded in the main estimate.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/TriangularHilbert/CyclicHomogeneity.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/CyclicHomogeneity.lean by skeleton subtraction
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
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing
import Definitions.hex_46.hex_64.Def_OAI_Analysis_TriangularHilbert_GridCell
import Definitions.hex_16.hex_1f.Def_OAI_Analysis_TriangularHilbert_Quantization
import Definitions.hex_b1.hex_3d.Def_OAI_Analysis_TriangularHilbert_GridLine
import Definitions.hex_a4.hex_84.Def_OAI_Analysis_TriangularHilbert_BoundedBox
import Definitions.hex_4f.hex_fc.Def_OAI_Analysis_TriangularHilbert_SampledOutput
import Definitions.hex_e4.hex_6a.Def_OAI_Analysis_TriangularHilbert_CyclicSlice
import Definitions.hex_e5.hex_73.Def_OAI_Analysis_TriangularHilbert_RationalSup
import Definitions.hex_52.hex_e1.Def_OAI_Analysis_TriangularHilbert_FiniteMoment
import Definitions.hex_ce.hex_80.Def_OAI_Analysis_TriangularHilbert_SampledMoment
import Definitions.hex_41.hex_fa.Def_OAI_Analysis_TriangularHilbert_FiniteDual
import Definitions.hex_62.hex_54.Def_OAI_Analysis_TriangularHilbert_DiscreteMax
import Definitions.hex_39.hex_86.Def_OAI_Analysis_TriangularHilbert_CyclicMaxMoment

namespace OAI

section
namespace TriangularHilbert
open MeasureTheory MeasureTheory.Measure Heat Filter
open scoped ENNReal
noncomputable section

def cyclicNorm (B C : Plane → ℂ) : ℝ≥0∞ :=
  (∫⁻ z : Plane, cyclicMax B C z ^ ((3:ℝ)/2)) ^ ((2:ℝ)/3)

@[simp] lemma cyclicNorm_zero_left (C : Plane → ℂ) : cyclicNorm 0 C = 0 := by
  simp [cyclicNorm,cyclicMax,cyclicKernelOutput]
@[simp] lemma cyclicNorm_zero_right (B : Plane → ℂ) : cyclicNorm B 0 = 0 := by
  simp [cyclicNorm,cyclicMax,cyclicKernelOutput]

end
end TriangularHilbert
end

end OAI


