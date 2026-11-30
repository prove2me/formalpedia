-- Prove2me | Definitions.hex_f6.hex_9a.Def_OAI_InformationTheory_BooleanNoise_PerspectiveInequality
-- name    : OAI_InformationTheory_BooleanNoise_PerspectiveInequality
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T10:48:00.873418+00:00
-- url     : https://prove2.me/theorems/f69a0f72-9792-4889-beef-1e634cac744d
-- title:
--   The logarithmic barrier and the auxiliary $\lambda$-combinations
-- statement:
--   Let $\lambda(z)=-\log(1-z)/z$ (with $\lambda(0)=1$) and let $\ell(b)=-\log(1-b)$ be the logarithmic barrier, with $\ell(0)=0$. Define
--   $$
--   \Phi(b)=9-b-3b^2-b^3-3(1-b^4)\lambda(b)-2(1-b^4)\lambda(b^2),
--   $$
--   $$
--   A(b)=3\ell(b^4)-b^3\ell(b)-b^2\ell(b^2),\qquad A(0)=0,
--   $$
--   and the expression
--   $$
--   A'(b)=\frac{12b^3}{1-b^4}-3b^2\ell(b)-\frac{b^3}{1-b}-2b\,\ell(b^2)-\frac{2b^3}{1-b^2}.
--   $$
--
--   These explicit elementary functions arise when the perspective inequality is reduced to a one-variable inequality in $b\in[0,1)$. Their positivity is certified by polynomial (Bernstein) bounds.
--
--   **Formalization Note** $A'$ is the derivative of $A$ on $(-1,1)$, as proved separately.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/PerspectiveInequality.lean

-- Generated from openai/math@1581d4c lean/OAI/InformationTheory/BooleanNoise/PerspectiveInequality.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the CourtadeKumar mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_fa.hex_06.Def_CourtadeKumar
import Definitions.hex_d3.hex_3c.Def_OAI_Combinatorics_GotsmanLinial_Model__CourtadeKumar
import Definitions.hex_3a.hex_d9.Def_OAI_Combinatorics_GotsmanLinial_Statement__CourtadeKumar
import Definitions.hex_ac.hex_83.Def_OAI_InformationTheory_BooleanNoise_Basic
import Definitions.hex_d5.hex_22.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise
import Definitions.hex_3b.hex_60.Def_OAI_InformationTheory_BooleanNoise_Statement
import Definitions.hex_0a.hex_a3.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars
import Definitions.hex_83.hex_ab.Def_OAI_InformationTheory_BooleanNoise_FiniteDistribution
import Definitions.hex_bd.hex_83.Def_OAI_InformationTheory_BooleanNoise_Attainment
import Definitions.hex_7a.hex_7a.Def_OAI_InformationTheory_BooleanNoise_Rearrangement
import Definitions.hex_da.hex_60.Def_OAI_InformationTheory_BooleanNoise_CurvatureCertificates
import Definitions.hex_ad.hex_86.Def_OAI_InformationTheory_BooleanNoise_ComparisonEstimates
import Definitions.hex_fc.hex_d7.Def_OAI_InformationTheory_BooleanNoise_InverseScalars
import Definitions.hex_de.hex_95.Def_OAI_InformationTheory_BooleanNoise_EntropySeries
import Definitions.hex_c6.hex_2a.Def_OAI_InformationTheory_BooleanNoise_EntropyBounds
import Definitions.hex_27.hex_70.Def_OAI_InformationTheory_BooleanNoise_MediumCurvature
import Definitions.hex_65.hex_17.Def_OAI_InformationTheory_BooleanNoise_CurvatureBounds
import Definitions.hex_28.hex_4e.Def_OAI_InformationTheory_BooleanNoise_LRegularity
import Definitions.hex_cb.hex_1a.Def_OAI_InformationTheory_BooleanNoise_SemigroupFlow
import Definitions.hex_3d.hex_1d.Def_OAI_InformationTheory_BooleanNoise_CubeSplits
import Definitions.hex_82.hex_f7.Def_OAI_InformationTheory_BooleanNoise_PairEntropy
import Definitions.hex_56.hex_cc.Def_OAI_InformationTheory_BooleanNoise_LambdaScalars
import Definitions.hex_73.hex_bc.Def_OAI_InformationTheory_BooleanNoise_JensenGaps
import Definitions.hex_a9.hex_c1.Def_OAI_InformationTheory_BooleanNoise_CubeVariance
import Definitions.hex_51.hex_f4.Def_OAI_InformationTheory_BooleanNoise_NormalizedPair
import Definitions.hex_f9.hex_47.Def_OAI_InformationTheory_BooleanNoise_PerspectiveLogTrapezoid
import Definitions.hex_79.hex_87.Def_OAI_InformationTheory_BooleanNoise_PerspectiveCalculus

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

open scoped BigOperators Topology
open Set Filter

namespace LeanBlast.CourtadeKumar

def logBarrier (b : ℝ) : ℝ := -Real.log (1 - b)

@[simp] theorem logBarrier_zero : logBarrier 0 = 0 := by simp [logBarrier]

def lambdaDerivativeFactor (b : ℝ) : ℝ :=
  9 - b - 3 * b ^ 2 - b ^ 3 - 3 * (1 - b ^ 4) * lambda b -
    2 * (1 - b ^ 4) * lambda (b ^ 2)

def lambdaAuxiliary (b : ℝ) : ℝ :=
  3 * logBarrier (b ^ 4) - b ^ 3 * logBarrier b - b ^ 2 * logBarrier (b ^ 2)

def lambdaAuxiliaryDerivative (b : ℝ) : ℝ :=
  12 * b ^ 3 / (1 - b ^ 4) - 3 * b ^ 2 * logBarrier b - b ^ 3 / (1 - b) -
    2 * b * logBarrier (b ^ 2) - 2 * b ^ 3 / (1 - b ^ 2)

@[simp] theorem lambdaAuxiliary_zero : lambdaAuxiliary 0 = 0 := by
  simp [lambdaAuxiliary]

end LeanBlast.CourtadeKumar

end

end OAI


