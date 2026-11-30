-- Prove2me | Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
-- name    : OAI_Analysis_Cotype_FiniteSupDual
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T17:31:31.357964+00:00
-- url     : https://prove2.me/theorems/9679c717-7244-4c32-836f-629525eca109
-- title:
--   Dual functionals on finite sup-sums
-- statement:
--   These notions belong to a proof that a real Banach space $X$ with the approximation property is K-convex (the Rademacher projection is bounded on $L_2(\{\pm1\}^n;X)$ uniformly in $n$) if and only if $X$ and its dual $X^*$ both have finite cotype. The converse direction shows that such $X$ has nontrivial type, i.e. does not contain $\ell_1^n$ uniformly, and then derives K-convexity from a power-gap estimate for commuting coordinate projections. Let $\Omega$ be finite.
--
--   1. **Finite sup dual.** A tuple $g_a\in X^*$ defines the functional
--   $$
--   f\mapsto\sum_ag_a(f(a))
--   $$
--   on $\ell_\infty(\Omega;X)$, with norm at most $\sum_a\|g_a\|$ (in fact equal). This identifies the dual of the sup-sum with the $\ell_1$-sum of duals.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Cotype/FiniteSupDual.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Cotype/FiniteSupDual.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the Cotype mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts

namespace OAI

noncomputable section
open scoped BigOperators
namespace Cotype
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Ω : Type*} [Fintype Ω]

def finiteSupDualLinear (g : Ω → (X →L[ℝ] ℝ)) : (Ω → X) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, g a (f a)
  map_add' f h := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

theorem finiteSupDualLinear_bound (g : Ω → (X →L[ℝ] ℝ)) (f : Ω → X) :
    ‖finiteSupDualLinear g f‖ ≤ (∑ a, ‖g a‖) * ‖f‖ := by
  calc
    _ ≤ ∑ a, ‖g a (f a)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖g a‖ * ‖f‖ := Finset.sum_le_sum (fun a _ =>
      ((g a).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f a) (norm_nonneg _)))
    _ = _ := (Finset.sum_mul _ _ _).symm

def finiteSupDual (g : Ω → (X →L[ℝ] ℝ)) : (Ω → X) →L[ℝ] ℝ :=
  (finiteSupDualLinear g).mkContinuous (∑ a, ‖g a‖) (finiteSupDualLinear_bound g)

@[simp] theorem finiteSupDual_apply (g : Ω → (X →L[ℝ] ℝ)) (f : Ω → X) :
    finiteSupDual g f = ∑ a, g a (f a) := rfl

end Cotype

end

end OAI


