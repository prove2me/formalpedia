-- Prove2me | Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
-- name    : OAI_Analysis_Cotype_Damping
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T17:55:00.276985+00:00
-- url     : https://prove2.me/theorems/5389ff4d-6753-4adc-9684-6f43b13170da
-- title:
--   Damped samples of matrix cubes
-- statement:
--   These notions belong to a proof that a real Banach space $X$ with the approximation property is K-convex (the Rademacher projection is bounded on $L_2(\{\pm1\}^n;X)$ uniformly in $n$) if and only if $X$ and its dual $X^*$ both have finite cotype. The converse direction shows that such $X$ has nontrivial type, i.e. does not contain $\ell_1^n$ uniformly, and then derives K-convexity from a power-gap estimate for commuting coordinate projections. Consider Boolean matrices indexed by $\iota\times\kappa$.
--
--   1. **Operations.** Bitwise xor of cubes, the indicator vector of a set, and the row-constant and column-constant matrices built from $\sigma\in\{0,1\}^\iota$ and $\tau\in\{0,1\}^\kappa$.
--   2. **Damped sample.** $(\sigma,\tau,R)\mapsto\mathrm{row}(\sigma)\oplus\mathrm{col}(\tau)\oplus R$.
--   3. **Damped expectation.** For biases $a,b,c$, the iterated biased expectation
--   $$
--   \mathbb E_{\sigma\sim a}\,\mathbb E_{\tau\sim b}\,\mathbb E_{R\sim c}\,f(\mathrm{row}(\sigma)\oplus\mathrm{col}(\tau)\oplus R),
--   $$
--   which damps each Fourier coefficient according to its row and column structure.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Cotype/Damping.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Cotype/Damping.lean by skeleton subtraction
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
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier

namespace OAI

noncomputable section
open scoped BigOperators
namespace Cotype
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def xorCube (ε η : ι → Bool) : ι → Bool := fun i => Bool.xor (ε i) (η i)

@[simp] theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [Bool.xor]

def setIndex (s : Finset ι) : ι → Bool := fun i => decide (i ∈ s)

def rowCube (σ : ι → Bool) : (ι × κ) → Bool := fun ij => σ ij.1

def columnCube (τ : κ → Bool) : (ι × κ) → Bool := fun ij => τ ij.2

def dampedSample (σ : ι → Bool) (τ : κ → Bool) (R : (ι × κ) → Bool) :
    (ι × κ) → Bool := xorCube (rowCube σ) (xorCube (columnCube τ) R)

def dampedExpectation (f : ((ι × κ) → Bool) → ℝ) (a b c : ℝ) : ℝ :=
  biasedExpectation (fun σ => biasedExpectation (fun τ => biasedExpectation
    (fun R => f (dampedSample σ τ R)) (fun _ => c)) (fun _ => b)) (fun _ => a)

end Cotype

end

end OAI


