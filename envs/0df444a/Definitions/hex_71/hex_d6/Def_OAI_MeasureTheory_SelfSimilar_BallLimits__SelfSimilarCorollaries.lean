-- Prove2me | Definitions.hex_71.hex_d6.Def_OAI_MeasureTheory_SelfSimilar_BallLimits__SelfSimilarCorollaries
-- name    : OAI_MeasureTheory_SelfSimilar_BallLimits__SelfSimilarCorollaries
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T14:07:45.263268+00:00
-- url     : https://prove2.me/theorems/71d67331-0597-439e-ae5b-248b5d2cd887
-- title:
--   Clipped ball ratios and the information rate
-- statement:
--   These notions belong to a formal proof of the dimension formula for self-similar measures on the line. Let $f_i(x)=r_ix+b_i$ with $0<|r_i|<1$ and weights $w_i>0$ summing to $1$, and let $\mu=\sum_iw_i\,(f_i)_*\mu$ be the self-similar probability measure. The formula states $\underline{\dim}_H\mu=\min(1,h/\chi)$. Here $h$ is the entropy rate of the random walk on composed affine maps, with exact overlaps allowed, $\chi=-\sum_iw_i\log_2|r_i|$ is the Lyapunov exponent, and $\underline{\dim}_H\mu$ is the infimum of $\dim_HE$ over sets of positive measure. The proof identifies the dimension with an exponent of the symbolic coding, compares entropies of $\mu$ on dyadic grids, and rules out a strict gap by an entropy-increase argument for convolutions.
--
--   Along a coding sequence $\omega$:
--
--   1. **Clipped corrections.** The ball-ratio correction at depth $n$ and its limit, each truncated to $[0,\mathrm{envelope}]$.
--   2. **Weight and contraction observables.** $-\log w_{\omega_0}$ and $-\log|r_{\omega_0}|$.
--   3. **Prefix information.** The information $-\log\mu(B(\pi(\omega),|\mathrm{slope}_n(\omega)|))$ of the ball at the coding point with radius the contraction after $n$ steps.
--   4. **Information rate.** With the Bernoulli address measure,
--   $$
--   \mathrm{IR}=\int-\log w_{\omega_0}\,d\omega-\int\mathrm{clippedLimit}(\omega)\,d\omega .
--   $$
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/BallLimits.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/BallLimits.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SelfSimilarCorollaries mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_f7.hex_79.Def_SelfSimilarCorollaries
import Definitions.hex_81.hex_15.Def_OAI_MeasureTheory_SelfSimilar_Model
import Definitions.hex_35.hex_31.Def_OAI_MeasureTheory_SelfSimilar_Basic__SelfSimilarCorollaries
import Definitions.hex_d1.hex_1e.Def_OAI_MeasureTheory_SelfSimilar_FiniteEntropy__SelfSimilarCorollaries
import Definitions.hex_c6.hex_9e.Def_OAI_MeasureTheory_SelfSimilar_FiniteDistribution__SelfSimilarCorollaries
import Definitions.hex_c5.hex_69.Def_OAI_MeasureTheory_SelfSimilar_MeasureEntropy__SelfSimilarCorollaries
import Definitions.hex_6e.hex_7b.Def_OAI_MeasureTheory_SelfSimilar_RandomGrid__SelfSimilarCorollaries
import Definitions.hex_35.hex_fc.Def_OAI_MeasureTheory_SelfSimilar_Boundary__SelfSimilarCorollaries
import Definitions.hex_b6.hex_14.Def_OAI_MeasureTheory_SelfSimilar_TranslationGain__SelfSimilarCorollaries
import Definitions.hex_5e.hex_87.Def_OAI_MeasureTheory_SelfSimilar_FairPairs__SelfSimilarCorollaries
import Definitions.hex_c0.hex_f7.Def_OAI_MeasureTheory_SelfSimilar_ProductLaw__SelfSimilarCorollaries
import Definitions.hex_98.hex_4a.Def_OAI_MeasureTheory_SelfSimilar_GridCoupling__SelfSimilarCorollaries
import Definitions.hex_41.hex_5b.Def_OAI_MeasureTheory_SelfSimilar_FiniteRefinement__SelfSimilarCorollaries
import Definitions.hex_45.hex_82.Def_OAI_MeasureTheory_SelfSimilar_SumsetBound__SelfSimilarCorollaries
import Definitions.hex_e0.hex_8b.Def_OAI_MeasureTheory_SelfSimilar_WordTypes__SelfSimilarCorollaries
import Definitions.hex_0b.hex_f3.Def_OAI_MeasureTheory_SelfSimilar_DigitSumset__SelfSimilarCorollaries
import Definitions.hex_37.hex_a2.Def_OAI_MeasureTheory_SelfSimilar_Bernoulli__SelfSimilarCorollaries
import Definitions.hex_1a.hex_2f.Def_OAI_MeasureTheory_SelfSimilar_Coding__SelfSimilarCorollaries
import Definitions.hex_ba.hex_4c.Def_OAI_MeasureTheory_SelfSimilar_InvariantLaw__SelfSimilarCorollaries
import Definitions.hex_b1.hex_63.Def_OAI_MeasureTheory_SelfSimilar_BallRatios__SelfSimilarCorollaries
import Definitions.hex_df.hex_ed.Def_OAI_MeasureTheory_SelfSimilar_BallIntegrability__SelfSimilarCorollaries
import Definitions.hex_89.hex_8a.Def_OAI_MeasureTheory_SelfSimilar_CodingIntegrals__SelfSimilarCorollaries
import Definitions.hex_34.hex_34.Def_OAI_MeasureTheory_SelfSimilar_ErgodicAverages__SelfSimilarCorollaries
import Definitions.hex_5b.hex_25.Def_OAI_MeasureTheory_SelfSimilar_TriangularAverages__SelfSimilarCorollaries

namespace OAI

universe uι

section
open scoped BigOperators ENNReal
open MeasureTheory
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace EntropyRateDimension.Coding
open MeasureTheory Metric Set Filter
open EntropyRateDimension.Bernoulli EntropyRateDimension.ErgodicAux
open scoped Topology BigOperators
variable {ι : Type uι} [Fintype ι] [Nonempty ι]
local instance instMeasurableSpace_oAI_1 : MeasurableSpace ι := ⊤
local instance instMeasurableSingletonClass_oAI_1 : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩

noncomputable def clippedCorr (S : System ι) (n : ℕ) (ω : ℕ → ι) : ℝ :=
  max 0 (min (envelope S ω) (corr S n ω))
noncomputable def clippedLimit (S : System ι) (ω : ℕ → ι) : ℝ :=
  max 0 (min (envelope S ω) (corrLimit S ω))

noncomputable def weightObs (S : System ι) (ω : ℕ → ι) : ℝ := -Real.log (S.weight (ω 0))
noncomputable def contractionObs (S : System ι) (ω : ℕ → ι) : ℝ := -Real.log |S.ratio (ω 0)|

noncomputable def prefixInfo (S : System ι) (n : ℕ) (ω : ℕ → ι) : ℝ :=
  BallRatios.information (law S) (point S ω) |slope S ω n|

noncomputable def infoRate (S : System ι) : ℝ :=
  (∫ ω, weightObs S ω ∂addressMeasure S) - (∫ ω, clippedLimit S ω ∂addressMeasure S)

end EntropyRateDimension.Coding

end

end OAI


