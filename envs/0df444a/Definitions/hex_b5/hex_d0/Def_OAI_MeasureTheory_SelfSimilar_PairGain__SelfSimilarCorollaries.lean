-- Prove2me | Definitions.hex_b5.hex_d0.Def_OAI_MeasureTheory_SelfSimilar_PairGain__SelfSimilarCorollaries
-- name    : OAI_MeasureTheory_SelfSimilar_PairGain__SelfSimilarCorollaries
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T14:24:31.412404+00:00
-- url     : https://prove2.me/theorems/b5d0d668-3c84-41e0-a3e6-0ecacd6b4828
-- title:
--   Shifted laws, windows and finite convolutions
-- statement:
--   These notions belong to a formal proof of the dimension formula for self-similar measures on the line. Let $f_i(x)=r_ix+b_i$ with $0<|r_i|<1$ and weights $w_i>0$ summing to $1$, and let $\mu=\sum_iw_i\,(f_i)_*\mu$ be the self-similar probability measure. The formula states $\underline{\dim}_H\mu=\min(1,h/\chi)$. Here $h$ is the entropy rate of the random walk on composed affine maps, with exact overlaps allowed, $\chi=-\sum_iw_i\log_2|r_i|$ is the Lyapunov exponent, and $\underline{\dim}_H\mu$ is the infimum of $\dim_HE$ over sets of positive measure. The proof identifies the dimension with an exponent of the symbolic coding, compares entropies of $\mu$ on dyadic grids, and rules out a strict gap by an entropy-increase argument for convolutions.
--
--   1. **Shifts and windows.** The translate $\mu(\cdot-b)$, and the window $\bar H_s(\mu)-\bar H_t(\mu)$ of averaged grid entropies between scales $s$ and $t$.
--   2. **Pair law.** $\frac12\bigl(\mu(\cdot-x)+\mu(\cdot-y)\bigr)$.
--   3. **Finite convolution.** For a finite law $\nu$ and scale $a$,
--   $$
--   \nu_a*\mu=\sum_x\nu(x)\,\mu(\cdot-ax).
--   $$
--   4. **Decomposition.** For feasible edge weights $w$ in a band, the residual mass $\nu(x)-\mathrm{incident}_w(x)$, and the decomposition of $\nu_a*\mu$ into pair laws on edges and single translates on residuals.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/SelfSimilar/PairGain.lean

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/PairGain.lean by skeleton subtraction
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
import Definitions.hex_71.hex_d6.Def_OAI_MeasureTheory_SelfSimilar_BallLimits__SelfSimilarCorollaries
import Definitions.hex_85.hex_1d.Def_OAI_MeasureTheory_SelfSimilar_RadiusGrowth__SelfSimilarCorollaries
import Definitions.hex_31.hex_f5.Def_OAI_MeasureTheory_SelfSimilar_RadialLimit__SelfSimilarCorollaries
import Definitions.hex_f6.hex_3e.Def_OAI_MeasureTheory_SelfSimilar_ExactDimension__SelfSimilarCorollaries
import Definitions.hex_a2.hex_b3.Def_OAI_MeasureTheory_SelfSimilar_UpperBound__SelfSimilarCorollaries
import Definitions.hex_17.hex_11.Def_OAI_MeasureTheory_SelfSimilar_Conditioning__SelfSimilarCorollaries

namespace OAI

universe uα uβ

namespace EntropyRateDimension.MeasureEntropy
open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def shiftLaw (μ : Measure ℝ) (b : ℝ) : Measure ℝ := μ.map (fun x => x+b)

instance shiftLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    IsProbabilityMeasure (shiftLaw μ b) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.add_const b).aemeasurable).2 inferInstance

noncomputable def window (μ : Measure ℝ) (s t : ℝ) : ℝ := averaged μ s-averaged μ t

noncomputable def pairLaw (μ : Measure ℝ) (x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2 : ℝ) • shiftLaw μ x+ENNReal.ofReal (1/2 : ℝ) • shiftLaw μ y

instance pairLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (x y : ℝ) :
    IsProbabilityMeasure (pairLaw μ x y) := by
  constructor
  simpa [pairLaw,Measure.add_apply,Measure.smul_apply,measure_univ] using ENNReal.inv_two_add_inv_two

noncomputable def finiteConv (ν : FairPairs.Law) (a : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ∑ x : ν.support, ENNReal.ofReal (ν.prob x) • shiftLaw μ (a*x)

instance finiteConv_probability (ν : FairPairs.Law) (a : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (finiteConv ν a μ) :=
  mixture_probability _ _ (fun x => (ν.prob_pos x x.property).le) ν.subtype_sum

end EntropyRateDimension.MeasureEntropy

namespace EntropyRateDimension.FairPairs
open MeasureTheory MeasureEntropy
open scoped BigOperators ENNReal

noncomputable def residual {ν : Law} {ℓ : ℤ} (w : ν.edges ℓ → ℝ) (x : ν.support) : ℝ :=
  ν.prob x-incident w x

noncomputable def decompositionWeight {ν : Law} {ℓ : ℤ} (w : ν.edges ℓ → ℝ) :
    ν.edges ℓ ⊕ ν.support → ℝ := Sum.elim w (residual w)

noncomputable def decompositionLaw {ν : Law} {ℓ : ℤ} (μ : Measure ℝ) (a : ℝ) :
    ν.edges ℓ ⊕ ν.support → Measure ℝ := Sum.elim
      (fun e => pairLaw μ (a*e.val.1) (a*e.val.2))
      (fun x => shiftLaw μ (a*x))

instance decompositionLaw_probability {ν : Law} {ℓ : ℤ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (z : ν.edges ℓ ⊕ ν.support) : IsProbabilityMeasure (decompositionLaw μ a z) := by
  cases z <;> dsimp [decompositionLaw] <;> infer_instance

end EntropyRateDimension.FairPairs

namespace EntropyRateDimension.MeasureEntropy
open MeasureTheory FairPairs
open scoped BigOperators ENNReal

end EntropyRateDimension.MeasureEntropy

end OAI


