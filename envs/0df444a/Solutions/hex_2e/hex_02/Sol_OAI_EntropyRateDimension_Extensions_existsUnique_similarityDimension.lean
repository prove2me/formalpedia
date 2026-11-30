-- Prove2me | solution 1 for OAI.EntropyRateDimension.Extensions.existsUnique_similarityDimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T16:01:36.656372+00:00
-- url     : https://prove2.me/submissions/b439e31b-54f5-4cef-a14d-54f140a7a5df

-- Generated from openai/math@1581d4c lean/OAI/MeasureTheory/SelfSimilar/AttractorDimension.lean:L22-L46
-- (upload_full_project.md Phase 4): solution for node OAI.EntropyRateDimension.Extensions.existsUnique_similarityDimension. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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
import Definitions.hex_b5.hex_d0.Def_OAI_MeasureTheory_SelfSimilar_PairGain__SelfSimilarCorollaries
import Definitions.hex_23.hex_a5.Def_OAI_MeasureTheory_SelfSimilar_TypedLaw__SelfSimilarCorollaries
import Definitions.hex_8f.hex_eb.Def_OAI_MeasureTheory_SelfSimilar_TailConvolution__SelfSimilarCorollaries
import Definitions.hex_cd.hex_f3.Def_OAI_MeasureTheory_SelfSimilar_FiniteVariance__SelfSimilarCorollaries
import Definitions.hex_b2.hex_6a.Def_OAI_MeasureTheory_SelfSimilar_SuffixLaw__SelfSimilarCorollaries
import Definitions.hex_42.hex_07.Def_OAI_MeasureTheory_SelfSimilar_WordAverage__SelfSimilarCorollaries
import Definitions.hex_65.hex_4e.Def_OAI_MeasureTheory_SelfSimilar_BlockWords__SelfSimilarCorollaries
import Definitions.hex_38.hex_f2.Def_OAI_MeasureTheory_SelfSimilar_EntropyBudget__SelfSimilarCorollaries
import Definitions.hex_42.hex_b7.Def_OAI_MeasureTheory_SelfSimilar_RetainedLoss__SelfSimilarCorollaries
import Definitions.hex_f8.hex_ba.Def_OAI_MeasureTheory_SelfSimilar_PairBands__SelfSimilarCorollaries
import Definitions.hex_5c.hex_6e.Def_OAI_MeasureTheory_SelfSimilar_WindowCount__SelfSimilarCorollaries
import Definitions.hex_12.hex_47.Def_OAI_MeasureTheory_SelfSimilar_WindowGain__SelfSimilarCorollaries
import Definitions.hex_2d.hex_16.Def_OAI_MeasureTheory_SelfSimilar_Main__SelfSimilarCorollaries
import Definitions.hex_4d.hex_32.Def_OAI_MeasureTheory_SelfSimilar_NoOverlaps
import Definitions.hex_66.hex_1c.Def_OAI_MeasureTheory_SelfSimilar_Attractor
import Definitions.hex_30.hex_29.Def_OAI_MeasureTheory_SelfSimilar_AttractorDimension

-- ---- from OAI.MeasureTheory.SelfSimilar.AttractorDimension ----
namespace OAI

universe uι

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace EntropyRateDimension.Extensions

variable {ι : Type uι} [Fintype ι] [Nonempty ι]

theorem similaritySum_strictAnti (S : System ι) : StrictAnti (similaritySum S) := by
  intro a b hab
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => Real.rpow_lt_rpow_of_exponent_gt (S.ratio_pos i) (S.ratio_lt_one i) hab)

/-- Includes the one-symbol boundary: no assumption of at least two symbols. -/
theorem existsUnique_similarityDimension (S : System ι) :
    ∃! s : ℝ, 0 ≤ s ∧ similaritySum S s = 1 := by
  have hcont : Continuous (similaritySum S) :=
    continuous_finsetSum _ (fun i _ => Real.continuous_const_rpow (S.ratio_pos i).ne')
  have hlim : Tendsto (similaritySum S) atTop (𝓝 0) := by
    change Tendsto (fun s : ℝ => ∑ i, |S.ratio i| ^ s) atTop (𝓝 0)
    have hh : Tendsto (fun s : ℝ => ∑ i, |S.ratio i| ^ s) atTop
        (𝓝 (∑ _i : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_rpow_atTop_of_base_lt_one |S.ratio i|
          (lt_trans (by norm_num : (-1 : ℝ) < 0) (S.ratio_pos i))
          (S.ratio_lt_one i))
    simpa only [Finset.sum_const_zero] using hh
  obtain ⟨b, hb, hb0⟩ :=
    ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hzero : 1 ≤ similaritySum S 0 := by
    simpa [similaritySum] using (show (1 : ℝ) ≤ Fintype.card ι by
      exact_mod_cast Fintype.card_pos (α := ι))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hb0 hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (similaritySum S b) (similaritySum S 0) from ⟨hb.le, hzero⟩)
  refine ⟨s, ⟨hs.1, he⟩, ?_⟩
  intro t ht
  exact (similaritySum_strictAnti S).injective (ht.2.trans he.symm)

end EntropyRateDimension.Extensions

end OAI

-- ---- platform node ----
open OAI OAI.EntropyRateDimension OAI.EntropyRateDimension.Extensions
open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter


theorem solution.{uι} : type_of% @_root_.OAI.EntropyRateDimension.Extensions.existsUnique_similarityDimension.{uι} := @_root_.OAI.EntropyRateDimension.Extensions.existsUnique_similarityDimension.{uι}
