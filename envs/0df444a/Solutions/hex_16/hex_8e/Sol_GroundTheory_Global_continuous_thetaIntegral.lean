-- Prove2me | solution 1 for GroundTheory.Global.continuous_thetaIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:28.200688+00:00
-- url     : https://prove2.me/submissions/bc14b898-d12d-4d74-b7d3-071c00704b5e

import Mathlib
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Theorems.hex_ba.hex_24.Thm_GroundTheory_Global_continuous_adelicTheta
import Theorems.hex_4d.hex_5f.Thm_GroundTheory_Global_continuous_thetaIntegrand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) (χ : HeckeCharacter K) : Continuous (thetaIntegral w F χ) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  obtain ⟨N, hN, ht₀N⟩ := exists_compact_mem_nhds t₀
  have hC : IsCompact ((fun p : {r : ℝ // 0 < r} × normOneSubgroup K ↦
      moduleSection w p.1 * (p.2 : IdeleGroup K)) '' (N ×ˢ closure (normOneFundamentalDomain K))) :=
    (hN.prod (isCompact_closure_normOneFundamentalDomain K)).image
      (((continuous_moduleSection w).comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (continuous_adelicTheta hF).continuousOn
  have hfin : IsFiniteMeasure ((normOneMeasure K).restrict (normOneFundamentalDomain K)) :=
    isFiniteMeasure_restrict.2 (normOneMeasure_normOneFundamentalDomain_lt_top K).ne
  show ContinuousAt (fun t ↦ ∫ u, thetaIntegrand w F χ t u
    ∂((normOneMeasure K).restrict (normOneFundamentalDomain K))) t₀
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · exact Eventually.of_forall fun t ↦ (continuous_thetaIntegrand w hF χ t).aestronglyMeasurable
  · filter_upwards [ht₀N] with t ht
    filter_upwards [ae_restrict_mem (measurableSet_normOneFundamentalDomain K)] with u hu
    rw [thetaIntegrand, norm_mul, Circle.norm_coe, mul_one]
    exact hM _ ⟨(t, u), ⟨ht, subset_closure hu⟩, rfl⟩
  · refine Eventually.of_forall fun u ↦ Continuous.continuousAt ?_
    exact ((continuous_adelicTheta hF).comp ((continuous_moduleSection w).mul continuous_const)).mul
      continuous_const
end GroundTheory.Global
