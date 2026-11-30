-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_MassBound_proof_bb9f088357c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:30.217338+00:00
-- url     : https://prove2.me/submissions/6c37c27c-3487-4da7-9e88-16863521d4b0

import Mathlib
import Definitions.hex_34.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalGraphMass
import Definitions.hex_e2.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFramePlaneGraph
import Definitions.hex_1f.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMassBound
import Theorems.hex_d1.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_frameFibreCount_mono_1f4eb25a7886

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace MassBound
theorem _root_.solution (hG : FramePlaneGraph.Statement) (hL : LocalGraphMass.Statement)
    (hN : NullSmaller.Statement) : MassBound.Statement := by
  intro n d J hJ hd b R
  obtain ⟨I₀, J', hcard, hJ', hloc⟩ := hG n d J hJ hd b
  have h0 : μH[((2 * d : ℕ) : ℝ)] (zeroSetEuc J') = 0 := hN n d J' hJ'
  have h1 := hL n d b I₀ (zeroSetEuc J \ zeroSetEuc J') hcard hloc R
  calc μH[((2 * d : ℕ) : ℝ)] (zeroSetEuc J ∩ Metric.ball 0 R)
      ≤ μH[((2 * d : ℕ) : ℝ)] ((zeroSetEuc J \ zeroSetEuc J') ∩ Metric.ball 0 R ∪ zeroSetEuc J') := by
        refine measure_mono fun z hz => ?_
        by_cases h : z ∈ zeroSetEuc J'
        · exact Or.inr h
        · exact Or.inl ⟨⟨hz.1, h⟩, hz.2⟩
    _ ≤ μH[((2 * d : ℕ) : ℝ)] ((zeroSetEuc J \ zeroSetEuc J') ∩ Metric.ball 0 R) +
          μH[((2 * d : ℕ) : ℝ)] (zeroSetEuc J') := measure_union_le _ _
    _ = μH[((2 * d : ℕ) : ℝ)] ((zeroSetEuc J \ zeroSetEuc J') ∩ Metric.ball 0 R) := by
        rw [h0, add_zero]
    _ ≤ ∑ I ∈ Finset.univ.powersetCard d,
          (⨆ x : I → ℂ, frameFibreCount b I (zeroSetEuc J \ zeroSetEuc J') x) *
            μH[((2 * d : ℕ) : ℝ)] (Metric.ball (0 : EuclideanSpace ℂ I) R) := h1
    _ ≤ ∑ I ∈ Finset.univ.powersetCard d,
          (⨆ x : I → ℂ, frameFibreCount b I (zeroSetEuc J) x) *
            μH[((2 * d : ℕ) : ℝ)] (Metric.ball (0 : EuclideanSpace ℂ I) R) :=
        Finset.sum_le_sum fun I _ => mul_le_mul'
          (iSup_mono fun x => frameFibreCount_mono b I Set.sdiff_subset x) le_rfl
end MassBound
end GroundTheory.Heights₂.Heights
