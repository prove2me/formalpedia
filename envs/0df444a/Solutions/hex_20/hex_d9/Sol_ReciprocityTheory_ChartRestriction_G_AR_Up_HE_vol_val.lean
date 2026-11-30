-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.vol_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:16.351156+00:00
-- url     : https://prove2.me/submissions/821c0df4-eb9a-4a2f-ad54-04e4646b42db

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
private theorem volFun_val_eq_volume_image (hU : IsOpen U) (A : Set U) (hA : MeasurableSet A) :
    volFun n (Subtype.val : U → V n) A = volume (Subtype.val '' A) := by
  have key : ∀ y : V n, ((A ∩ Subtype.val ⁻¹' {y}).encard : ℝ≥0∞) =
      (Subtype.val '' A).indicator 1 y := by
    intro y
    by_cases hy : y ∈ Subtype.val '' A
    · obtain ⟨x, hxA, rfl⟩ := hy
      have hs : A ∩ Subtype.val ⁻¹' {x.1} = {x} := by
        ext z
        constructor
        · rintro ⟨-, hz⟩
          exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hz))
        · intro hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨hxA, rfl⟩
      rw [hs, Set.encard_singleton, Set.indicator_of_mem (Set.mem_image_of_mem _ hxA)]
      simp
    · have hs : A ∩ Subtype.val ⁻¹' {y} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hz hzy
        exact hy ⟨z, hz, hzy⟩
      rw [hs, Set.encard_empty]
      simp [Set.indicator, hy]
  rw [volFun, lintegral_congr key, lintegral_indicator_one (hU.measurableSet.subtype_image hA)]
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) :
    vol n (Subtype.val : U → V n) = Measure.comap Subtype.val volume := by
  have hadd : VolAdditive n (Subtype.val : U → V n) := by
    intro f hf hd
    rw [volFun_val_eq_volume_image hU _ (MeasurableSet.iUnion hf), Set.image_iUnion]
    rw [measure_iUnion (fun i j hij => (hd hij).image Subtype.val_injective.injOn
      (Set.subset_univ _) (Set.subset_univ _)) (fun i => hU.measurableSet.subtype_image (hf i))]
    exact tsum_congr fun i => (volFun_val_eq_volume_image hU _ (hf i)).symm
  ext A hA
  rw [vol, dif_pos hadd, Measure.ofMeasurable_apply _ hA,
    Measure.comap_apply _ Subtype.val_injective (fun s hs => hU.measurableSet.subtype_image hs) _ hA]
  exact volFun_val_eq_volume_image hU A hA
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
