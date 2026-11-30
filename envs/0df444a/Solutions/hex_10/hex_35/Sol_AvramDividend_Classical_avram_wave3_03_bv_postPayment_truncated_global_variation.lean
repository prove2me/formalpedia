-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave3_03_bv_postPayment_truncated_global_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T20:41:46.062984+00:00
-- url     : https://prove2.me/submissions/cc628b87-bfb9-41cd-9f3d-8866d8d56d4c

import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_73.hex_ed.Thm_AvramDividend_Classical_avram_wave3_03_bv_postPayment_reserve_boundedVariationOn_compact

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

/-- The genuine post-payment surplus clipped at a deterministic horizon
    is globally bounded-variation, retaining every strict-right dividend atom. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      BoundedVariationOn
        (fun t : ℝ≥0 => x + X.X (min t T) ω - rightLimit D (min t T) ω)
        Set.univ := by
  filter_upwards [
    avram_wave3_03_bv_postPayment_reserve_boundedVariationOn_compact X hX hBV x D hD
  ] with ω hω
  intro T
  have hmono : MonotoneOn (fun t : ℝ≥0 => min t T) Set.univ := by
    intro s hs t ht hst
    exact min_le_min hst le_rfl
  have hmap : MapsTo (fun t : ℝ≥0 => min t T) Set.univ (Icc (0 : ℝ≥0) T) := by
    intro t ht
    exact ⟨zero_le, min_le_right t T⟩
  have hbound :
      eVariationOn (fun t : ℝ≥0 => x + X.X (min t T) ω - rightLimit D (min t T) ω)
          Set.univ ≤
        eVariationOn (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω)
          (Icc 0 T) := by
    simpa only [Function.comp_def] using
      (eVariationOn.comp_le_of_monotoneOn
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω)
        (fun t : ℝ≥0 => min t T) hmono hmap)
  change eVariationOn
    (fun t : ℝ≥0 => x + X.X (min t T) ω - rightLimit D (min t T) ω)
    Set.univ ≠ ⊤
  exact ne_top_of_le_ne_top (hω T) hbound
