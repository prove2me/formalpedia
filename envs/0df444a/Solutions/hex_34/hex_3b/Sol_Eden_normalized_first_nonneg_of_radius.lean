-- Prove2me | solution 1 for Eden.normalized_first_nonneg_of_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:11:27.302344+00:00
-- url     : https://prove2.me/submissions/e4ea8764-7534-44ec-bdb7-4f43419d482c

import Definitions.hex_42.hex_5b.Def_Eden_DimensionConvergence
import Definitions.hex_50.hex_28.Def_Eden_EventualDimensionFormulas
import Theorems.hex_98.hex_25.Thm_Eden_normalized_nonneg_of_factor_subset
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_7c.hex_19.Thm_Eden_log_planarAmplitude_nonneg
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_7b.hex_18.Thm_Eden_radialDefect_at_one
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_48.hex_b0.Thm_Eden_singularValueFunction_zero
import Theorems.hex_cd.hex_99.Thm_Eden_spectralProduct_zero
import Theorems.hex_57.hex_a9.Thm_Eden_spectrumInterpolation_zero
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDefect_at_one
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.singularValueFunction_zero
attribute [local simp] Eden.spectralProduct_zero
attribute [local simp] Eden.spectrumInterpolation_zero
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
namespace Eden
theorem _root_.solution (c : ℝ) {t : ℝ} (ht : 0 < t)
    {p : PhaseSpace} (hp : p ∈ attractor)
    (hs : 1 ≤ radiusSq₁ p ∨ 1 ≤ radiusSq₂ p) :
    0 ≤ normalizedLogSingularValues c t p 0 := by
  rcases hs with hs | hs
  · apply normalized_nonneg_of_factor_subset c ht p {1}
    · intro j hj
      have : j = 1 := Finset.mem_singleton.mp hj
      subst j
      exact log_planarAmplitude_nonneg ht.le hs hp.1
    · simp
  · apply normalized_nonneg_of_factor_subset c ht p {3}
    · intro j hj
      have : j = 3 := Finset.mem_singleton.mp hj
      subst j
      exact log_planarAmplitude_nonneg ht.le hs hp.2.1
    · simp
end Eden
