-- Prove2me | solution 1 for Eden.kaplanYorkeDimension_radiusPair_bound_and_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:07:14.900124+00:00
-- url     : https://prove2.me/submissions/92b7ce0a-6e13-44e4-9d07-a8a1ffdce011

import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Theorems.hex_0e.hex_c0.Thm_Eden_kaplanYorkeDimension_zero_zero
import Theorems.hex_f6.hex_59.Thm_Eden_kaplanYorkeDimension_zero_one
import Theorems.hex_85.hex_f4.Thm_Eden_kaplanYorkeDimension_zero_two
import Theorems.hex_bb.hex_6b.Thm_Eden_kaplanYorkeDimension_one_one
import Theorems.hex_7c.hex_b1.Thm_Eden_kaplanYorkeDimension_one_two
import Theorems.hex_3f.hex_a4.Thm_Eden_kaplanYorkeDimension_two_two
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_d4.hex_32.Thm_Eden_descending_radiusPairSpectrum_one_one
import Theorems.hex_f7.hex_75.Thm_Eden_descending_radiusPairSpectrum_one_two
import Theorems.hex_f3.hex_ac.Thm_Eden_descending_radiusPairSpectrum_swap
import Theorems.hex_df.hex_8c.Thm_Eden_descending_radiusPairSpectrum_two_two
import Theorems.hex_58.hex_85.Thm_Eden_descending_radiusPairSpectrum_zero_one
import Theorems.hex_89.hex_94.Thm_Eden_descending_radiusPairSpectrum_zero_two
import Theorems.hex_5a.hex_5a.Thm_Eden_descending_radiusPairSpectrum_zero_zero
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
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
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
import Theorems.hex_64.hex_b7.Thm_Eden_targetDimension_bounds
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
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {c s₁ s₂ : ℝ} (hc : 4 < c)
    (hs₁ : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2) (hs₂ : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2) :
    kaplanYorkeDimension (descending (radiusPairSpectrum c s₁ s₂)) ≤ targetDimension c ∧
      (kaplanYorkeDimension (descending (radiusPairSpectrum c s₁ s₂)) = targetDimension c ↔
        s₁ = 1 ∧ s₂ = 1) := by
  rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl
  all_goals try rw [descending_radiusPairSpectrum_swap c 1 0]
  all_goals try rw [descending_radiusPairSpectrum_swap c 2 0]
  all_goals try rw [descending_radiusPairSpectrum_swap c 2 1]
  all_goals simp only [descending_radiusPairSpectrum_zero_zero hc,
    descending_radiusPairSpectrum_zero_one hc, descending_radiusPairSpectrum_zero_two hc,
    descending_radiusPairSpectrum_one_one hc, descending_radiusPairSpectrum_one_two hc,
    descending_radiusPairSpectrum_two_two hc, kaplanYorkeDimension_zero_zero hc,
    kaplanYorkeDimension_zero_one hc, kaplanYorkeDimension_zero_two hc,
    kaplanYorkeDimension_one_one hc, kaplanYorkeDimension_one_two hc,
    kaplanYorkeDimension_two_two hc]
  all_goals norm_num
  all_goals constructor <;> linarith [(targetDimension_bounds hc).1]
end Eden
