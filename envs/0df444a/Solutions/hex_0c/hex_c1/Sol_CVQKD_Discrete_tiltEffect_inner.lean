-- Prove2me | solution 1 for CVQKD.Discrete.tiltEffect_inner
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:05.329229+00:00
-- url     : https://prove2.me/submissions/b9a4c90a-4723-4f5c-8473-81a2d13b6fdd

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_12.hex_38.Thm_CVQKD_Discrete_integrable_tiltRank

noncomputable section

section
/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

private theorem weak_resolution (u v : Mode) :
    inner ℂ u v = (Real.pi : ℂ)⁻¹ * ∫ x : ℂ,
      inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  have he := integral_opticalAmplitude_inner u v
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Fintype.card_fin, pow_one, Complex.real_smul, Complex.ofReal_inv] at he
  rw [← he, ← oneCopyAliceCoordinates_measurePreserving.integral_comp
    oneCopyAliceCoordinates.measurableEmbedding (fun x => inner ℂ u (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) v)]
  simp only [oneCopyAliceCoordinates_apply, oneModeCoherent, oneModeAmplitude_eq,
    opticalAmplitude, inner_conj_symm]
end CVQKD.Discrete
end

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (u v : Mode) :
    inner ℂ u (tiltEffect d w g v) = ∫ x : ℂ, (tiltDensity d w g x : ℂ) *
      inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  rcases hd with h | ⟨rfl, rfl⟩
  · rw [tiltEffect, if_neg (fun hw => h.ne' hw.1), Operator.inner_rankOne_integral (integrable_tiltRank h w g)]
    apply integral_congr_ae
    filter_upwards with x
    rw [tiltKet, inner_smul_right, inner_smul_left, Complex.conj_ofReal, mul_mul_mul_comm,
      ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (tiltDensity_pos _ _ _ _).le, mul_assoc]
  · rw [tiltEffect, if_pos ⟨rfl, rfl⟩, _root_.smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, weak_resolution u v]
    have hc (x : ℂ) : tiltDensity 1 0 g x = Real.exp (-g) / Real.pi := by
      simp [tiltDensity, logTilt]
    simp_rw [hc, Complex.ofReal_div, mul_assoc]
    rw [integral_const_mul, div_eq_mul_inv, mul_assoc]
