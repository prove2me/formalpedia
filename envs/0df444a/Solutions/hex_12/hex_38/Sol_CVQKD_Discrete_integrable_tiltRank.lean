-- Prove2me | solution 1 for CVQKD.Discrete.integrable_tiltRank
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:27.030697+00:00
-- url     : https://prove2.me/submissions/bb089501-13dd-4c48-9a7b-946b9033b504

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} (hd : 1 < d) (w : ℂ) (g : ℝ) :
    Integrable (fun x => rankOne ℂ (tiltKet d w g x) (tiltKet d w g x)) := by
  have hi : Integrable (tiltDensity d w g) := by
    unfold tiltDensity logTilt
    simpa only [Real.exp_sub] using
      ((integrable_realGaussian (sub_pos.mpr hd) w).div_const (Real.exp g)).div_const Real.pi
  apply hi.mono' (Operator.aestronglyMeasurable_rankOne
    (continuous_tiltKet d w g).aestronglyMeasurable)
  filter_upwards with x
  simp only [norm_rankOne, ← sq, norm_tiltKet_sq, le_refl]
