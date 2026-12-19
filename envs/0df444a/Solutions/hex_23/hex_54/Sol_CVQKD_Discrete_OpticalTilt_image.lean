-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.image
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:17.274599+00:00
-- url     : https://prove2.me/submissions/d4e0e329-4d23-4170-ad17-3a3f1752cfb2

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_c0.hex_45.Thm_CVQKD_Discrete_shifted_in_ball

noncomputable section

/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable (T : OpticalTilt)
open CVQKD.Discrete.OpticalTilt

theorem solution : MapsTo T.F matrixBall matrixBall := by
  intro X hx
  have ha : ‖(T.a : ℂ)‖^2 ≤ T.h := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact T.hh
  have hi := shifted_in_ball ha T.hs T.hp T.hq X hx
  rw [Complex.conj_ofReal] at hi
  exact hi
