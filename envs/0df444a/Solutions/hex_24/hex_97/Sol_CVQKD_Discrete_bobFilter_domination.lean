-- Prove2me | solution 1 for CVQKD.Discrete.bobFilter_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:49.479224+00:00
-- url     : https://prove2.me/submissions/c29cb3c4-de47-4150-9f71-4d21a573b267

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_af.hex_52.Thm_CVQKD_Discrete_joint_domination

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
variable (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hn hΛ hR

theorem solution (y : Outcome n) :
    (bobFilter hn hΛ hR y) ∘L adjoint (bobFilter hn hΛ hR y) ≤
      (R/4) • operator (eveMarginal n Λ) := by
  have hd := joint_domination (scaled_marginal_positive hΛ hn hR) (bobAmplitude n Λ y)
  rw [smul_smul,show (1/4:ℝ)*R = R/4 by ring] at hd
  exact hd
