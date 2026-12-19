-- Prove2me | solution 1 for CVQKD.Operator.normalizingMass_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:53.930229+00:00
-- url     : https://prove2.me/submissions/aad122e0-1aa0-4656-a3d7-f5233a502cb3

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Mathlib.Data.Finsupp.Encodable

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    0 < normalizingMass n η := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have h2 : 0 < (n : ℝ) - 2 := by linarith
  have h3 : 0 < (n : ℝ) - 3 := by linarith
  have hη : 0 < 1 - η := sub_pos.mpr hη1
  unfold normalizingMass Gaussian.aN
  positivity
