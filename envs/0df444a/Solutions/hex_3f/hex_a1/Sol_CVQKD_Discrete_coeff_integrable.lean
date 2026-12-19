-- Prove2me | solution 1 for CVQKD.Discrete.coeff_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:44:45.831527+00:00
-- url     : https://prove2.me/submissions/1a2ffb8a-697b-4143-962a-5b89dfa69797

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_c9.hex_53.Thm_CVQKD_Operator_ae_norm_normalizedCoherent
import Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
import Theorems.hex_49.hex_b2.Thm_CVQKD_Operator_isFiniteMeasure_truncatedMeasure

noncomputable section

/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

theorem solution (hn : 4 ≤ n) (h1 : η < 1) (v : PhysicalSpace n) :
    Integrable (expansionCoeff v) (truncatedMeasure n η) := by
  have := isFiniteMeasure_truncatedMeasure n h1
  apply (integrable_const ‖v‖).mono'
    ((aestronglyMeasurable_normalizedCoherent n (by omega) h1).inner aestronglyMeasurable_const)
  filter_upwards [ae_norm_normalizedCoherent n (by omega) h1] with X hX
  exact (norm_inner_le_norm (normalizedCoherent n X) v).trans_eq (by rw [hX, one_mul])
