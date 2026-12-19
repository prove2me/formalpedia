-- Prove2me | solution 1 for CVQKD.Discrete.integrable_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:50.330489+00:00
-- url     : https://prove2.me/submissions/a3fb901c-2a84-4bc0-a63c-8c95d1b4c83b

import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_05.hex_d3.Thm_CVQKD_Discrete_coherent_measurable_ae
import Theorems.hex_bc.hex_8b.Thm_CVQKD_Fock_normalizedCoherent_norm

noncomputable section

/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Parallel.SourceReplacement
variable {μ : Measure ParameterMatrix}

theorem solution (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    Integrable (fun X => b X • normalizedCoherent n X) μ := by
  apply hi.norm.mono' (hi.aestronglyMeasurable.smul
    (coherent_measurable_ae hn id measurable_id hb))
  filter_upwards [hb] with X hX
  change ‖b X • normalizedCoherent n X‖ ≤ ‖b X‖
  rw [norm_smul, normalizedCoherent_norm n hn X hX, mul_one]
