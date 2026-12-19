-- Prove2me | solution 1 for CVQKD.Resolution.finiteProjectedResolution
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:58.562491+00:00
-- url     : https://prove2.me/submissions/7770fe6b-655a-441d-92c3-fa223abd9a51

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_93.hex_43.Thm_CVQKD_Resolution_finiteProjectedResolution_of_sectorIntegral
import Theorems.hex_14.hex_c7.Thm_CVQKD_Resolution_finiteSectorResolution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section

/-! Exact finite-sector and finite projected resolutions on the reviewed physical
pair spans, for the manuscript's literal invariant measure. All analytic premises
of the intermediate extraction and assembly implications are discharged below. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧
    (∫ A, inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v := by
  apply finiteProjectedResolution_of_sectorIntegral n hn _ K u v hu hv
  intro k l u v hu hv
  exact (finiteSectorResolution n hn k l u v hu hv).2
