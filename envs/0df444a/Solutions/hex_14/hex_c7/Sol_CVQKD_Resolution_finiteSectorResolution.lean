-- Prove2me | solution 1 for CVQKD.Resolution.finiteSectorResolution
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:24.48571+00:00
-- url     : https://prove2.me/submissions/3961c104-1c60-4b1e-a310-723798d4a5a5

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
import Theorems.hex_3c.hex_54.Thm_CVQKD_Resolution_bounded_holomorphic_reproducing
import Theorems.hex_3c.hex_ae.Thm_CVQKD_Resolution_integrable_sectorMatrixElement
import Theorems.hex_4e.hex_ed.Thm_CVQKD_Resolution_sectorAmplitude_bounded
import Theorems.hex_72.hex_4b.Thm_CVQKD_Resolution_sectorIntegral_of_reproducing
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

theorem solution (n : ℕ) (hn : 4 ≤ n) (k l : ℕ)
    (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    Integrable (sectorMatrixElement n k l u v) (manuscriptMeasure n) ∧
      (∫ A, sectorMatrixElement n k l u v A ∂manuscriptMeasure n) =
        if k = l then inner ℂ u v else 0 := by
  refine ⟨integrable_sectorMatrixElement hn k l u v, ?_⟩
  apply sectorIntegral_of_reproducing n hn _ k l u v hu hv
  intro k u _ A hA
  exact bounded_holomorphic_reproducing n hn
    (fun Z => inner ℂ u (coherentSector n k Z))
    (measurable_sectorAmplitude n k u)
    (differentiable_sectorAmplitude n k u).differentiableOn
    (sectorAmplitude_bounded n k u) A hA
