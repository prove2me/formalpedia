-- Prove2me | solution 1 for CVQKD.Discrete.coherent_measurable_ae
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:36.047289+00:00
-- url     : https://prove2.me/submissions/c2e81e2c-1ac2-4864-8f99-1b0ddd9cd322

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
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
import Theorems.hex_6f.hex_6d.Thm_CVQKD_Operator_tendsto_normalizedCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

/-! Full-ball Bessel bound for every ambient vector, via projections
and Fatou. The resolution normalization is the project's manuscriptMeasure. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD

theorem solution {n : ℕ} (hn : 0 < n) {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : A → ParameterMatrix) (hf : Measurable f)
    (hb : ∀ᵐ X ∂μ, f X ∈ matrixBall) :
    AEStronglyMeasurable (fun X => normalizedCoherent n (f X)) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun K X => normalizedCutoff n K (f X))
  · intro K
    have hc : Continuous (normalizedCutoff n K) := by unfold normalizedCutoff; fun_prop
    exact (hc.stronglyMeasurable.comp_measurable hf).aestronglyMeasurable
  · exact hb.mono (fun X hX => tendsto_normalizedCutoff n hn _ hX)
