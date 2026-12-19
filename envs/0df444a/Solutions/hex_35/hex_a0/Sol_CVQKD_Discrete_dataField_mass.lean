-- Prove2me | solution 1 for CVQKD.Discrete.dataField_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:46.305101+00:00
-- url     : https://prove2.me/submissions/d50d082c-a9ff-498c-87a9-0023e8549c1b

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_f3.hex_34.Thm_CVQKD_Discrete_accepted_mass_le_one
import Theorems.hex_1b.hex_71.Thm_CVQKD_Discrete_dataField_actual

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem solution (hi : Integrable (dataField T C M N) (sampleMeasure n m)) :
    (∫ z, realTrace (dataField T C M N z) ∂sampleMeasure n m) ≤ 1 := by
  rw [sample_integral (fun z => realTrace (dataField T C M N z)) (traceCLM.integrable_comp hi)]
  refine le_trans (le_of_eq ?_) (accepted_mass_le_one C N T)
  apply Finset.sum_congr rfl
  intro r _
  apply integral_congr_ae
  filter_upwards with y
  rw [← dataField_actual T C M N, map_smul, smul_eq_mul]
