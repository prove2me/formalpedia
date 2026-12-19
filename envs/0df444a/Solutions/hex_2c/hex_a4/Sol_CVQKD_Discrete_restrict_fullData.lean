-- Prove2me | solution 1 for CVQKD.Discrete.restrict_fullData
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:30.022672+00:00
-- url     : https://prove2.me/submissions/6bdc77e7-c581-4da7-b139-e744fd77451e

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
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
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

theorem solution {l : ℕ} (T : ScoreTest n m l) :
    (scoreEvent T).indicator (fullData C N) = dataField T C M N := by
  funext ⟨y,r⟩
  have he := congrArg (fun x : HermitianTC E => (Real.pi^n) • x)
    (dataField_actual T C M N r y)
  rw [smul_inv_smul₀ (by positivity)] at he
  rw [he]
  by_cases hz : y ∈ T.accepted r <;> simp [scoreEvent,hz,fullData]
