-- Prove2me | solution 1 for CVQKD.Discrete.measurable_branchDensity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:40:25.607468+00:00
-- url     : https://prove2.me/submissions/3d734b62-89fe-4d0c-8364-c9d30bf99083

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted

noncomputable section

/-! The retained probabilities are computed by the diagonal blocks of the
instrument. After the disk charge and rotation, all flags are evaluated on
the same unprojected continuous vector. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : ModeUnitary n) (ψ : Joint n H) (R : H →L[ℂ] H) :
    Measurable (branchDensity T L U ψ R) :=
  Finset.measurable_fun_sum _ fun r _ =>
    (((R.continuous.comp (continuous_sampleVector L U ψ r)).norm.pow 2).measurable.ennreal_ofReal
      ).indicator (T.measurable_accepted r)
