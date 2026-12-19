-- Prove2me | solution 1 for CVQKD.Energy.measurableSet_amplitudeBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:40.670494+00:00
-- url     : https://prove2.me/submissions/164590d7-48b6-44ab-92f3-39eb588f9642

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section

/-! The actual bounded-ball integral of ordinary optical coherent projectors.
Global POVM normalization is reused only in its proved weak form. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ComplexConjugate
open MeasureTheory Set
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem solution (R : ℝ) : MeasurableSet (amplitudeBall M R) :=
  measurableSet_le (continuous_norm.pow 2).measurable measurable_const
