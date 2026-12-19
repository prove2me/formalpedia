-- Prove2me | solution 1 for CVQKD.Discrete.ScoreTest.measurable_accepted
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:37.106983+00:00
-- url     : https://prove2.me/submissions/2a36326f-5d0f-43c4-b3fc-5462e4aee16b

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Charges and acceptance are evaluated on the original samples. The
additional measurable test can include, for example, energy constraints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ}
open CVQKD.Discrete.ScoreTest
variable (T : ScoreTest n m l)

theorem solution (r : Fin n → Fin m) : MeasurableSet (T.accepted r) := by
  have hc (i : Fin n) : Continuous (fun y : Outcome n => y i) :=
    PiLp.continuous_apply 2 _ i
  simp only [accepted, profile, Set.ofPred_and, Set.ofPred_forall]
  refine ((MeasurableSet.iInter fun i => measurableSet_le (hc i).norm.measurable
    measurable_const).inter (MeasurableSet.iInter fun k =>
      measurableSet_le ?_ measurable_const)).inter
        ((measurableSet_le ?_ measurable_const).inter (T.measurable_extra r))
  · exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt measurable_const (hc i).norm.measurable)
        measurable_const measurable_const
  · apply Finset.measurable_fun_sum
    intro i _
    unfold opticalScore
    exact (continuous_const.add ((hc i).norm.pow 2) |>.sub
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (hc i))))).measurable
