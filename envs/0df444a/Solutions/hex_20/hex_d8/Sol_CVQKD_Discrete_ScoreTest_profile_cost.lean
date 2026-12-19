-- Prove2me | solution 1 for CVQKD.Discrete.ScoreTest.profile_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:38.849697+00:00
-- url     : https://prove2.me/submissions/939dbc1c-49a3-4c18-bcb5-ecf2b9a698b5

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

theorem solution (y : Outcome n) (hy : T.profile y) :
    (∏ i, ENNReal.ofReal (Real.exp (T.price (y i)))) ≤ ENNReal.ofReal (Real.exp T.cost) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold price cost
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hy.2 k) (T.nonneg k)
