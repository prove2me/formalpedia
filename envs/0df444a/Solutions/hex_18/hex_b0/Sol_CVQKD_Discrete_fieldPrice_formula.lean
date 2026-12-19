-- Prove2me | solution 1 for CVQKD.Discrete.fieldPrice_formula
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:13.66468+00:00
-- url     : https://prove2.me/submissions/32f33ee0-fe98-45a4-b319-215fd30370ab

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}

theorem solution (s h a : ℝ) (x y : Outcome n) :
    fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) =
      piWeight ^ n * ENNReal.ofReal (Real.exp (-s *
        (h * ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * a * (inner ℂ x y).re))) := by
  unfold fieldPrice scoreWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Finset.mul_sum]
  have he (i : Fin n) : inner ℂ (x i) (y i) = conj (x i) * y i := by
    rw [RCLike.inner_apply, mul_comm]
  simp only [opticalScore, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, he, Complex.re_sum]
