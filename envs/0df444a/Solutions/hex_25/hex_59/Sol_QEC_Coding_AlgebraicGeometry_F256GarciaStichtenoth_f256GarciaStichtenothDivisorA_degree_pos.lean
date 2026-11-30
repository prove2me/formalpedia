-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256GarciaStichtenothDivisorA_degree_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T06:04:19.633472+00:00
-- url     : https://prove2.me/submissions/97f23875-96be-4488-8f09-30f8b79fdfdc

import Definitions.hex_db.hex_8d.Def_QEC_Coding_AlgebraicGeometry_Towers_ClosureGenus
import Definitions.hex_af.hex_d5.Def_QEC_Coding_AlgebraicGeometry_Towers_SelectedFibreSeparation
import Definitions.hex_fe.hex_82.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWZeroRamification
import Definitions.hex_d6.hex_5a.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWRamification
import Definitions.hex_ce.hex_82.Def_QEC_Coding_AlgebraicGeometry_Towers_ExplicitGarciaStichtenothTower
import Theorems.hex_c8.hex_2f.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256GarciaStichtenothLength_div_fifteen_pos
import Theorems.hex_59.hex_78.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256GarciaStichtenothAlpha_mul_degree_divisorA

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open Filter FunctionFieldDifferential
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution (i : ℕ) :
    0 < Divisor.degree GlobalPlace.residueDegree (f256GarciaStichtenothDivisorA i) := by
  have hp : (0 : ℤ) < (f256GarciaStichtenothLength i / 15 : ℕ) := by
    exact_mod_cast f256GarciaStichtenothLength_div_fifteen_pos i
  by_contra hn
  have h := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (f256GarciaStichtenothAlpha i))
    (le_of_not_gt hn)
  rw [f256GarciaStichtenothAlpha_mul_degree_divisorA] at h
  omega
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
