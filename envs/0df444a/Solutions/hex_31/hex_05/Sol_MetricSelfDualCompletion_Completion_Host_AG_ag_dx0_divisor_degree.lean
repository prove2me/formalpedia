-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_dx0_divisor_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:47.987647+00:00
-- url     : https://prove2.me/submissions/4b60a8c3-b920-4677-b711-3fac08f06e5b

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Definitions.hex_1b.hex_95.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Genus
import Theorems.hex_6b.hex_71.Thm_QEC_Coding_AlgebraicGeometry_CanonicalDivisor_degree_eq_two_mul_genus_sub_two
import Theorems.hex_4b.hex_a3.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_differentialDivisor_isCanonical
import Theorems.hex_c0.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_functionFieldDifferentialGenerator_ne_zero
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
theorem GenusT1.key (h : ℕ)
    [@IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h))] :
    ∀ [κ : Algebra F256 (SourceField h)] [IsScalarTower F256 (RatFunc F256) (SourceField h)],
      κ = @AffinePlace.constantAlgebra F256 (SourceField h) _ _
        (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h) →
      Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h))
        (differentialDivisor (k := F256) (F := SourceField h)
          (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
          functionFieldDifferentialGenerator_ne_zero) =
      2 * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) - 2 := by
  intro κ _ hκ
  subst hκ
  letI : Algebra F256 (SourceField h) := @AffinePlace.constantAlgebra F256 (SourceField h) _ _
    (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h)
  exact CanonicalDivisor.degree_eq_two_mul_genus_sub_two F256 (SourceField h)
    (differentialDivisor_isCanonical (k := F256) (F := SourceField h)
      (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
      functionFieldDifferentialGenerator_ne_zero)
theorem solution (h : ℕ)
    [@IsFullConstantField F256 (SourceField h) _ _
      (@AffinePlace.constantAlgebra F256 (SourceField h) _ _ (MetricSelfDualCompletion.Completion.Host.AG.agPolyAlgebra h))] :
    Divisor.degree (GlobalPlace.residueDegree (k := F256) (F := SourceField h))
        (differentialDivisor (k := F256) (F := SourceField h)
          (functionFieldDifferentialGenerator (k := F256) (F := SourceField h))
          functionFieldDifferentialGenerator_ne_zero) =
      2 * (GlobalPlace.functionFieldGenus F256 (SourceField h) : ℤ) - 2 :=
  GenusT1.key h (MetricSelfDualCompletion.Completion.Host.AG.agDirectConstant_eq h).symm
