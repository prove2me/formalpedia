-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.GlobalPlace.directChartDivisor_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:50:14.595638+00:00
-- url     : https://prove2.me/submissions/da42e883-a50a-4774-a84d-6e54ef7bf062

import Definitions.hex_75.hex_ee.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_AffineCountBridge
import Definitions.hex_49.hex_6a.Def_QEC_Coding_AlgebraicGeometry_Places_InverseAffinePlace
import Definitions.hex_3a.hex_79.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_Space
import Definitions.hex_f5.hex_72.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_ChartContainment
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [π : Algebra k[X] F] [ρ : Algebra k⟮X⟯ F]
variable [τ : IsScalarTower k[X] k⟮X⟯ F]
variable [φ : _root_.FunctionField k F]
variable [s : Algebra.IsSeparable k⟮X⟯ F]
theorem solution
    (G : Divisor (@GlobalPlace k F _ _ _ (@AffinePlace.constantAlgebra k F _ _ π)))
    (P : AffinePlace.carrier k F) :
    GlobalPlace.directChartDivisor k F G P = G (AffinePlace.globalPlace k F P) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold GlobalPlace.directChartDivisor; try unfold AffinePlace.globalPlace; first | rfl | simp_all | ring | omega | grind | aesop)
