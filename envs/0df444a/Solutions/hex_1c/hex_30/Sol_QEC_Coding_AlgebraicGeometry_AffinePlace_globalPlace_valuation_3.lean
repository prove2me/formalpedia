-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace_valuation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:29.368318+00:00
-- url     : https://prove2.me/submissions/191fc8d6-96d4-49e6-a413-27779a7059eb

import Definitions.hex_57.hex_24.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlace
import Definitions.hex_a7.hex_28.Def_QEC_Coding_AlgebraicGeometry_Places_GlobalPlace
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
open QEC.Coding.AlgebraicGeometry.AffinePlace
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.AffinePlace._p2m_local_instance_439b1c180e_47
theorem solution (P : carrier k F) :
    (globalPlace k F P).valuation = valuation k F P := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold globalPlace; try unfold valuation; first | rfl | ring | abel | norm_num | simp_all | grind)
