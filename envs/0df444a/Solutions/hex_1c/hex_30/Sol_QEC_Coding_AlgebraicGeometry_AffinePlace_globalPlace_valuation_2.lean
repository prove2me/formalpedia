-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.AffinePlace.globalPlace_valuation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:52.30892+00:00
-- url     : https://prove2.me/submissions/ad0643f2-815b-4612-80f1-ded885171c99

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
