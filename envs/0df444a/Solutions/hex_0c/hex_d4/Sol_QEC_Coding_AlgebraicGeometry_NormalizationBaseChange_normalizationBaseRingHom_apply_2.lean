-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.NormalizationBaseChange.normalizationBaseRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:22.552832+00:00
-- url     : https://prove2.me/submissions/727e1e9e-0b97-4ce8-81a8-e86dc25b3cc3

import Mathlib.AlgebraicGeometry.Pullbacks
import Definitions.hex_3d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_NormalizationBaseChange
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.NormalizationBaseChange
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]
open scoped TensorProduct
variable {R₀ S₀ A₀ D₀ : Type} [CommRing R₀] [CommRing S₀] [CommRing A₀] [CommRing D₀]
  [Algebra R₀ S₀] [Algebra R₀ A₀]
theorem solution (e : S₀ ⊗[R₀] A₀ →+* D₀) (x : A₀) :
    normalizationBaseRingHom e x = e ((1 : S₀) ⊗ₜ[R₀] x) := by 
  rfl
