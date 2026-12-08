-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.NormalizationBaseChange.normalizationBaseRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.934244+00:00
-- url     : https://prove2.me/submissions/19e2e631-9eb8-45cc-90e3-eaed12ea8f76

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
