-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieInh.smooth_affineSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:17:51.686429+00:00
-- url     : https://prove2.me/submissions/28d01abe-d5c4-47aa-baa0-cda7f30449c5

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Theorems.hex_99.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_LieInh_stdSmooth_mvPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.LieInh
theorem _root_.solution (S : Scheme.{0}) (n : ℕ) :
    SmoothOfRelativeDimension n (𝔸(Fin n; S) ↘ S) := by
  have hZ : SmoothOfRelativeDimension n (𝔸(Fin n; Spec (CommRingCat.of ℤ)) ↘ Spec (CommRingCat.of ℤ)) := by
    have e : (𝔸(Fin n; Spec (CommRingCat.of ℤ)) ↘ Spec (CommRingCat.of ℤ)) =
        (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℤ)).hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
      rw [← AffineSpace.SpecIso_inv_over, Iso.hom_inv_id_assoc]
    rw [e, MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n),
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 (stdSmooth_mvPolynomial ℤ n))
  have := smoothOfRelativeDimension_isStableUnderBaseChange n
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
    (AffineSpace.isPullback_map (n := Fin n)
      (S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (S.presheaf.obj (Opposite.op ⊤)))))) hZ
end GlobalTheory.CompanionTheory.Ar.LieInh
