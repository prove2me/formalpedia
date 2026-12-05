-- Prove2me | Definitions.hex_5d.hex_be.Def_WeilConjectures_Etale_QuotientTensorPullbackSquares
-- name    : WeilConjectures_Etale_QuotientTensorPullbackSquares
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:28.887999+00:00
-- url     : https://prove2.me/theorems/5dbec1af-2b05-5467-9eb9-00b90582cf2d
-- title:
--   Cartesian squares of spectra for quotients and tensor products
-- statement:
--   For a ring map $A\to B$ and an ideal $I\subseteq A$, the square of rings $A\to B$, $A\to A/I$, $B\to B/IB$ is a pushout and the square of spectra is a pullback (`isPushout_quotient`, `isPullback_quotient`). For $B\to C$ and an ideal $J\subseteq B$, $\operatorname{Spec}(B/J\otimes_BC)$ is the fibre product of $\operatorname{Spec}C$ and $\operatorname{Spec}B/J$ over $\operatorname{Spec}B$ (`isPullback_tensor`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_91.Def_WeilConjectures_Etale_HenselFEtLift
import Definitions.hex_dd.hex_37.Def_WeilConjectures_Etale_TorsionKillingBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cartesian squares of spectra for quotients and tensor products -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale.TorsionKilling

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Quotient

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)

lemma isPushout_quotient :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B))))
      (CommRingCat.ofHom (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)))) := by
  refine (CommRingCat.isPushout_tensorProduct A B (A ⧸ I)).of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toRingEquiv.toCommRingCatIso
    (by simp) (by ext; simp) ?_ ?_
  · ext b
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm (b ⊗ₜ[A] 1) =
      Ideal.Quotient.mk _ b
    rw [← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      AlgEquiv.symm_apply_apply]
  · ext a
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm
      (1 ⊗ₜ[A] Ideal.Quotient.mk I a) = algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B))
        (Ideal.Quotient.mk I a)
    rw [show (1 : B) ⊗ₜ[A] Ideal.Quotient.mk I a = (algebraMap A B a) ⊗ₜ[A] (1 : A ⧸ I) by
      rw [show Ideal.Quotient.mk I a = a • (1 : A ⧸ I) by
        rw [Algebra.smul_def, mul_one]; rfl, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one],
      ← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, AlgEquiv.symm_apply_apply]
    rfl

lemma isPullback_quotient :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)))))
      (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient A B I)

end Quotient

section Tensor

variable (B C : Type u) [CommRing B] [CommRing C] [Algebra B C] (J : Ideal B)

lemma algebraMap_tensor_eq :
    CommRingCat.ofHom (algebraMap (B ⧸ J) ((B ⧸ J) ⊗[B] C)) =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom) := by
  ext x
  rfl

lemma isPullback_tensor :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : C →+* (B ⧸ J) ⊗[B] C)))
      (Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ J) ((B ⧸ J) ⊗[B] C))))
      (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := by
  rw [algebraMap_tensor_eq]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B (B ⧸ J) C)).flip

end Tensor

end WeilConjectures.Etale.TorsionKilling


