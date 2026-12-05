-- Prove2me | Definitions.hex_1a.hex_d6.Def_WeilConjectures_CurveTrace_TracePullbackEquivalence
-- name    : WeilConjectures_CurveTrace_TracePullbackEquivalence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:30:16.685216+00:00
-- url     : https://prove2.me/theorems/1ad6c04b-6509-5a68-8309-f30578165c24
-- title:
--   Pullback along an isomorphism is an equivalence
-- statement:
--   `coefficientPullbackIdIso`: $\mathrm{id}^{*}\cong\mathrm{id}$; for an isomorphism $f$, `coefficientPullbackCompInverseIso`, `coefficientPullbackInverseCompIso`: $f^{*}$ and $(f^{-1})^{*}$ are inverse, so $f^{*}$ is an equivalence and preserves injectives (instances).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b9.hex_03.Def_WeilConjectures_CurveTrace_TraceCoefficientPullbackComp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback along an isomorphism is an equivalence -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) (T : Scheme.{0})

/-- Pullback along the identity. -/
def coefficientPullbackIdIso : coefficientPullback n (𝟙 T) ≅ 𝟭 (Sheaves T n) :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor T n)).whiskeringRight
    (Sheaves T n)).preimageIso
      (coefficientPullbackForgetIso n (𝟙 T) ≪≫
        Functor.isoWhiskerLeft (forgetFunctor T n) (smallEtalePullbackId T) ≪≫
        Functor.rightUnitor (forgetFunctor T n) ≪≫
        (Functor.leftUnitor (forgetFunctor T n)).symm)

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- Pullback along an isomorphism then its inverse. -/
def coefficientPullbackCompInverseIso :
    coefficientPullback n f ⋙ coefficientPullback n (inv f) ≅ 𝟭 (Sheaves Y n) :=
  (coefficientPullbackCompIso n f (inv f)).symm ≪≫
    eqToIso (congrArg (coefficientPullback n) (IsIso.inv_hom_id f)) ≪≫
      coefficientPullbackIdIso n Y

/-- Pullback along the inverse then the isomorphism. -/
def coefficientPullbackInverseCompIso :
    coefficientPullback n (inv f) ⋙ coefficientPullback n f ≅ 𝟭 (Sheaves X n) :=
  (coefficientPullbackCompIso n (inv f) f).symm ≪≫
    eqToIso (congrArg (coefficientPullback n) (IsIso.hom_inv_id f)) ≪≫
      coefficientPullbackIdIso n X

/-- Pullback along an isomorphism is an equivalence. Registered as an instance. -/
instance coefficientPullback_isEquivalence : (coefficientPullback n f).IsEquivalence :=
  Functor.IsEquivalence.mk' (coefficientPullback n (inv f))
    (coefficientPullbackCompInverseIso n f).symm (coefficientPullbackInverseCompIso n f)

/-- Pullback along an isomorphism preserves injectives. Registered as an instance. -/
instance coefficientPullback_preservesInjectives :
    (coefficientPullback n f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_isEquivalence

end WeilConjectures.CurveTrace.CompactFrobenius


