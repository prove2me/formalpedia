-- Prove2me | Definitions.hex_5a.hex_e8.Def_WeilConjectures_Etale_ElemFibBaseChangePi
-- name    : WeilConjectures_Etale_ElemFibBaseChangePi
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:36:41.713356+00:00
-- url     : https://prove2.me/theorems/5ae81e07-0b1c-57d4-9b48-42c78a292b63
-- title:
--   Base change of an elementary fibration datum
-- statement:
--   An `ElemFibData B` consists of a scheme $X$, a morphism $f:X\to\operatorname{Spec}B$ and a finite morphism $\pi:X\to\mathbb P^1_B$ with $\pi$ followed by the projection equal to $f$. Let $\varphi:B\to C$ be a ring map.
--
--   - `elemFibBaseChangePi D φ`: the morphism $X\times_{\operatorname{Spec}B}\operatorname{Spec}C\to\mathbb P^1_C$ induced by $\pi$; it lies over $\operatorname{Spec}C$ and makes a cartesian square with $\pi$;
--   - `isFinite_elemFibBaseChangePi`: it is finite (registered as an instance);
--   - `elemFibBaseChange D φ`: the resulting `ElemFibData C`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Finiteness of the base change: Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 45.6 (tag 01WL), p. 107. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of an elementary fibration datum -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

namespace WeilConjectures.Etale

variable {B : Type} [CommRing B] (D : ElemFibData B) {C : Type} [CommRing C] (φ : B →+* C)

/-- The map from the base change of `X` to the projective line over `C`, induced by `π`. -/
def elemFibBaseChangePi :
    pullback D.f (Spec.map (CommRingCat.ofHom φ)) ⟶ P1 C :=
  letI := φ.toAlgebra
  (P1.isPullback_bcMap B C).lift (pullback.fst _ _ ≫ D.π) (pullback.snd _ _)
    (by rw [Category.assoc, D.fac, pullback.condition])

theorem elemFibBaseChangePi_π :
    elemFibBaseChangePi D φ ≫ P1.π C = pullback.snd D.f (Spec.map (CommRingCat.ofHom φ)) := by
  let _ := φ.toAlgebra
  exact (P1.isPullback_bcMap B C).lift_snd _ _ _

theorem isPullback_elemFibBaseChangePi :
    letI := φ.toAlgebra
    IsPullback (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))) (elemFibBaseChangePi D φ) D.π
      (P1.bcMap B C) := by
  let _ := φ.toAlgebra
  refine IsPullback.of_bot ?_ ?_ (P1.isPullback_bcMap B C)
  · rw [elemFibBaseChangePi_π, D.fac]
    exact IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom φ))
  · exact ((P1.isPullback_bcMap B C).lift_fst _ _ _).symm

/-- The base-changed map to the projective line is finite. Registered as an instance. -/
instance isFinite_elemFibBaseChangePi : IsFinite (elemFibBaseChangePi D φ) := by
  let _ := φ.toAlgebra
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_elemFibBaseChangePi D φ) inferInstance

/-- The base change of an elementary fibration datum along a ring map. -/
abbrev elemFibBaseChange : ElemFibData C where
  X := pullback D.f (Spec.map (CommRingCat.ofHom φ))
  f := pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))
  π := elemFibBaseChangePi D φ
  fac := elemFibBaseChangePi_π D φ

end WeilConjectures.Etale


