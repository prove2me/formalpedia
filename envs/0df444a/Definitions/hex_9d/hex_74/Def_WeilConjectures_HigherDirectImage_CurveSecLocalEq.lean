-- Prove2me | Definitions.hex_9d.hex_74.Def_WeilConjectures_HigherDirectImage_CurveSecLocalEq
-- name    : WeilConjectures_HigherDirectImage_CurveSecLocalEq
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:52.076809+00:00
-- url     : https://prove2.me/theorems/9d74f873-9ca4-5ac1-b851-b61117d1cb87
-- title:
--   Evaluation along a section of a smooth curve over a local ring
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. For $R$ local, the file proves that an affine open containing $\sigma$ of the closed point contains $\sigma(\operatorname{Spec}R)$, compares germs at $\sigma$ of the closed point with evaluation, and proves that $\Gamma(X,V)$ is of finite presentation over $R$.
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation along a section of a smooth curve over a local ring -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)}
  {σ : Spec (.of R) ⟶ X}

lemma top_le_preimage_of_closedPoint_mem {W : X.Opens} (h : σ (closedPoint R) ∈ W) :
    ⊤ ≤ σ ⁻¹ᵁ W := fun q _ ↦
  ((specializes_closedPoint q).map σ.continuous).mem_open W.isOpen h

lemma stalkClosedPointIso_stalkMap_germ {V : X.Opens} (hσV : ⊤ ≤ σ ⁻¹ᵁ V)
    (h : σ (closedPoint R) ∈ V) (a : Γ(X, V)) :
    (stalkClosedPointIso (.of R)).hom (σ.stalkMap (closedPoint R) (X.presheaf.germ V _ h a)) =
      secEval σ V hσV a := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  have : (Spec (.of R)).presheaf.germ (σ ⁻¹ᵁ V) (closedPoint R) h (σ.app V a) =
      (Spec (.of R)).presheaf.germ ⊤ (closedPoint R) trivial (σ.appLE V ⊤ hσV a) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rw [this, ← CommRingCat.comp_apply, germ_stalkClosedPointIso_hom]
  rfl

omit [IsLocalRing R] in

lemma secEval_res {V W : X.Opens} (hWV : W ≤ V) (hσW : ⊤ ≤ σ ⁻¹ᵁ W) (hσV : ⊤ ≤ σ ⁻¹ᵁ V)
    (a : Γ(X, V)) : secEval σ W hσW (X.presheaf.map (homOfLE hWV).op a) = secEval σ V hσV a := by
  change (Scheme.ΓSpecIso _).hom ((X.presheaf.map (homOfLE hWV).op ≫ σ.appLE W ⊤ hσW) a) = _
  rw [Scheme.Hom.map_appLE]
  rfl

omit [IsLocalRing R] in

lemma secPull_finitePresentation [LocallyOfFinitePresentation c] {V : X.Opens}
    (hV : IsAffineOpen V) : (secPull c V).FinitePresentation := by
  have h := HasRingHomProperty.appLE @LocallyOfFinitePresentation c inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  exact RingHom.FinitePresentation.comp h
    (RingHom.FinitePresentation.of_bijective (ConcreteCategory.bijective_of_isIso _))

end WeilConjectures.HigherDirectImage.Curve


