-- Prove2me | Definitions.hex_c9.hex_b5.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy4
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:25.76943+00:00
-- url     : https://prove2.me/theorems/c9b5c31c-61ac-5793-b1c5-8c1a84f91e34
-- title:
--   The divisor of the local equation on $V$
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). On $V$, the divisor of `mvFunc` is the divisor $[x]$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_b4.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy2
import Definitions.hex_c1.hex_3c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor of the local equation on $V$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Free
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

end Free

variable {X : Scheme.{0}}

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

section Construction

variable (U V : X.Opens) (t : Γ(V.toScheme, ⊤)) (ht : IsUnit ((mvInterToV U V).appTop t))
  (xpt : (etalePt (kPts c)).obj (termObj X)) (hxV : xpt.1 (default : Spec (.of k)) ∈ V)
  (hxU : ∀ y : X, y ∉ U ↔ y = xpt.1 (default : Spec (.of k)))
  (hord : Ideal.span {germAt V t _ hxV} = IsLocalRing.maximalIdeal _)

include ht hxU in

lemma divMap_mvFunc_V (w : (etalePt (kPts c)).obj (opensEt V)) :
    Cech.val ((divMap c).hom.app (op (opensEt V)) ((Gpush X).obj.map (toTermObj (opensEt V)).op
      (globalUnit X (mvFunc c V t xpt hxV hord)))) w =
        Finsupp.single xpt (1 : ℤ) ((etalePt (kPts c)).map (toTermObj (opensEt V)) w) := by
  have h := congrArg (fun φ ↦ Cech.val (φ (globalUnit X (mvFunc c V t xpt hxV hord))) w)
    ((divMap c).hom.naturality (toTermObj (opensEt V)).op)
  simp only [ConcreteCategory.comp_apply] at h
  erw [h, divMap_globalUnit_apply]
  exact ord_funcOf c U V t ht xpt hxV hxU hord _ (kPt_opens_mem c V w)

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


