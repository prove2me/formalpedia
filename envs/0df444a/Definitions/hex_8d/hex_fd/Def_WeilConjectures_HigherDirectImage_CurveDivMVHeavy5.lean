-- Prove2me | Definitions.hex_8d.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy5
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:40.647135+00:00
-- url     : https://prove2.me/theorems/8dfdd95d-f857-51c0-a45e-5f05b3d42dfc
-- title:
--   From the Mayer–Vietoris sequence to the divisor sequence
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). `mvToDiv`: the morphism of short exact sequences from the Mayer–Vietoris sequence to the divisor sequence $0\to\mathbb G_m\to g_*\mathbb G_{m,K(X)}\to\mathcal D\to0$, given by $t$, $(0,-t)$ and $-[x]$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50), Mayer–Vietoris, p. 73. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_0c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy1
import Definitions.hex_c9.hex_b5.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From the Mayer–Vietoris sequence to the divisor sequence -/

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

/-- The morphism from the Mayer–Vietoris sequence to the divisor sequence. -/
def mvToDiv : etaleMVShortComplex (opensEt U) (opensEt V) ⟶ divSeq c where
  τ₁ := (homFreeSheafEquiv _ _ (Gm X)).symm (Gm.mk X (mvUnit U V t ht))
  τ₂ := biprod.desc 0 (-(homFreeSheafEquiv _ _ (Gpush X)).symm ((Gpush X).obj.map
    (toTermObj (opensEt V)).op (globalUnit X (mvFunc c V t xpt hxV hord))))
  τ₃ := (homFreeSheafEquiv _ _ (Dq c)).symm (divPt c xpt)
  comm₁₂ := by
    apply (homFreeSheafEquiv _ _ (Gpush X)).injective
    rw [homFreeSheafEquiv_comp, Equiv.apply_symm_apply]
    change _ = homFreeSheafEquiv _ _ (Gpush X) (biprod.lift _ _ ≫ biprod.desc _ _)
    rw [biprod.lift_desc, Limits.comp_zero, zero_add, Preadditive.neg_comp, Preadditive.comp_neg,
      neg_neg, homFreeSheafEquiv_naturality, Equiv.apply_symm_apply, incl_mvUnit c U V t ht xpt hxV hord,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    congr 3
    exact congrArg Quiver.Hom.op ((termIsTerminal X).hom_ext _ _)
  comm₂₃ := by
    apply biprod.hom_ext'
    · erw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, Limits.zero_comp]
      apply (homFreeSheafEquiv _ _ (Dq c)).injective
      rw [homFreeSheafEquiv_zero, homFreeSheafEquiv_naturality, Equiv.apply_symm_apply]
      apply Cech.val_injective
      funext w
      change 0 = Cech.val (divPt c xpt) ((etalePt (kPts c)).map (toTermObj (opensEt U)) w)
      rw [divPt_U c U xpt hxU w]
    · erw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
      apply (homFreeSheafEquiv _ _ (Dq c)).injective
      rw [Preadditive.neg_comp, homFreeSheafEquiv_neg, homFreeSheafEquiv_comp,
        Equiv.apply_symm_apply, homFreeSheafEquiv_naturality, Equiv.apply_symm_apply]
      apply Cech.val_injective
      funext w
      change -(Cech.val _ w) = Cech.val (divPt c xpt) ((etalePt (kPts c)).map _ w)
      rw [divMap_mvFunc_V c U V t ht xpt hxV hxU hord w]
      rfl

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


