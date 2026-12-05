-- Prove2me | Definitions.hex_12.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy9
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy9
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:21.798158+00:00
-- url     : https://prove2.me/theorems/122c496b-a8d8-50b7-a5f7-6e084312c26d
-- title:
--   The degree of the Mayer–Vietoris class
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). The line bundle class of $\delta_{MV}(t)$ has degree $-1$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 24.1 (tag 03P8), p. 27. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_eb.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy6
import Definitions.hex_66.hex_6c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy7

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree of the Mayer–Vietoris class -/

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

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

include hxU hord in

theorem picDeg_mvGmClass :
    letI := ffAlg c
    haveI := hasPrincipalDivisors_ff c
    Curve.picDeg k X.functionField
      ((picEquivH1Gm c).symm (mvGmClass U V hUV (mvUnit U V t ht))) = -1 := by
  let := ffAlg c
  have := hasPrincipalDivisors_ff c
  have := compactSpace_of_isProper c
  have := WeilConjectures.isCurveOver_functionField c
  have hcl : IsClosed ({x} : Set X) := by
    have : ({x} : Set X) = (U : Set X)ᶜ := by
      ext y
      simp [hxU y]
    rw [this]
    exact U.isOpen.isClosed_compl
  obtain ⟨xpt, rfl⟩ := exists_kPt c hcl
  rw [mvGmClass_eq_boundary c U V t ht xpt hxV hxU hord hUV, ← picEquivH1Gm_mk_divisorEquiv,
    AddEquiv.symm_apply_apply, Curve.picDeg_mk, divisorEquiv_divPt, map_neg,
    AlgebraicCurve.Divisor.degree_single, AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed]
  simp

end Main

end WeilConjectures.HigherDirectImage.Curve


