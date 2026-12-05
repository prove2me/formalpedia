-- Prove2me | Definitions.hex_35.hex_eb.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy6
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:38.793995+00:00
-- url     : https://prove2.me/theorems/35eb43d0-3f22-5f3a-ad1e-cd1b838489bb
-- title:
--   The Mayer–Vietoris class is a divisor boundary
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). $\delta_{MV}(t)$ equals the boundary of $-[x]$ in the divisor sequence.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50), Mayer–Vietoris, p. 73. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_28.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_equiv0_mk0_freeTerminal
import Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
import Definitions.hex_8d.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy5

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Mayer–Vietoris class is a divisor boundary -/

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

include hxU hord in

theorem mvGmClass_eq_boundary :
    mvGmClass U V hUV (mvUnit U V t ht) =
      boundary (divSeq_shortExact c) (termIsTerminal X) (divPt c xpt) := by
  have h2 := (etaleMV_shortExact (opensEt U) (opensEt V)
    (range_opensEt_union U V hUV)).extClass_naturality (divSeq_shortExact c)
      (mvToDiv c U V t ht xpt hxV hxU hord)
  change (Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal X)).inv).comp
    (mvGmExt U V hUV (mvUnit U V t ht)) (zero_add 1) = _
  rw [mvGmExt_eq]
  erw [h2]
  rw [Ext.mk₀_comp_mk₀_assoc]
  change _ = ((Sheaf.H.equiv₀ (Dq c) (termIsTerminal X)).symm (divPt c xpt)).comp _ (zero_add 1)
  congr 1
  apply (Sheaf.H.equiv₀ (Dq c) (termIsTerminal X)).injective
  rw [AddEquiv.apply_symm_apply, WeilConjectures.HigherDirectImage.Curve.equiv0_mk0_freeTerminal]
  exact Equiv.apply_symm_apply _ _

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


