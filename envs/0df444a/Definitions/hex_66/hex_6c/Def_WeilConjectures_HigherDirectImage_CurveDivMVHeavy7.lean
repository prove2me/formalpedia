-- Prove2me | Definitions.hex_66.hex_6c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy7
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy7
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:12:04.993608+00:00
-- url     : https://prove2.me/theorems/666c3c12-6f13-58b3-be94-72ed12fa4a6b
-- title:
--   $\operatorname{Pic}$ and $H^1(\mathbb G_m)$ on divisors
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. Through $\operatorname{Pic}(X)\cong H^1(X,\mathbb G_m)$, the class of a divisor $D$ is the boundary of $D$ in the divisor sequence.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 24.1 (tag 03P8), p. 27. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $\operatorname{Pic}$ and $H^1(\mathbb G_m)$ on divisors -/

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

lemma picEquivH1Gm_mk_divisorEquiv (D : ToType ((Dq c).obj.obj (op (termObj X)))) :
    haveI := compactSpace_of_isProper c
    picEquivH1Gm c (QuotientAddGroup.mk (divisorEquiv c D)) =
      boundary (divSeq_shortExact c) (termIsTerminal X) D := by
  have := compactSpace_of_isProper c
  let := ffAlg c
  let := ratFuncAlg c
  have := finiteDimensional_ratFuncAlg c
  change H1Gm_equiv_pic c (QuotientAddGroup.mk (divisorEquiv c D)) = _
  change H1Gm_equiv c (QuotientAddGroup.mk ((divisorEquiv c).symm (divisorEquiv c D))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


