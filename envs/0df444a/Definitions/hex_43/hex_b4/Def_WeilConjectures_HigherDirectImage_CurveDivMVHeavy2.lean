-- Prove2me | Definitions.hex_43.hex_b4.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:36.151202+00:00
-- url     : https://prove2.me/theorems/43b473de-9b63-588c-b624-0e24595b0331
-- title:
--   Orders of the local equation
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. If the germ of $t$ at $x$ generates $\mathfrak m_x$ and $t$ is invertible on $U\cap V$, then $\operatorname{ord}_x(t)=1$ and $\operatorname{ord}_y(t)=0$ for every other $k$-point $y\in V$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_55.hex_b4.Thm_WeilConjectures_HigherDirectImage_Curve_isUnit_germAt_of_mem
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Orders of the local equation -/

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

include ht hxU hord in

lemma ord_funcOf (y : (etalePt (kPts c)).obj (termObj X)) (hy : y.1 (default : Spec (.of k)) ∈ V) :
    letI := ffAlg c
    (placeOf c y).ord (funcOf V t (genericPoint_mem_of hxV)) = Finsupp.single xpt (1 : ℤ) y := by
  let := ffAlg c
  by_cases h : y = xpt
  · subst h
    rw [Finsupp.single_eq_same]
    rw [← algebraMap_germAt V t _ hxV]
    exact (ord_placeOf_of_span c y hord).1
  · have hne : y.1 (default : Spec (.of k)) ≠ xpt.1 (default : Spec (.of k)) :=
      fun e ↦ h (kPt_ext c e)
    have hyU : y.1 (default : Spec (.of k)) ∈ U := by
      by_contra hc
      exact hne ((hxU _).1 hc)
    rw [← algebraMap_germAt V t _ hy, Finsupp.single_eq_of_ne h]
    exact ord_placeOf_of_isUnit c y (WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem U V t ht hyU hy)

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


