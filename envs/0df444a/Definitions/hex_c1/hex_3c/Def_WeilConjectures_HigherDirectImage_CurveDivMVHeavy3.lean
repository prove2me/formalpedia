-- Prove2me | Definitions.hex_c1.hex_3c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:12:00.906533+00:00
-- url     : https://prove2.me/theorems/c13cf7c1-7b53-501d-a2ce-90bbe59bee9e
-- title:
--   The divisor map on global units
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. The divisor map of the fundamental exact sequence sends a rational function to the family of its orders at the $k$-points.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.ordAt_idChart` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4e.hex_1a.Thm_WeilConjectures_Etale_ordAt_idChart
import Definitions.hex_49.hex_8a.Def_WeilConjectures_Etale_CurveGlobalHeavy
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The divisor map on global units -/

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

lemma divMap_globalUnit_apply (F : X.functionFieldˣ)
    (y : (etalePt (kPts c)).obj (termObj X)) :
    letI := ffAlg c
    Cech.val ((divMap c).hom.app (op (termObj X)) (globalUnit X F)) y = (placeOf c y).ord F := by
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := y.1 (default : Spec (.of k))) (U := ⊤) trivial
  have : Nonempty W := ⟨⟨_, hyW⟩⟩
  rw [divMap_globalUnit c y hW hyW F, WeilConjectures.Etale.ordAt_idChart c y hW hyW (placeOf c y) (placeOf_spec c y) F]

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

end Main

end WeilConjectures.HigherDirectImage.Curve


