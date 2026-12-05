-- Prove2me | Definitions.hex_a4.hex_19.Def_WeilConjectures_HigherDirectImage_CurveSecEvalHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveSecEvalHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:14:06.814501+00:00
-- url     : https://prove2.me/theorems/a41940f1-6795-53aa-b211-91ff766c6f4f
-- title:
--   The local equation is invertible off the section
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. For $V$ affine and $\ker(\mathrm{secEval})=(t)$, $t$ is invertible on $(X\setminus\sigma(\operatorname{Spec}R))\cap V$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ` and `WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ` (imported as statements).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a3.hex_ba.Thm_WeilConjectures_HigherDirectImage_Curve_isUnit_mvInter_of_germ
import Theorems.hex_d7.hex_3a.Thm_WeilConjectures_HigherDirectImage_Curve_mem_range_of_not_isUnit_germ

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The local equation is invertible off the section -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section Sec

variable {R : Type} [CommRing R] {X : Scheme.{0}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X)

variable {c σ}

lemma isUnit_mvInter_sec (hσ : σ ≫ c = 𝟙 _) (hZ : IsClosed (Set.range σ)) {V : X.Opens}
    (hV : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)}
    (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    IsUnit ((mvInterToV (secCompl σ hZ) V).appTop (V.topIso.inv t)) :=
  isUnit_mvInter_of_germ _ V t fun y hyU hyV ↦ by
    by_contra hu
    exact hyU (mem_range_of_not_isUnit_germ hσ hV hσV ht hyV hu)

end Sec

end WeilConjectures.HigherDirectImage.Curve


