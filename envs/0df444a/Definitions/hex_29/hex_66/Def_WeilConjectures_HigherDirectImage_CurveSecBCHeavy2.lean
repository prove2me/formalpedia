-- Prove2me | Definitions.hex_29.hex_66.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy2
-- name    : WeilConjectures_HigherDirectImage_CurveSecBCHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:30.121184+00:00
-- url     : https://prove2.me/theorems/29664084-f494-5a88-8b17-76ecb579b798
-- title:
--   The pulled-back equation generates the maximal ideal
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. The germ at $x$ of the pullback of $t$ generates the maximal ideal of $\mathcal O_{Y,x}$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal` (imported as a statement).
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_aa.hex_79.Thm_WeilConjectures_HigherDirectImage_Curve_span_germ_secBC_eq_maximalIdeal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pulled-back equation generates the maximal ideal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

theorem span_germAt_secBC_eq_maximalIdeal {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    Ideal.span {germAt (g ⁻¹ᵁ V) ((g ∣_ V).appTop (V.topIso.inv t)) _
        (secBCPt_mem hσ hP hσV)} =
      maximalIdeal (Y.presheaf.stalk (secBCPt hσ hP)) := by
  rw [appTop_restrict_topIso_inv, germAt_topIso_inv]
  exact WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal hσ hP hV hσV ht

end BC

end WeilConjectures.HigherDirectImage.Curve


