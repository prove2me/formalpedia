-- Prove2me | Definitions.hex_68.hex_c9.Def_WeilConjectures_HigherDirectImage_CurveSecMainHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveSecMainHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:59.646892+00:00
-- url     : https://prove2.me/theorems/68c934fe-8e57-5d82-9eb3-72d4e127bb5f
-- title:
--   Local equation of a section, with base change
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. For $R$ local and $c$ smooth of relative dimension $1$ and separated, there are an affine open $V\supseteq\sigma(\operatorname{Spec}R)$ and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$, such that after any base change to a field the conclusions of the base-change interface hold.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq` (imported as a statement).
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_74.Def_WeilConjectures_HigherDirectImage_CurveSecLocalEq
import Theorems.hex_f2.hex_0f.Thm_WeilConjectures_HigherDirectImage_Curve_exists_secLocalEq
import Definitions.hex_46.hex_d8.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local equation of a section, with base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)}
  {σ : Spec (.of R) ⟶ X}

theorem exists_secLocalEq_interface [SmoothOfRelativeDimension 1 c] [IsSeparated c]
    (hσ : σ ≫ c = 𝟙 _) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) (t : Γ(X, V)),
      RingHom.ker (secEval σ V hσV) = Ideal.span {t} ∧
      secCompl σ (isClosed_range_sec hσ) ⊔ V = ⊤ ∧
      IsUnit ((mvInterToV (secCompl σ (isClosed_range_sec hσ)) V).appTop (V.topIso.inv t)) ∧
      ∀ (L : Type) [Field L] (ρ : Spec (.of L) ⟶ Spec (.of R)) (Y : Scheme.{0}) (g : Y ⟶ X)
        (cY : Y ⟶ Spec (.of L)), IsPullback g cY c ρ →
        g ⁻¹ᵁ secCompl σ (isClosed_range_sec hσ) ⊔ g ⁻¹ᵁ V = ⊤ ∧
        ∃ (x : Y) (hxV : x ∈ g ⁻¹ᵁ V),
          (∀ y : Y, y ∉ g ⁻¹ᵁ secCompl σ (isClosed_range_sec hσ) ↔ y = x) ∧
          Ideal.span {germAt (g ⁻¹ᵁ V) ((g ∣_ V).appTop (V.topIso.inv t)) x hxV} =
            maximalIdeal (Y.presheaf.stalk x) ∧
          IsUnit ((mvInterToV (g ⁻¹ᵁ secCompl σ (isClosed_range_sec hσ)) (g ⁻¹ᵁ V)).appTop
            ((g ∣_ V).appTop (V.topIso.inv t))) := by
  obtain ⟨V, hV, hσV, t, ht⟩ := WeilConjectures.HigherDirectImage.Curve.exists_secLocalEq hσ
  have hZ := isClosed_range_sec hσ
  refine ⟨V, hV, hσV, t, ht, secCompl_sup hZ hσV, isUnit_mvInter_sec hσ hZ hV hσV ht,
    fun L _ ρ Y g cY hP ↦ ?_⟩
  obtain ⟨-, h2, -, x, hx, h3, h4, h5⟩ := secBC_interface hσ hP hZ hV hσV ht
  exact ⟨h2, x, hx, h3, h4, h5⟩

end WeilConjectures.HigherDirectImage.Curve


