-- Prove2me | Definitions.hex_46.hex_d8.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy4
-- name    : WeilConjectures_HigherDirectImage_CurveSecBCHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:42:03.472218+00:00
-- url     : https://prove2.me/theorems/46d814ad-1fa2-5e24-95b3-90d058823114
-- title:
--   The interface of the local equation after base change
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. With $U=X\setminus\sigma(\operatorname{Spec}R)$: $U\cup V=X$, $g^{-1}U\cup g^{-1}V=Y$, $t$ is invertible on $U\cap V$, its pullback is invertible on $g^{-1}U\cap g^{-1}V$, and its germ at $x$ generates $\mathfrak m_x$.
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_66.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy2
import Definitions.hex_2e.hex_68.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy3
import Definitions.hex_a4.hex_19.Def_WeilConjectures_HigherDirectImage_CurveSecEvalHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The interface of the local equation after base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

include hσ hP in

theorem secBC_interface (hZ : IsClosed (Set.range σ)) {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    secCompl σ hZ ⊔ V = ⊤ ∧ g ⁻¹ᵁ secCompl σ hZ ⊔ g ⁻¹ᵁ V = ⊤ ∧
      IsUnit ((mvInterToV (secCompl σ hZ) V).appTop (V.topIso.inv t)) ∧
      ∃ (x : Y) (hxV : x ∈ g ⁻¹ᵁ V), (∀ y : Y, y ∉ g ⁻¹ᵁ secCompl σ hZ ↔ y = x) ∧
        Ideal.span {germAt (g ⁻¹ᵁ V) ((g ∣_ V).appTop (V.topIso.inv t)) x hxV} =
          maximalIdeal (Y.presheaf.stalk x) ∧
        IsUnit ((mvInterToV (g ⁻¹ᵁ secCompl σ hZ) (g ⁻¹ᵁ V)).appTop
          ((g ∣_ V).appTop (V.topIso.inv t))) :=
  ⟨secCompl_sup hZ hσV, preimage_secCompl_sup hZ hσV, isUnit_mvInter_sec hσ hZ hV hσV ht,
    secBCPt hσ hP, secBCPt_mem hσ hP hσV, WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff hσ hP hZ,
    span_germAt_secBC_eq_maximalIdeal hσ hP hV hσV ht, isUnit_mvInter_secBC' hσ hP hZ hV hσV ht⟩

end BC

end WeilConjectures.HigherDirectImage.Curve


