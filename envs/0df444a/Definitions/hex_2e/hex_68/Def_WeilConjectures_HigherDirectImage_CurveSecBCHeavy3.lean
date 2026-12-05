-- Prove2me | Definitions.hex_2e.hex_68.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy3
-- name    : WeilConjectures_HigherDirectImage_CurveSecBCHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:14.423668+00:00
-- url     : https://prove2.me/theorems/2e684910-f11d-5445-88b5-7e5e91bf9554
-- title:
--   The pulled-back equation is invertible off the section
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. The pullback of $t$ is invertible on $g^{-1}(X\setminus\sigma(\operatorname{Spec}R))\cap g^{-1}V$.
--
--   **Formalization Note.** This file uses the separately published statements `WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ`, `WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc`, `WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ` and `WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff` (imported as statements).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a3.hex_ba.Thm_WeilConjectures_HigherDirectImage_Curve_isUnit_mvInter_of_germ
import Theorems.hex_99.hex_dc.Thm_WeilConjectures_HigherDirectImage_Curve_ker_secEval_bc
import Theorems.hex_d7.hex_3a.Thm_WeilConjectures_HigherDirectImage_Curve_mem_range_of_not_isUnit_germ
import Theorems.hex_36.hex_cc.Thm_WeilConjectures_HigherDirectImage_Curve_not_mem_preimage_secCompl_iff
import Definitions.hex_0f.hex_da.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pulled-back equation is invertible off the section -/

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

theorem isUnit_mvInter_secBC (hZ : IsClosed (Set.range σ)) {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    IsUnit ((mvInterToV (g ⁻¹ᵁ secCompl σ hZ) (g ⁻¹ᵁ V)).appTop
      ((g ⁻¹ᵁ V).topIso.inv (g.app V t))) := by
  refine WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ _ _ _ fun y hyU hyV ↦ ?_
  by_contra hu
  obtain ⟨q, rfl⟩ := WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ (secBC_cY hσ hP)
    (isAffineOpen_preimage_bc hP hV) (top_le_secBC hσ hP hσV) (WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc hσ hP hV hσV ht)
    hyV hu
  refine (WeilConjectures.HigherDirectImage.Curve.not_mem_preimage_secCompl_iff hσ hP hZ _).2 ?_ hyU
  exact congrArg _ (Subsingleton.elim _ _)

include hσ hP in

theorem isUnit_mvInter_secBC' (hZ : IsClosed (Set.range σ)) {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    IsUnit ((mvInterToV (g ⁻¹ᵁ secCompl σ hZ) (g ⁻¹ᵁ V)).appTop
      ((g ∣_ V).appTop (V.topIso.inv t))) := by
  rw [appTop_restrict_topIso_inv]
  exact isUnit_mvInter_secBC hσ hP hZ hV hσV ht

end BC

end WeilConjectures.HigherDirectImage.Curve


