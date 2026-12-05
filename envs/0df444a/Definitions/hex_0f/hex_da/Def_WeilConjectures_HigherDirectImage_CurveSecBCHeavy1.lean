-- Prove2me | Definitions.hex_0f.hex_da.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveSecBCHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:32.226254+00:00
-- url     : https://prove2.me/theorems/0fda8208-74fa-5129-bfd8-c64b06ea42e0
-- title:
--   Sections over the base change
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. $g^{-1}V$ is affine, and every section of $g^{-1}V$ is $c_Y^*(l)+t'm$ with $l\in L$ and $t'$ the pullback of $t$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_3a.hex_c8.Thm_WeilConjectures_HigherDirectImage_Curve_mem_closure_pullback_sections
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over the base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

include hP in

lemma isAffineOpen_preimage_bc {V : X.Opens} (hV : IsAffineOpen V) : IsAffineOpen (g ⁻¹ᵁ V) := by
  have h := (WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections hP hV (isAffineOpen_top (Spec (.of L)))).1
  simpa using h

include hσ hP in

lemma exists_decomp_bc {V : X.Opens} (hV : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)}
    (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) (W : Y.Opens)
    (hW : g ⁻¹ᵁ V ⊓ cY ⁻¹ᵁ ⊤ = W) (hWle : W ≤ g ⁻¹ᵁ V) (s : Γ(Y, W)) :
    ∃ (l : L) (m : Γ(Y, W)), s = secPull cY W l + g.appLE V W hWle t * m := by
  subst hW
  have hs := (WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections hP hV (isAffineOpen_top (Spec (.of L)))).2 s
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    have hmem : a - secPull c V (secEval σ V hσV a) ∈ RingHom.ker (secEval σ V hσV) := by
      rw [RingHom.mem_ker, map_sub, secEval_secPull hσ, sub_self]
    rw [ht, Ideal.mem_span_singleton'] at hmem
    obtain ⟨d, hd⟩ := hmem
    have ha : a = secPull c V (secEval σ V hσV a) + d * t := by rw [hd]; ring
    have hb : cY.appLE ⊤ (g ⁻¹ᵁ V ⊓ cY ⁻¹ᵁ ⊤) inf_le_right b =
        secPull cY _ ((Scheme.ΓSpecIso (.of L)).hom b) := by
      change _ = cY.appLE ⊤ _ le_top ((Scheme.ΓSpecIso _).inv ((Scheme.ΓSpecIso _).hom b))
      rw [ΓSpecIso_inv_hom_apply']
    refine ⟨baseMap ρ (secEval σ V hσV a) * (Scheme.ΓSpecIso (.of L)).hom b,
      g.appLE V _ hWle d * secPull cY _ ((Scheme.ΓSpecIso (.of L)).hom b), ?_⟩
    have hga : g.appLE V (g ⁻¹ᵁ V ⊓ cY ⁻¹ᵁ ⊤) inf_le_left a =
        secPull cY _ (baseMap ρ (secEval σ V hσV a)) +
          g.appLE V _ hWle d * g.appLE V _ hWle t := by
      conv_lhs => rw [ha]
      rw [map_add, map_mul, appLE_secPull hP]
    rw [hb, hga, map_mul]
    ring
  | zero => exact ⟨0, 0, by rw [map_zero, mul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l₁, m₁, h₁⟩ := hx
    obtain ⟨l₂, m₂, h₂⟩ := hy
    exact ⟨l₁ + l₂, m₁ + m₂, by rw [h₁, h₂, map_add, mul_add]; ring⟩

end BC

end WeilConjectures.HigherDirectImage.Curve


