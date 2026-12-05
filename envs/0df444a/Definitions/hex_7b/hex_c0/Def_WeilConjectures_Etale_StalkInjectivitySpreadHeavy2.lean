-- Prove2me | Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
-- name    : WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:02.856036+00:00
-- url     : https://prove2.me/theorems/7bc06c62-0451-5e72-a3f6-25510954e545
-- title:
--   Pointwise injectivity spreads to an open neighbourhood along specializations
-- statement:
--   Let $G$ be constructible torsion and $\varphi:G\to H$ injective on the stalks over $x$. There is an open $O\ni x$ such that $\varphi$ is injective on the stalks over every $y\in O$ with $x\rightsquigarrow y$ (`injOver_spread`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e4.hex_b1.Thm_WeilConjectures_Etale_Embed_exists_locData
import Theorems.hex_15.hex_ec.Thm_WeilConjectures_Etale_Embed_injOver_of_specializes
import Definitions.hex_d3.hex_41.Def_WeilConjectures_Etale_StalkInjectivitySpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pointwise injectivity spreads to an open neighbourhood along specializations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W : Scheme.{u}}

theorem injOver_spread {X : Scheme.{u}} {G H : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) (φ : G ⟶ H) {x : X} (h : InjOver φ x) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → InjOver φ y := by
  obtain ⟨O, hO, hxO, hdata⟩ := exists_locData hG x
  refine ⟨O, hO, hxO, fun y hyO hxy ↦ ?_⟩
  obtain ⟨W, q, w₁, w₂, E, e, -, hw₁, hw₂, h12, hlift⟩ := hdata y hyO hxy
  have h1 : InjOver ((smallEtalePullback q).map φ) w₁ := injOver_pullback q φ (hw₁ ▸ h)
  have h2 := injOver_of_specializes e _ h12 h1
  intro Ω _ _ s hs
  obtain ⟨l, rfl, hl⟩ := hlift Ω s hs
  rw [mono_map_iff_of_iso (sheafFiberPullbackIso q l)]
  exact h2 Ω l hl

end WeilConjectures.Etale.Embed


