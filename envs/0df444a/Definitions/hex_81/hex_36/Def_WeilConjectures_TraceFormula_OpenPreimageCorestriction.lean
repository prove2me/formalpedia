-- Prove2me | Definitions.hex_81.hex_36.Def_WeilConjectures_TraceFormula_OpenPreimageCorestriction
-- name    : WeilConjectures_TraceFormula_OpenPreimageCorestriction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:36.329886+00:00
-- url     : https://prove2.me/theorems/8136c639-d55b-45bd-ba1e-9b8421ecf4b7
-- title:
--   Corestriction of a morphism to the preimage of an open subscheme through which its composite factors
-- statement:
--   Let $\gamma:U\to T$ be quasi-compact, $r:T\to Y$, $D\subseteq Y$ an open subscheme and $t:U\to D$ an isomorphism with $\gamma\circ r=t\circ\iota_D$ (composition written left to right). Then the image of $\gamma$ lies in the open $r^{-1}(D)$, and $\gamma$ factors as a morphism $\gamma_O:U\to r^{-1}(D)$ followed by the open immersion $r^{-1}(D)\hookrightarrow T$.
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Corestriction of a morphism to the preimage of an open subscheme through which its composite factors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.ModEll.PNHc

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U T Y : Scheme.{u}} (γ : U ⟶ T) [QuasiCompact γ] (r : T ⟶ Y) (D : Y.Opens)
  (t : U ⟶ D.toScheme) [IsIso t] (hγ : γ ≫ r = t ≫ D.ι)

include hγ in
lemma range_le_preimage : Set.range γ ⊆ ((r ⁻¹ᵁ D : T.Opens) : Set T) := by
  rintro _ ⟨x, rfl⟩
  change r (γ x) ∈ D
  rw [← Scheme.Hom.comp_apply, hγ, Scheme.Hom.comp_apply]
  exact (t x).2

/-- The corestriction `U ⟶ r⁻¹(D)` of `γ`. -/
def γO : U ⟶ (r ⁻¹ᵁ D).toScheme :=
  IsOpenImmersion.lift (r ⁻¹ᵁ D).ι γ (by rw [Scheme.Opens.range_ι]; exact range_le_preimage γ r D t hγ)

@[reassoc (attr := simp)]
lemma γO_ι : γO γ r D t hγ ≫ (r ⁻¹ᵁ D).ι = γ := IsOpenImmersion.lift_fac _ _ _

end WeilConjectures.TraceFormula.ModEll.PNHc


