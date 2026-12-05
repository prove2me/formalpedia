-- Prove2me | Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:08.85417+00:00
-- url     : https://prove2.me/theorems/d2c29b4a-eb49-5002-a5ed-c9cecb4bf840
-- title:
--   Pushforward along a surjective closed immersion
-- statement:
--   For a surjective closed immersion $r:Z\to X$, the unit $G\to r_*r^*G$ is an isomorphism (`isIso_unit_of_surjective`, `unitIsoOfSurjective`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_64.hex_f2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a surjective closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem isIso_unit_of_surjective {Z X : Scheme.{u}} (r : Z ⟶ X) [IsClosedImmersion r]
    (hr : Function.Surjective r) (G : SmallEtaleAbelianSheaf X) :
    IsIso ((smallEtalePullbackPushforwardAdjunction r).unit.app G) := by
  have hS := WeilConjectures.Etale.excision_shortExact r G
  have : IsEmpty (openCompl r).toScheme := ⟨fun x ↦ by
    have hx : (jCompl r) x ∈ (Set.range r)ᶜ := (Scheme.Opens.range_ι (openCompl r)).subset ⟨_, rfl⟩
    exact hx (hr _)⟩
  have hz : IsZero (excisionComplex r G).X₁ :=
    Functor.map_isZero (shriek (jCompl r)) (isZero_of_isEmpty _)
  exact (hS.isIso_g_iff).mpr hz

/-- `G ≅ r_* r^* G` for a surjective closed immersion `r`. -/
def unitIsoOfSurjective {Z X : Scheme.{u}} (r : Z ⟶ X) [IsClosedImmersion r]
    (hr : Function.Surjective r) (G : SmallEtaleAbelianSheaf X) :
    G ≅ (smallEtalePushforward r).obj ((smallEtalePullback r).obj G) :=
  have := isIso_unit_of_surjective r hr G
  asIso ((smallEtalePullbackPushforwardAdjunction r).unit.app G)

end WeilConjectures.TraceFormula.Finiteness


