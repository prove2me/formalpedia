-- Prove2me | Definitions.hex_2a.hex_8f.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy2
-- name    : WeilConjectures_PoincareDuality_FiniteEtalePushHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:42.216133+00:00
-- url     : https://prove2.me/theorems/2a8f716e-0829-56e3-8666-ea27f9485dea
-- title:
--   Extension by zero and finite pushforward commute
-- statement:
--   `phiIso`: $j_!\circ f'_*\cong f_*\circ j''_!$ for a finite $f$ and an open $j$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_eb.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero and finite pushforward commute -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] shriek_pfl

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

include hcov in

/-- `j_! ∘ f'_* ≅ f_* ∘ j''_!` for a finite `f`. -/
def phiIso : smallEtalePushforward (fp j f) ⋙ shriek j ≅
    shriek (jpp j f) ⋙ smallEtalePushforward f :=
  NatIso.ofComponents (fun N ↦ shriekPushforwardIso j i hcov f N)
    (fun g ↦ shriekPushforwardMap_natural j f g)

end Natural

section Cup

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

end Cup

section Open

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Open

section Step1

variable (ℓ : ℕ) [Fact ℓ.Prime] {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i]
  (f : X'' ⟶ X) [IsFinite f] [Etale (pullback.fst (jCompl i) f)]
  [IsFinite (pullback.fst (jCompl i) f)]
  (e : shriek (pullback.fst (jCompl i) f) ≅ smallEtalePushforward (pullback.fst (jCompl i) f))

end Step1

end WeilConjectures.PoincareDuality.FinPush


