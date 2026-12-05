-- Prove2me | Definitions.hex_26.hex_4f.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy1
-- name    : WeilConjectures_PoincareDuality_FiniteEtalePushHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:56.734147+00:00
-- url     : https://prove2.me/theorems/264f73ea-92bb-5e63-a468-fc0424ecdf95
-- title:
--   Ext groups and finite étale pushforward
-- statement:
--   `extPushEquiv`: $\mathrm{Ext}^s_U(\pi_*F,\mathbb Q_\ell/\mathbb Z_\ell)\cong\mathrm{Ext}^s_{U'}(F,\mathbb Q_\ell/\mathbb Z_\ell)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext groups and finite étale pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] shriek_pfl

section Ext

variable (ℓ : ℕ) [Fact ℓ.Prime] {U U' : Scheme.{0}} (π : U' ⟶ U) [Etale π] [IsFinite π]

/-- The map `Ext^s(F, ℚ_ℓ/ℤ_ℓ) ⟶ Ext^s(π_* F, ℚ_ℓ/ℤ_ℓ)` given by the trace. -/
def extPushHom (e : shriek π ≅ smallEtalePushforward π) (F : SmallEtaleAbelianSheaf U') (s : ℕ) :
    Ext F (qSh ℓ U') s →+ Ext ((smallEtalePushforward π).obj F) (qSh ℓ U) s :=
  (extAdj (pushAdj π e) F (qSh ℓ U) s).comp
    ((Ext.mk₀ (restrQIso ℓ π).symm.hom).postcomp _ (add_zero s))

lemma extPushHom_bijective (e : shriek π ≅ smallEtalePushforward π)
    (F : SmallEtaleAbelianSheaf U') (s : ℕ) : Function.Bijective (extPushHom ℓ π e F s) :=
  (extAdj_bijective (pushAdj π e) F (qSh ℓ U) s).comp
    (postcomp_iso_bijective U' (restrQIso ℓ π).symm s)

/-- `Ext^s(π_* F, ℚ_ℓ/ℤ_ℓ) ≅ Ext^s(F, ℚ_ℓ/ℤ_ℓ)` for finite étale `π`. -/
def extPushEquiv (e : shriek π ≅ smallEtalePushforward π) (F : SmallEtaleAbelianSheaf U') (s : ℕ) :
    Ext ((smallEtalePushforward π).obj F) (qSh ℓ U) s ≃+ Ext F (qSh ℓ U') s :=
  (AddEquiv.ofBijective _ (extPushHom_bijective ℓ π e F s)).symm

end Ext

section Natural

open TraceFormula.Finiteness

variable {U Z X X'' : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  [IsEmpty ↑(pullback j i)] (hcov : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range i)
  (f : X'' ⟶ X) [IsFinite f]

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


