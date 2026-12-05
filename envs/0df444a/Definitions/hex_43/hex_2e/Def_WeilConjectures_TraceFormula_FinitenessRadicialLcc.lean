-- Prove2me | Definitions.hex_43.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessRadicialLcc
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialLcc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:54.661918+00:00
-- url     : https://prove2.me/theorems/432ee820-9450-57f6-bf87-50abc171d616
-- title:
--   Étale-local lifting and constant sheaves
-- statement:
--   - `EtaleLocalLiftHyp h`: every étale $U'\to V'$ is, around each point, dominated by the base change of an étale $U\to V$.
--   - `constSh X M`: the constant sheaf $M$.
--   - `isoConstOfPullback`, `isoConstPullbackFst`: transport of isomorphisms with constant sheaves along $h$ and along base changes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f4.hex_0a.Def_WeilConjectures_HigherDirectImage_CurveRadInt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale-local lifting and constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Étale maps to `V'` are étale-locally base changes of étale maps to `V`. -/
def EtaleLocalLiftHyp {V' V : Scheme.{u}} (h : V' ⟶ V) : Prop :=
  ∀ ⦃U' : Scheme.{u}⦄ (f' : U' ⟶ V'), Etale f' → ∀ u' : U',
    ∃ (U : Scheme.{u}) (f : U ⟶ V) (_ : Etale f) (φ : pullback f h ⟶ U'),
      φ ≫ f' = pullback.snd f h ∧ u' ∈ Set.range φ

/-- The constant abelian sheaf with value `M` on the small étale site. -/
abbrev constSh (X : Scheme.{u}) (M : Ab.{u + 1}) : SmallEtaleAbelianSheaf X :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M

section Descent

variable {V' V : Scheme.{u}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

/-- An isomorphism `h^* G ≅ M` gives `G ≅ M` when the unit of `h^* ⊣ h_*` is an isomorphism. -/
def isoConstOfPullback (G : SmallEtaleAbelianSheaf V) (M : Ab.{u + 1})
    (e : (smallEtalePullback h).obj G ≅ constSh V' M) : G ≅ constSh V M :=
  asIso ((smallEtalePullbackPushforwardAdjunction h).unit.app G) ≪≫
    (smallEtalePushforward h).mapIso (e ≪≫ ((smallEtalePullbackConstantIso h).app M).symm) ≪≫
    (asIso ((smallEtalePullbackPushforwardAdjunction h).unit.app (constSh V M))).symm

omit [IsIntegralHom h] [UniversallyInjective h] [Surjective h] in

/-- Transport of a trivialization of `G` to the base change along `f`. -/
def isoConstPullbackFst {U U' : Scheme.{u}} (f : U ⟶ V) (f' : U' ⟶ V')
    (φ : pullback f h ⟶ U') (hφ : φ ≫ f' = pullback.snd f h) (G : SmallEtaleAbelianSheaf V)
    (M : Ab.{u + 1}) (e : (smallEtalePullback f').obj ((smallEtalePullback h).obj G) ≅ constSh U' M) :
    (smallEtalePullback (pullback.fst f h)).obj ((smallEtalePullback f).obj G) ≅
      constSh (pullback f h) M :=
  ((smallEtalePullbackComp (pullback.fst f h) f).app G).symm ≪≫
    eqToIso (congrArg (fun k ↦ (smallEtalePullback k).obj G)
      (show pullback.fst f h ≫ f = (φ ≫ f') ≫ h by rw [pullback.condition, hφ])) ≪≫
    (smallEtalePullbackComp (φ ≫ f') h).app G ≪≫
    (smallEtalePullbackComp φ f').app ((smallEtalePullback h).obj G) ≪≫
    (smallEtalePullback φ).mapIso e ≪≫ (smallEtalePullbackConstantIso φ).app M

end Descent

end WeilConjectures.TraceFormula.Finiteness


