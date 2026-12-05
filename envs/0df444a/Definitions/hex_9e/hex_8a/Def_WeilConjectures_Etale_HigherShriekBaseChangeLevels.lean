-- Prove2me | Definitions.hex_9e.hex_8a.Def_WeilConjectures_Etale_HigherShriekBaseChangeLevels
-- name    : WeilConjectures_Etale_HigherShriekBaseChangeLevels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:11.215876+00:00
-- url     : https://prove2.me/theorems/9e8a6ebe-8abb-5914-a68b-a7df3b2a9957
-- title:
--   Base change map for $R^q(j,p)_!$ on the constant levels
-- statement:
--   `higherShriekBaseChangeLevels q` is `higherShriekBaseChange q` on the level diagram $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, followed by $u^*\Lambda_{U,\nu}\cong\Lambda_{U',\nu}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2, p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change map for $R^q(j,p)_!$ on the constant levels -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.CurveTr (Dsh)

namespace WeilConjectures.Etale

variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

/-- The base change map `v^* R^q(j, p)_! Λ_ν ⟶ R^q(j', p')_! Λ_ν` on the constant levels. -/
def higherShriekBaseChangeLevels (q : ℕ) :
    Dsh ℓ U ⋙ RfShriek.higher j p q ⋙ smallEtalePullback v ⟶
      Dsh ℓ U' ⋙ RfShriek.higher j' p' q :=
  Functor.whiskerLeft (Dsh ℓ U) (higherShriekBaseChange j p j' p' hJ hP q) ≫
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (smallEtalePullbackConstantIso u).hom) (RfShriek.higher j' p' q)

end WeilConjectures.Etale


