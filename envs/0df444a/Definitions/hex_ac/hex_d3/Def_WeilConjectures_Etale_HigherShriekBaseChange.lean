-- Prove2me | Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
-- name    : WeilConjectures_Etale_HigherShriekBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:41.582287+00:00
-- url     : https://prove2.me/theorems/acd33e5b-515b-578e-b4e0-13d2f048a80b
-- title:
--   Base change map for $R^q(j,p)_!$ on sheaves
-- statement:
--   For cartesian squares $(u,j',j,i)$ over an open immersion $j$ and $(i,p',p,v)$, `higherShriekBaseChange q` is the map $v^*R^q(j,p)_!\to R^q(j',p')_!u^*$: the base change map of $R^qp_*$ at $j_!$, followed by $R^qp'_*$ of the base change isomorphism $i^*j_!\cong j'_!u^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2, p. 221; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change map for $R^q(j,p)_!$ on sheaves -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

/-- The base change map `v^* R^q(j, p)_! ⟶ R^q(j', p')_! u^*`: base change of `R^q p_*` at `j_!`, then the base change isomorphism of `j_!`. -/
def higherShriekBaseChange (q : ℕ) :
    RfShriek.higher j p q ⋙ smallEtalePullback v ⟶
      smallEtalePullback u ⋙ RfShriek.higher j' p' q :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (shriek j) (higherDirectImageBaseChangeNat hP q) ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (shriekCartesianIso j i u j' hJ).hom (higherDirectImage p' q) ≫
          (Functor.associator _ _ _).hom

end WeilConjectures.Etale


