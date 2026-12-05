-- Prove2me | Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent
-- name    : WeilConjectures_P1Proper_LimitDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:51.741517+00:00
-- url     : https://prove2.me/theorems/d420cd87-1354-5e12-84be-c72926772d24
-- title:
--   Base change towers
-- statement:
--   Pullbacks along a composite $c=a\circ b$ form a cartesian square over $b$, and $\operatorname{Spec}$ of a tower of algebra maps is the composite.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change towers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

lemma isPullback_pullback_tower {Y S S' S'' : Scheme.{u}} (f : Y ⟶ S) (a : S' ⟶ S)
    (b : S'' ⟶ S') (c : S'' ⟶ S) (hc : c = b ≫ a) :
    IsPullback (pullback.lift (pullback.fst f c) (pullback.snd f c ≫ b)
        (by rw [pullback.condition, hc, Category.assoc]))
      (pullback.snd f c) (pullback.snd f a) b := by
  subst hc
  exact IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback f (b ≫ a))
    (by rw [pullback.lift_snd]) (IsPullback.of_hasPullback f a)

lemma specMap_algebraMap_tower {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap S T)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  rw [specMap_comp_specMap, ← IsScalarTower.algebraMap_eq]

end WeilConjectures.P1Proper.LimitDescent


