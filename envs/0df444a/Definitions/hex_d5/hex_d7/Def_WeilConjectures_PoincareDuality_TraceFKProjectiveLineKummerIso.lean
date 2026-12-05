-- Prove2me | Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:49.1073+00:00
-- url     : https://prove2.me/theorems/d5d79b48-c633-56fe-a561-d0e351efff8a
-- title:
--   The Kummer map on stalks: setup
-- statement:
--   Preliminaries for the Kummer map on stalks.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric
import Definitions.hex_cc.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerGerm
import Definitions.hex_2e.hex_f7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer map on stalks: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

open GrothendieckTopology

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem bijective_signed_generator (m : ℕ) [NeZero m]
    {B : Type*} [AddCommGroup B] (e : B ≃+ ZMod m)
    (f : ULift.{1} (ZMod m) →+ B) (h : e (f ⟨1⟩) = -1) :
    Function.Bijective f := by
  have he : ∀ x : ULift.{1} (ZMod m), e (f x) = -x.down := by
    rintro ⟨x⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have hk : (⟨(k : ZMod m)⟩ : ULift.{1} (ZMod m)) = k • ⟨1⟩ := by
      apply ULift.ext
      exact (zsmul_one k).symm
    calc
      e (f ⟨(k : ZMod m)⟩) = k • e (f ⟨1⟩) := by rw [hk, map_zsmul, map_zsmul]
      _ = -(k : ZMod m) := by rw [h, zsmul_neg, zsmul_one]
  exact ⟨fun x y hf ↦ ULift.ext x y (neg_injective ((he x).symm.trans ((congrArg e hf).trans (he y)))),
    fun y ↦ ⟨⟨-(e y)⟩, e.injective ((he _).trans (neg_neg _))⟩⟩

end WeilConjectures.PoincareDuality.TraceFK


