-- Prove2me | Definitions.hex_dc.hex_73.Def_WeilConjectures_PoincareDuality_FundSuccElemFibBC
-- name    : WeilConjectures_PoincareDuality_FundSuccElemFibBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:37:02.191019+00:00
-- url     : https://prove2.me/theorems/dc73f13f-1ff4-5b9a-aaee-bd77f4c82b9b
-- title:
--   Base change of an elementary fibration
-- statement:
--   For an elementary fibration $D$ over $B$ and a $B$-algebra $C$, `D.bc C` is the base-changed elementary fibration over $C$, with `bcπ` finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.ElemFib

open WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

namespace ElemFibData

variable {B : Type} [CommRing B] (D : ElemFibData B) (C : Type) [CommRing C] [Algebra B C]

/-- The finite map from the base change to `ℙ¹_C`. -/
def bcπ : pullback D.f (Spec.map (CommRingCat.ofHom (algebraMap B C))) ⟶ P1 C :=
  (P1.isPullback_bcMap B C).lift (pullback.fst _ _ ≫ D.π) (pullback.snd _ _) (by
    rw [Category.assoc, D.fac, pullback.condition])

lemma bcπ_bcMap : D.bcπ C ≫ P1.bcMap B C = pullback.fst _ _ ≫ D.π :=
  (P1.isPullback_bcMap B C).lift_fst _ _ _

lemma bcπ_π : D.bcπ C ≫ P1.π C = pullback.snd _ _ :=
  (P1.isPullback_bcMap B C).lift_snd _ _ _

lemma isPullback_bcπ :
    IsPullback (pullback.fst D.f (Spec.map (CommRingCat.ofHom (algebraMap B C)))) (D.bcπ C) D.π
      (P1.bcMap B C) := by
  refine IsPullback.of_bot ?_ (D.bcπ_bcMap C).symm (P1.isPullback_bcMap B C)
  rw [bcπ_π, D.fac]
  exact IsPullback.of_hasPullback D.f _

/-- `D.bcπ C` is finite. Registered as an instance. -/
instance isFinite_bcπ : IsFinite (D.bcπ C) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (D.isPullback_bcπ C) D.isFinite_π

/-- The base change of the elementary fibration `D` to `C`. -/
def bc : ElemFibData C where
  X := pullback D.f (Spec.map (CommRingCat.ofHom (algebraMap B C)))
  f := pullback.snd _ _
  π := D.bcπ C
  fac := D.bcπ_π C

end ElemFibData

end WeilConjectures.P1Proper.ElemFib


