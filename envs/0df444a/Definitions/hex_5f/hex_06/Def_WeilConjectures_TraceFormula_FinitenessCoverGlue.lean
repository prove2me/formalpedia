-- Prove2me | Definitions.hex_5f.hex_06.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlue
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:10.420198+00:00
-- url     : https://prove2.me/theorems/5f065c09-69a2-51d1-8612-acafff9d4c31
-- title:
--   Affine opens as étale objects
-- statement:
--   For a scheme $X$: `UV V` is an affine open $V$ viewed as an object of the small étale site (affine, registered as an instance), and `ιo` the inclusion of a smaller affine open, functorial (`ιo_refl`, `ιo_trans`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine opens as étale objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

/-- An affine open `V` of `X` as an étale object over `X`. -/
abbrev UV (V : X.affineOpens) : X.Etale := openObj (U := topEtale X) V.1

/-- `UV V` is affine. Registered as an instance. -/
instance instIsAffineLeftSchemeDiscretePUnitUV (V : X.affineOpens) : IsAffine (UV V).left := V.2

lemma hle {V' V : X.affineOpens} (h : V' ≤ V) : V'.1 ≤ V.1 := h

/-- Inclusion `UV V' ⟶ UV V` for `V' ≤ V`. -/
def ιo {V' V : X.affineOpens} (h : V' ≤ V) : UV V' ⟶ UV V :=
  MorphismProperty.Over.homMk (X.homOfLE (hle h)) (by
    change X.homOfLE (hle h) ≫ V.1.ι ≫ 𝟙 X = V'.1.ι ≫ 𝟙 X
    rw [Category.comp_id, Category.comp_id]
    exact X.homOfLE_ι (hle h)) trivial

lemma ιo_refl (V : X.affineOpens) : ιo (le_refl V) = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_rfl _)

lemma ιo_trans {V'' V' V : X.affineOpens} (h₁ : V'' ≤ V') (h₂ : V' ≤ V) :
    ιo (h₁.trans h₂) = ιo h₁ ≫ ιo h₂ :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_homOfLE (hle h₁) (hle h₂)).symm

end WeilConjectures.TraceFormula.Finiteness


