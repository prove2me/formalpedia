-- Prove2me | Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum
-- name    : WeilConjectures_Etale_TraceFlatCompositionSum
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:52.469972+00:00
-- url     : https://prove2.me/theorems/accf4b44-f9cd-53e0-adb4-ba87f1f5cf89
-- title:
--   Fibre points of a composite
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$ and $s:\operatorname{Spec}K\to Z$, `fibPtCompEquiv f g s` identifies pairs (fibre point $t$ of $g$ over $s$, fibre point of $f$ over $t$) with fibre points of $g\circ f$ over $s$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre points of a composite -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Z)

/-- Fibre points of a composite as pairs of fibre points of the factors. -/
def fibPtCompEquiv :
    (Σ t : FibPt g s, FibPt f t.val) ≃ FibPt (f ≫ g) s where
  toFun a := ⟨a.2.val, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ g) a.2.property).trans a.1.property)⟩
  invFun t := ⟨⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩, ⟨t.val, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨r, hr⟩, ⟨t, ht⟩⟩
    change t ≫ f = r at ht
    subst r
    rfl
  right_inv t := Subtype.ext rfl

variable [IsAlgClosed K] [IsFinite f] [IsFinite g] (F : SmallEtaleAbelianSheaf Z)

end WeilConjectures.Etale.TraceFlat


