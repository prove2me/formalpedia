-- Prove2me | Definitions.hex_48.hex_de.Def_WeilConjectures_TraceFormula_FinitenessStratCoprod
-- name    : WeilConjectures_TraceFormula_FinitenessStratCoprod
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:03.581101+00:00
-- url     : https://prove2.me/theorems/48de8766-360e-5d6e-88b5-17c7d0b9daf9
-- title:
--   Properties local on the source pass to the map out of a disjoint union
-- statement:
--   For a property $P$ of morphisms of schemes that is local on the source (Zariski) and $f:X\to S$, $g:Y\to S$ both satisfying $P$, the induced morphism $X\sqcup Y\to S$ satisfies $P$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Properties local on the source pass to the map out of a disjoint union -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

variable {X Y S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in

theorem coprodDesc_of_isZariskiLocalAtSource (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) (hg : P g) :
    P (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (coprodOpenCover.{_, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · simpa [coprodOpenCover] using hf
  · simpa [coprodOpenCover] using hg

end WeilConjectures.TraceFormula.Finiteness


