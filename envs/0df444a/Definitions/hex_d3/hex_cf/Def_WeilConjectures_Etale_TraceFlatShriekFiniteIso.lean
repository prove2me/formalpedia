-- Prove2me | Definitions.hex_d3.hex_cf.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIso
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:35.681174+00:00
-- url     : https://prove2.me/theorems/d3cf0cfd-e19e-5bdf-8fef-9571890eddf9
-- title:
--   Two diagram lemmas for matrix entries
-- statement:
--   Private lemmas: a morphism whose composite with an isomorphism factors through two isomorphisms is an isomorphism; one factoring through a zero morphism is zero.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc
import Definitions.hex_2f.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekStalkSpanning

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two diagram lemmas for matrix entries -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

private lemma isIso_entry_of_comp {D : Type*} [Category D] {A B C E : D}
    (m : A ⟶ B) (ρ : B ≅ C) (y : A ⟶ E) (z : E ⟶ C)
    (h : m ≫ ρ.hom = y ≫ z) (hy : IsIso y) (hz : IsIso z) : IsIso m := by
  have hm : IsIso (m ≫ ρ.hom) := h.symm ▸ IsIso.comp_isIso' hy hz
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ ρ.isIso_hom hm

private lemma entry_eq_zero {D : Type*} [Category D] [HasZeroMorphisms D]
    {A B C E : D} (m : A ⟶ B) (ρ : B ≅ C) (y : A ⟶ E) (z : E ⟶ C)
    (h : m ≫ ρ.hom = y ≫ z) (hz : z = 0) : m = 0 := by
  apply (cancel_mono ρ.hom).mp
  simpa only [hz, comp_zero, zero_comp] using h

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)
  (G : SmallEtaleAbelianSheaf V)


end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

end WeilConjectures.Etale.TraceFlat


