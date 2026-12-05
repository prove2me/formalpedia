-- Prove2me | Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:35.493603+00:00
-- url     : https://prove2.me/theorems/1ea4bcad-3f54-52ee-b972-d233a52e2ddd
-- title:
--   Restriction maps on cohomology along composites
-- statement:
--   For $a:Z\to Y$, $b:Y\to X$, the restriction maps on $\mathrm{Ext}^q$ compose (`res_comp_fun`), so bijectivity for two of $a$, $b$, $a\circ b$ gives it for the third (`bijective_res_iff_comp_left`, `…_right`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps on cohomology along composites -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section ResComp

variable {X Y Z : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ X) (F : SmallEtaleAbelianSheaf X) (q : ℕ)

lemma res_comp_fun :
    ⇑(GabberAffine.res a ((smallEtalePullback b).obj F) q) ∘ ⇑(GabberAffine.res b F q) =
      (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullbackComp a b).app F).hom) (add_zero q)) ∘
        ⇑(GabberAffine.res (a ≫ b) F q) :=
  funext (HigherDirectImage.Res.res_comp a b F q)

lemma bijective_res_iff_comp_left
    (ha : Function.Bijective (GabberAffine.res a ((smallEtalePullback b).obj F) q)) :
    Function.Bijective (GabberAffine.res b F q) ↔
      Function.Bijective (GabberAffine.res (a ≫ b) F q) := by
  rw [← Function.Bijective.of_comp_iff' ha, res_comp_fun,
    Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ q)]

lemma bijective_res_iff_comp_right (hb : Function.Bijective (GabberAffine.res b F q)) :
    Function.Bijective (GabberAffine.res a ((smallEtalePullback b).obj F) q) ↔
      Function.Bijective (GabberAffine.res (a ≫ b) F q) := by
  rw [← Function.Bijective.of_comp_iff _ hb, res_comp_fun,
    Function.Bijective.of_comp_iff' (CohPb.ext_postcomp_bijective _ q)]

end ResComp

section Geom

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

end Geom

section Iso

open ProLim CohPb

variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))

end Iso

end WeilConjectures.TraceFormula.Finiteness


