-- Prove2me | Definitions.hex_ad.hex_80.Def_AlgebraicGeometry_EtaleSchemeThickeningEquivalenceHeavy
-- name    : AlgebraicGeometry_EtaleSchemeThickeningEquivalenceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:08.524121+00:00
-- url     : https://prove2.me/theorems/ad805560-6566-58d4-aa35-821d5cd5585f
-- title:
--   Étale schemes over a thickening: base change is an equivalence
-- statement:
--   Let $i:S_0\to S$ be a closed immersion which is surjective (so $S_0$ and $S$ have the same underlying space). `AlgebraicGeometry.etaleScheme_thickening_equivalence i` is an equivalence between the categories of étale $S$-schemes and of étale $S_0$-schemes, given by $X\mapsto X\times_SS_0$: it is fully faithful and essentially surjective.
--
--   **Formalization Note.** Companion file: full faithfulness and essential surjectivity are separately published results imported as statements.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_77.Def_AlgebraicGeometry_Etale_EtaleDescHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale schemes over a thickening: base change is an equivalence -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

/-- Base change along a surjective closed immersion is an equivalence of categories of étale schemes. -/
def AlgebraicGeometry.etaleScheme_thickening_equivalence
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i] :
    S.Etale ≌ S0.Etale := by
  let F := smallEtaleBaseChange i
  let hFullyFaithful := AlgebraicGeometry.Etale.fullyFaithful_pullback_thickening i
  letI essentialSurjectivity : F.EssSurj := {
    mem_essImage := fun Y => by
      obtain ⟨X, e⟩ := AlgebraicGeometry.Etale.liftObject_thickening i Y
      exact ⟨X, ⟨e⟩⟩ }
  letI equivalenceClass : F.IsEquivalence := {
    faithful := hFullyFaithful.faithful
    full := hFullyFaithful.full
    essSurj := essentialSurjectivity }
  exact F.asEquivalence


