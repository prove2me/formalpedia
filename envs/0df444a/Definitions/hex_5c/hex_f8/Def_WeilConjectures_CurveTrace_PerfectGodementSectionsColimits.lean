-- Prove2me | Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
-- name    : WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:37.066171+00:00
-- url     : https://prove2.me/theorems/5cf83540-f64e-51ae-b3aa-c3505fe9929a
-- title:
--   Sections of Godement terms preserve finite colimits
-- statement:
--   Sections of products of skyscrapers preserve epimorphisms, homology and finite colimits; hence so do global sections of Godement steps and terms, and the global sections of the Godement complex, which is additive (instances).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of Godement terms preserve finite colimits -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- Sections of skyscraper products preserve epimorphisms. Registered as an instance. -/
instance familySections_preservesEpimorphisms (V : X.Etaleᵒᵖ) :
    (familySkyscrapers X ⋙ sectionFunctor X V).PreservesEpimorphisms where
  preserves φ _ := by
    change Epi (((familySkyscrapers X).map φ).hom.app V)
    exact familySkyscrapers_epi_app X φ V

/-- Sections of skyscraper products preserve homology. Registered as an instance. -/
instance familySections_preservesHomology (V : X.Etaleᵒᵖ) :
    (familySkyscrapers X ⋙ sectionFunctor X V).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Sections of skyscraper products preserve finite colimits. Registered as an instance. -/
instance familySections_preservesFiniteColimits (V : X.Etaleᵒᵖ) :
    PreservesFiniteColimits (familySkyscrapers X ⋙ sectionFunctor X V) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Global sections of skyscraper products preserve finite colimits. Registered as an instance. -/
instance familyGlobalSections_preservesFiniteColimits :
    PreservesFiniteColimits (familySkyscrapers X ⋙ CompactSupportModel.sectionsFunctor) := by
  exact preservesFiniteColimits_of_natIso
    (Functor.isoWhiskerLeft (familySkyscrapers X) (sectionsEvaluationIso X)).symm

/-- Global sections of Godement steps preserve finite colimits. Registered as an instance. -/
instance stepGlobalSections_preservesFiniteColimits :
    PreservesFiniteColimits (step X ⋙ CompactSupportModel.sectionsFunctor) := by
  change PreservesFiniteColimits (fibres X ⋙ (familySkyscrapers X ⋙ CompactSupportModel.sectionsFunctor))
  exact comp_preservesFiniteColimits _ _

/-- Global sections of Godement terms preserve finite colimits. Registered as an instance. -/
instance normalizedTermSections_preservesFiniteColimits (q : ℕ) :
    PreservesFiniteColimits (Normalized.termFunctor X q ⋙ CompactSupportModel.sectionsFunctor) := by
  change PreservesFiniteColimits (quotientIter X q ⋙ (step X ⋙ CompactSupportModel.sectionsFunctor))
  exact comp_preservesFiniteColimits _ _

/-- Global sections of the Godement complex preserve finite colimits. Registered as an instance. -/
instance normalizedNatSections_preservesFiniteColimits :
    PreservesFiniteColimits (Normalized.natSectionsFunctor X) where
  preservesFiniteColimits J _ _ :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun q => by
      change PreservesColimitsOfShape J (Normalized.termFunctor X q ⋙ CompactSupportModel.sectionsFunctor)
      infer_instance

/-- Global sections of the Godement complex are additive. Registered as an instance. -/
instance normalizedNatSections_additive : (Normalized.natSectionsFunctor X).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

end WeilConjectures.CurveTrace.Godement


