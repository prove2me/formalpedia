-- Prove2me | Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:55.958177+00:00
-- url     : https://prove2.me/theorems/145ba8a0-12c9-5767-809a-5de9a6da2acf
-- title:
--   The group complex of a sheaf with an action
-- statement:
--   - `natSectionsFunctor X`: global sections of the Godement resolution; `natAction`: the induced action of $G$; its terms are killed by $n$ when $F$ is.
--   - `groupComplexNat`, `groupComplex`: these sections as a complex of $\mathbb Z/n[G]$-modules; `forgetGroupIso`: forgetting the action gives the global sections complex; `groupDerivedIso`: it computes $R\Gamma(X,F)$.
--   - If the stalks of $F$ are injective $\mathbb Z/n[G]$-modules, so are the terms of the group complex.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The group complex of a sheaf with an action -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- Global sections of the Godement resolution as a functor. -/
def natSectionsFunctor : SmallEtaleAbelianSheaf X ⥤ CochainComplex Ab.{1} ℕ :=
  complexFunctor X ⋙ CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℕ)

variable (F : SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

/-- The induced action on global sections of the Godement resolution. -/
def natAction : G →* End ((natSectionsFunctor X).obj F) :=
  ((natSectionsFunctor X).mapEnd F).comp ρ

include hF in
theorem natTermKilled (q : ℕ) : n • 𝟙 (((natSectionsFunctor X).obj F).X q) = 0 :=
  TorsionActions.throughKilled (termFunctor X q ⋙ CompactSupportModel.sectionsFunctor) n F hF

/-- The group complex indexed by natural numbers. -/
def groupComplexNat : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℕ :=
  TorsionActions.liftComplex n ((natSectionsFunctor X).obj F)
    (natTermKilled X F n hF) (natAction X F ρ)

/-- The group complex of group-ring modules computing cohomology. -/
def groupComplex : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ :=
  (groupComplexNat X F n hF ρ).extend ComplexShape.embeddingUpNat

/-- The group complex without the action is the global sections complex. -/
def forgetGroupIso :
    (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (groupComplex X F n hF ρ)) ≅ sections X F :=
  mapExtendIso _ (groupComplexNat X F n hF ρ) ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}).mapIso
      (TorsionActions.forgetLiftComplexIso n ((natSectionsFunctor X).obj F)
        (natTermKilled X F n hF) (natAction X F ρ)) ≪≫
    (mapExtendIso CompactSupportModel.sectionsFunctor (complex X F)).symm

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Derived global sections as the group complex. -/
def groupDerivedIso :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus F))) ≅
        DerivedCategory.Q.obj
          (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (groupComplex X F n hF ρ)) :=
  derivedGlobalSectionsIso X F ≪≫ DerivedCategory.Q.mapIso (forgetGroupIso X F n hF ρ).symm

variable [Finite (MonoidAlgebra (ZMod n) G)]

theorem groupNat_injective (q : ℕ)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective ((groupComplexNat X F n hF ρ).X q) := by
  change Injective (TorsionActions.throughModule
    ((quotientIter X q ⋙ step X) ⋙ CompactSupportModel.sectionsFunctor) n F hF ρ)
  let e := Functor.associator (quotientIter X q) (step X) CompactSupportModel.sectionsFunctor ≪≫
    Functor.isoWhiskerLeft (quotientIter X q)
      (Functor.isoWhiskerLeft (step X) (sectionsEvaluationIso X))
  exact Injective.of_iso (TorsionActions.throughIso _ _ n F hF ρ e).symm
    (iteratedStep_section_injective X n F hF ρ q _ hi)

theorem group_injective (q : ℤ)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective ((groupComplex X F n hF ρ).X q) := by
  let (j : ℕ) : Injective ((groupComplexNat X F n hF ρ).X j) :=
    groupNat_injective X F n hF ρ j hi
  exact inferInstanceAs (Injective (((groupComplexNat X F n hF ρ).extend
    ComplexShape.embeddingUpNat).X q))

end WeilConjectures.CurveTrace.Godement.Normalized


