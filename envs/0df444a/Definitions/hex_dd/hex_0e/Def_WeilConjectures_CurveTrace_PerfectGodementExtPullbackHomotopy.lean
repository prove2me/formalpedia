-- Prove2me | Definitions.hex_dd.hex_0e.Def_WeilConjectures_CurveTrace_PerfectGodementExtPullbackHomotopy
-- name    : WeilConjectures_CurveTrace_PerfectGodementExtPullbackHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T16:20:28.958765+00:00
-- url     : https://prove2.me/theorems/dd0e807d-39fb-510d-9cc8-9a40e06fa9d3
-- title:
--   The Godement-to-Ext comparison and pullback along an isomorphism, up to homotopy
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $A$ an abelian sheaf on the small étale site of $Y$. The two ways of going from the Godement sections of $A$ to the complex $\mathrm{Hom}(\mathbb Z_X, I^\bullet(f^*A))$ are homotopic: the strict pullback of Godement sections followed by the comparison map for $f^*A$, and the comparison map for $A$ followed by the pullback of Hom complexes into injective resolutions. The bundle records an explicit homotopy.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_f1.hex_70.Def_WeilConjectures_CurveTrace_MappedHomotopyConjugation
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_5a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement-to-Ext comparison and pullback along an isomorphism, up to homotopy -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

set_option maxHeartbeats 600000 in
/-- For an isomorphism `f : X ⟶ Y`, a homotopy between the strict pullback of Godement sections followed by the comparison for `f^*A`, and the comparison for `A` followed by the pullback of Hom complexes into injective resolutions. -/
def extComparison_pullback_homotopy :
    Homotopy
      ((strictSectionsPullback f A).hom ≫
        Normalized.extComparisonMap X ((smallEtalePullback f).obj A))
      (Normalized.extComparisonMap Y A ≫ injectiveHomPullback f A) := by
  exact homotopy_conjugate (strictSectionsPullback f A).hom
    (((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Normalized.injectiveComparison Y A))
    (((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (Normalized.injectiveComparison X ((smallEtalePullback f).obj A)))
    (injectiveSectionsPullback f A)
    (CompactSupportModel.homSingleIso (integralSheaf Y) (CompactSupportModel.resolution A).cochainComplex)
    (CompactSupportModel.homSingleIso (integralSheaf X)
      (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex)
    (injectiveComparison_sections_pullback_homotopy f A)

end WeilConjectures.CurveTrace.Godement


