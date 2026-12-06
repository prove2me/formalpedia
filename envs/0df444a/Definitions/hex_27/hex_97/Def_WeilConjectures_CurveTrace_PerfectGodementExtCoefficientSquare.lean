-- Prove2me | Definitions.hex_27.hex_97.Def_WeilConjectures_CurveTrace_PerfectGodementExtCoefficientSquare
-- name    : WeilConjectures_CurveTrace_PerfectGodementExtCoefficientSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T16:20:15.277688+00:00
-- url     : https://prove2.me/theorems/279700a2-c64a-5046-8a16-eab7babd4a73
-- title:
--   The Godement-to-Ext comparison and coefficient maps, up to homotopy
-- statement:
--   Let $X$ be a scheme and $a:A\to B$ a morphism of abelian sheaves on the small étale site of $X$.
--
--   - `injectiveHomCoefficient`: the map $\mathrm{Hom}(\mathbb Z_X, I^\bullet(A))\to\mathrm{Hom}(\mathbb Z_X, I^\bullet(B))$ given by postcomposition with the map of injective resolutions induced by $a$;
--   - `extComparison_coefficient_homotopy`: a homotopy between the map of Godement sections induced by $a$ followed by the comparison map for $B$, and the comparison map for $A$ followed by `injectiveHomCoefficient`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_f1.hex_70.Def_WeilConjectures_CurveTrace_MappedHomotopyConjugation
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_a1.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_1e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectHomSinglePostcomp
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement-to-Ext comparison and coefficient maps, up to homotopy -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable (X : Scheme.{0}) {A B : SmallEtaleAbelianSheaf X} (a : A ⟶ B)

/-- The map `Hom(ℤ, I^•(A)) ⟶ Hom(ℤ, I^•(B))` induced by a morphism of sheaves `a : A ⟶ B`, by postcomposition with the induced map of injective resolutions. -/
def injectiveHomCoefficient : CompactSupportModel.globalComplex A ⟶ CompactSupportModel.globalComplex B :=
  homSinglePostcomp (integralSheaf X)
    (injectiveCoefficientMap (CompactSupportModel.resolution A) (CompactSupportModel.resolution B) a)

set_option maxHeartbeats 600000 in
/-- For a morphism of sheaves `a : A ⟶ B`, a homotopy between the map of Godement sections induced by `a` followed by the comparison for `B`, and the comparison for `A` followed by the map of Hom complexes induced by `a`. -/
def extComparison_coefficient_homotopy :
    Homotopy
      ((CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (plusCoefficientMap X a)).hom ≫
        extComparisonMap X B)
      (extComparisonMap X A ≫ injectiveHomCoefficient X a) := by
  exact mappedHomotopy_conjugate
    (CompactSupportModel.sectionsFunctor (X := X))
    (plusCoefficientMap X a).hom (injectiveComparison X A) (injectiveComparison X B)
    (injectiveCoefficientMap (CompactSupportModel.resolution A) (CompactSupportModel.resolution B) a)
    (CompactSupportModel.homSingleIso (integralSheaf X) (CompactSupportModel.resolution A).cochainComplex)
    (CompactSupportModel.homSingleIso (integralSheaf X) (CompactSupportModel.resolution B).cochainComplex)
    (injectiveComparison_coefficient_homotopy X a)

end WeilConjectures.CurveTrace.Godement.Normalized


