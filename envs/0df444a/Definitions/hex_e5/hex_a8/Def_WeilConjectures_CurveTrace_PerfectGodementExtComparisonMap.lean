-- Prove2me | Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
-- name    : WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T16:11:41.372094+00:00
-- url     : https://prove2.me/theorems/e5a8086e-8c1d-5213-9e2f-0cfc8585dda8
-- title:
--   The comparison from Godement sections to the Ext complex
-- statement:
--   Let $X$ be a scheme and $A$ an abelian sheaf on the small étale site of $X$, with its chosen injective resolution $I^\bullet(A)$. The comparison map of the normalized Godement resolution of $A$ to $I^\bullet(A)$ induces, on global sections, a map from the complex of Godement sections to the complex $\mathrm{Hom}(\mathbb Z_X, I^\bullet(A))$ which computes $\mathrm{Ext}^\bullet(\mathbb Z_X, A)=H^\bullet(X,A)$.
--
--   - `extComparisonMap`: this map of complexes;
--   - `extComparisonMap_quasiIso`: it is a quasi-isomorphism (registered as an instance);
--   - `sectionsExtCohomologyEquiv`: the resulting identification of the degree $q$ cohomology of the Godement sections with $H^q(X,A)$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_5b.hex_f0.Thm_WeilConjectures_CurveTrace_Godement_Normalized_injectiveComparison_sections_quasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison from Godement sections to the Ext complex -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable (X : Scheme.{0}) (A : SmallEtaleAbelianSheaf X)

/-- The comparison from the global sections of the normalized Godement resolution of `A` to the complex `Hom(ℤ, I^•(A))` computing `Ext^•(ℤ, A)`: global sections of the comparison map to the injective resolution, followed by the identification of the Hom complex out of `ℤ` in degree `0`. -/
def extComparisonMap : sections X A ⟶ CompactSupportModel.globalComplex A :=
  (CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (injectiveComparison X A) ≫
    (CompactSupportModel.homSingleIso (integralSheaf X) (CompactSupportModel.resolution A).cochainComplex).inv

set_option maxHeartbeats 400000 in
/-- The comparison from Godement sections to the Ext complex is a quasi-isomorphism. Registered as an instance. -/
instance extComparisonMap_quasiIso : QuasiIso (extComparisonMap X A) := by
  haveI := injectiveComparison_sections_quasiIso X A
  haveI : QuasiIso
      (CompactSupportModel.homSingleIso (integralSheaf X) (CompactSupportModel.resolution A).cochainComplex).inv :=
    quasiIso_of_isIso _
  dsimp only [extComparisonMap]
  exact quasiIso_comp _ _

/-- The identification of the degree `q` cohomology of the global sections of the normalized Godement resolution of `A` with `H^q(X, A)`, through the comparison quasi-isomorphism. -/
def sectionsExtCohomologyEquiv (q : ℕ) :
    (sections X A).homology (q : ℤ) ≃+ A.H q :=
  (isoOfQuasiIsoAt (extComparisonMap X A) (q : ℤ)).addCommGroupIsoToAddEquiv.trans
    (CompactSupportModel.globalCohomologyEquiv A q)

end WeilConjectures.CurveTrace.Godement.Normalized


