-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T16:24:53.32608+00:00
-- url     : https://prove2.me/submissions/115d26b6-95ef-443e-8fc8-9a01b88e00d1

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8a.hex_03.Def_WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_27.hex_97.Def_WeilConjectures_CurveTrace_PerfectGodementExtCoefficientSquare
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_1e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectHomSinglePostcomp
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_07.hex_70.Thm_WeilConjectures_CurveTrace_extResolutionCocycle_postcomp
import Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_homComplexHomologyMap_cocycle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_coefficient`

SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: the Godement resolution, functorial in the sheaf, is a resolution by acyclic sheaves, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution computes cohomology, p. 129 (PDF p. 145). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CochainComplex HomComplex Opposite

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  (A : C) {K L : CochainComplex C ℤ} (a : K ⟶ L)

theorem homSinglePostcomp_cocycle (q : ℤ)
    (x : Cocycle ((singleFunctor C 0).obj A) K q) :
    ((homSinglePostcomp A a).f q).hom x.1 = (x.postcomp a).1 := by
  apply (Cochain.fromSingleEquiv (zero_add q)).injective
  rw [cocycleFromSingle_postcompTerm]
  simp [homSinglePostcomp, CompactSupportModel.homSingleIso]
  change (Cochain.fromSingleEquiv (zero_add q))
      ((Cochain.fromSingleEquiv (zero_add q)).symm
        (Cochain.fromSingleEquiv (zero_add q) x.1 ≫ a.f q)) = _
  exact (Cochain.fromSingleEquiv (zero_add q)).apply_symm_apply _

end WeilConjectures.CurveTrace

noncomputable section
open CategoryTheory Abelian CochainComplex HomComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe w
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  (X : C) {A B : C} (R : InjectiveResolution A) (S : InjectiveResolution B) (a : A ⟶ B)

theorem injectiveCoefficient_cohomology (q : ℕ)
    (v : (HomComplex ((singleFunctor C 0).obj X) R.cochainComplex).homology (q : ℤ)) :
    S.extAddEquivCohomologyClass.symm
        (homologyAddEquiv _ _ (q : ℤ)
          (HomologicalComplex.homologyMap
            (homSinglePostcomp X (injectiveCoefficientMap R S a)) (q : ℤ) v)) =
      (R.extAddEquivCohomologyClass.symm (homologyAddEquiv _ _ (q : ℤ) v)).comp
        (Ext.mk₀ a) (add_zero q) := by
  obtain ⟨x, hx⟩ := CohomologyClass.mk_surjective (homologyAddEquiv _ _ (q : ℤ) v)
  have hv : v = (homologyAddEquiv _ _ (q : ℤ)).symm (.mk x) :=
    (homologyAddEquiv _ _ (q : ℤ)).injective (by simpa using hx.symm)
  subst v
  have h := homComplexHomologyMap_cocycle
    (homSinglePostcomp X (injectiveCoefficientMap R S a)) (q : ℤ) x
    (x.postcomp (injectiveCoefficientMap R S a))
    (homSinglePostcomp_cocycle X (injectiveCoefficientMap R S a) (q : ℤ) x)
  rw [h, AddEquiv.apply_symm_apply]
  exact (extResolutionCocycle_postcomp R S (injectiveCoefficientHom R S a) x).symm

end WeilConjectures.CurveTrace

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable (X : Scheme.{0}) {A B : SmallEtaleAbelianSheaf X} (a : A ⟶ B)

theorem injectiveHomCoefficient_cohomology (q : ℕ)
    (v : (CompactSupportModel.globalComplex A).homology (q : ℤ)) :
    CompactSupportModel.globalCohomologyEquiv B q
        (HomologicalComplex.homologyMap (injectiveHomCoefficient X a) (q : ℤ) v) =
      Sheaf.H.map a q (CompactSupportModel.globalCohomologyEquiv A q v) :=
  injectiveCoefficient_cohomology (integralSheaf X)
    (CompactSupportModel.resolution A) (CompactSupportModel.resolution B) a q v

set_option maxHeartbeats 600000 in
/-- The identification of the cohomology of Godement sections with `H^q(X, -)` is natural in the coefficient sheaf. -/
theorem _root_.solution (q : ℕ)
    (v : (sections X A).homology (q : ℤ)) :
    sectionsExtCohomologyEquiv X B q
        (HomologicalComplex.homologyMap
          (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (plusCoefficientMap X a)).hom
          (q : ℤ) v) =
      Sheaf.H.map a q (sectionsExtCohomologyEquiv X A q v) := by
  have h := (extComparison_coefficient_homotopy X a).homologyMap_eq (q : ℤ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h v
  change CompactSupportModel.globalCohomologyEquiv B q
      (HomologicalComplex.homologyMap (extComparisonMap X B) (q : ℤ)
        (HomologicalComplex.homologyMap
          (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (plusCoefficientMap X a)).hom
          (q : ℤ) v)) = _
  exact (congrArg (CompactSupportModel.globalCohomologyEquiv B q) hv).trans
    (injectiveHomCoefficient_cohomology X a q
      (HomologicalComplex.homologyMap (extComparisonMap X A) (q : ℤ) v))

end WeilConjectures.CurveTrace.Godement.Normalized
