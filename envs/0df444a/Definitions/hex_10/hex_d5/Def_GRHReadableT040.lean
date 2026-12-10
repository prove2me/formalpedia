-- Prove2me | Definitions.hex_10.hex_d5.Def_GRHReadableT040
-- name    : GRHReadableT040
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:15:40.210565+00:00
-- url     : https://prove2.me/theorems/10d5210c-f223-507a-94aa-99d2ca5f7908
-- title:
--   Definitions bundle GRHReadableT040 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 100 declarations of that development: 38 definitions, 2 inductive types or structures, 8 instances and 52 theorems. The definitions and types are `GRHReadable.New.HasHodgeTateWeight`, `GRHReadable.New.Variety.CompatibleRootsAreLines`, `GRHReadable.New.Variety.EmbeddedInQpBar`, `GRHReadable.New.Variety.IdealFamily.pullToTests`, `GRHReadable.New.Variety.IsAcyclicOnPerfect`, `GRHReadable.New.Variety.IsDetectedAtPoints`, `GRHReadable.New.Variety.IsLine`, `GRHReadable.New.Variety.KoszulExact`, `GRHReadable.New.Variety.PadicTest.GenericRing`, `GRHReadable.New.Variety.PadicTest.genericAlg`, `GRHReadable.New.Variety.PadicTest.genericStructureMap`, `GRHReadable.New.Variety.PadicTest.genericTest`, `GRHReadable.New.Variety.PadicTest.mapGeneric`, `GRHReadable.New.Variety.PadicTest.perfectTilt`, `GRHReadable.New.Variety.PadicTest.ringFunctor`, `GRHReadable.New.Variety.PadicTest.twist`, `GRHReadable.New.Variety.PerfectAlg`, `GRHReadable.New.Variety.TimesBNat`, `GRHReadable.New.Variety.TimesBNat.fst`, `GRHReadable.New.Variety.TimesBNat.incl`, `GRHReadable.New.Variety.TimesBNat.natWithShift`, `GRHReadable.New.Variety.TimesBNat.shiftEnd`, `GRHReadable.New.Variety.TimesBNat.wangComplex`, `GRHReadable.New.Variety.TimesBNat.wangPow`, `GRHReadable.New.Variety.TimesBNat.wangSub`, `GRHReadable.New.Variety.botLocusBaseChange`, `GRHReadable.New.Variety.cellPoint`, `GRHReadable.New.Variety.compatibleRoots`, `GRHReadable.New.Variety.compatibleRoots.atOne`, `GRHReadable.New.Variety.compatibleRootsAt`, `GRHReadable.New.Variety.epsPowNNRat`, `GRHReadable.New.Variety.genericOver`, `GRHReadable.New.Variety.perfectAlgAlong`, `GRHReadable.New.Variety.projLine.basePt`, `GRHReadable.New.Variety.relFreeAbOfHom`, `GRHReadable.New.Variety.residueTest`, `GRHReadable.New.Variety.tensorCoeff`, `GRHReadable.New.Variety.testPoints`, `GRHReadable.New.Variety.underlyingSet`, `GRHReadable.New.Variety.wangRetraction`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.FilteredLimits`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.Cohomology.TorsionTheories`, `Lib.General.Algebra.CohomologyBaseChange`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.PadicComparison.Completion`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.PadicComparison.ToricTower`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.Uniformisation.LieExponential`.
--
--   **Imports.** It imports the bundles `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT028` and `GRHReadableT029` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT054`, `GRHReadableT055`, `GRHReadableT056`, `GRHReadableT057`, `GRHReadableT058` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_fb.hex_02.Def_GRHReadableT028
import Definitions.hex_a1.hex_58.Def_GRHReadableT029

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.FilteredLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.baseChangeMap_tmul _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuity of cohomology along filtered limits, via test rings and relatively affine maps

The cohomology of a set-valued functor `Y` on rings is Hⁿ(Y) = Extⁿ(ℤ[Y], F). Here ℤ[Y] is the free
abelian group functor, and h_A = Hom(A, −) is the functor represented by `A`. The question is when
Hⁿ turns a cofiltered limit of functors into a filtered colimit of groups. Cohomology is computed on
test rings, with coefficients the locally constant functions to an abelian group Λ. Test rings have
no higher cohomology, and their cohomology commutes with filtered colimits. Relatively affine maps
are maps whose pull-backs to representable functors are representable.

## Main definitions and results

* `New.Variety.ContinuousUpTo`: for a cone `c` over a cofiltered diagram `D` of set-valued functors,
  the maps colim_j Hⁿ(D j) → Hⁿ(c.pt) satisfy the first `r` conditions of
  `New.Variety.BijectiveUpTo`.
* `New.Variety.ContinuousUpTo.of_cech`: the property descends along covers, by
  `New.Variety.cech_descent_step`.
* `New.Variety.continuousUpTo_locConstCoeff`: the cohomology of test rings, with locally constant
  coefficients, commutes with filtered colimits.
* `New.Variety.Envelope.exists_natTrans_isTest_and_factors`: a functorial map θ : A → E(A) to a test
  ring through which, for A in a given family, every map to a test ring factors.
* `New.Variety.IsCohomContinuous`: continuity over X, for coefficients Λ. On a filtered inverse
  system of functors affine over X, the cohomology of the limit is the colimit of the cohomologies.
  `New.Variety.IsCohomContinuous.of_isRelAffine` passes it to functors affine over X.
* `New.Variety.IsCohomContinuous.of_hasCohomDenseImage`: continuity holds over Y if a representable
  functor h_T maps to Y by a map that is affine and has dense image.

Notions from other files:
* `New.Variety.IsTest`: A is a test ring: reduced, absolutely integrally closed, and any a, b admit
  an idempotent e with a ∣ eb and b ∣ (1 − e)a. `New.Variety.TestRing` is their category.
* `New.Variety.IsCover`: p: E → Y is a cover for F: the inclusion of the image of p in Y induces
  bijections on Ext^n(Z[−],F) for all n.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.
* `New.Variety.BijectiveUpTo`: for maps f_n : A_n → B_n, the first r of the conditions f₀
  injective, f₀ surjective, f₁ injective, f₁ surjective, and so on.

## Relation to the literature

Known result: Descent of torsion étale cohomology along v-covers, with excision, transfer and
limits. Here cohomology is defined as Ext of presheaves on test rings. The local rings of a test
ring are valuation rings of algebraically closed fields. Descent, excision, transfer and limits are
proved from this definition, while equality with étale cohomology is neither proved nor used.
Source: Scholze, Berkovich Motives, arXiv 2412.03382 (2024), Thm 4.1 and Lemmas 4.7, 4.8 (descent
and limits from finitary functors on test rings); Bhatt, Mathew, The arc-topology, Duke Math. J. 170
(2021), Prop 5.2, Thm 5.4; Stacks project, Tag 09YQ; Scholze, Étale cohomology of diamonds,
7.15-7.16.

See also `Lib.Cohomology.ProperBaseChange.Theorem`.
-/

noncomputable section

/-!
## A functorial test-ring envelope

There are too many test rings to take the product of all of them, so the maps from a given ring to
test rings are cut down to a small family.

* `New.Variety.Envelope.IsSolution`, `New.Variety.Envelope.IsSolutionClosed`: a list of equations,
  and the injective ring maps whose image holds a solution of each solvable equation with
  coefficients in the image.
* `New.Variety.Envelope.exists_isSolutionClosed`: every map B → V factors through such a subring of
  V, which is a quotient of one polynomial ring over B (its variables
  `New.Variety.Envelope.SolutionName` name solutions).
* `New.Variety.Envelope.IsSolutionClosed.isTest`: such a subring of a test ring is a test ring.
-/

/-!
## Relatively affine maps, zero loci and unit loci

Relative representability for functors from rings to sets (`New.Variety.PointFunctor`):
`New.Variety.IsRelAffine p` says that the pull-back of `p` along each point `reprBy A ⟶ Y` is
representable. This is the analogue of an affine morphism.

* It is stable under pull-back and composition (`New.Variety.IsRelAffine.baseChange`,
  `New.Variety.IsRelAffine.comp`).
* `New.Variety.unitPoints_le_range_reprMap`: for a localisation `L` of `R` at `M`, the unit locus of
  `M` lies in the image of `reprBy L`.
* `New.Variety.isRelAffine_zeroPoints`: the inclusion of a zero locus is relatively representable.
-/

/-!
## Continuity of cohomology from an affine atlas

* `New.Variety.IsCohomContinuous.isFilteredColimit_antitoneFamily`,
  `New.Variety.IsCohomContinuous.isFilteredColimit_adjoin`: the two forms used later, for a
  decreasing family of subfunctors and for base change to the finitely generated subalgebras of an
  algebra.
-/

section ContinuityAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.IsLimit _root_.CategoryTheory.Limits.colimit _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.essImage _root_.CategoryTheory.Over _root_.CategoryTheory.Comma _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Subalgebra _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.CostructuredArrow.CreatesConnected _root_.Types _root_.CategoryTheory.Types _root_.CategoryTheory.Limits.Types _root_.CategoryTheory.Limits.Types.FilteredColimit _root_.Preorder

namespace New.Variety

variable {X Y W : PointFunctor} (s : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false

/-! ### Continuity and its first consequences -/

variable {Λ : Ab} {R : CommRingCat} {S : CommRingCat} (s : X ⟶ reprBy R) {T : CommRingCat}
  {α : Type*} [Preorder α] {V : α → Subfunctor Y} (hV : Antitone V)

/-- Let s : X → h_R, let Λ-cohomology be continuous over X (`New.Variety.IsCohomContinuous`), let a
: R → S be a ring map and T an S-algebra. Then in each degree the cohomology of the base change X_T
is the colimit of the cohomologies of the X_{T'}, where T' runs over the S-subalgebras of T
generated by finite subsets. -/
lemma IsCohomContinuous.isFilteredColimit_adjoin (h : IsCohomContinuous Λ X) (T : Type) [CommRing T]
    [Algebra S T] (a : R ⟶ S) (n : ℕ) :
    IsFilteredColimit
      (((baseChangeFunctor s ⋙ onTests).rightOp ⋙ cohomologyFunctor (locConstCoeff Λ) n
        ⟨freeAb⟩).mapCocone
        ((Under.map a).mapCocone
          -- the system of the subalgebras generated by finite sets, with the inclusions
          (J := Finset T)
          (F :=
            CategoryTheory.Functor.mk (fun t : Finset T ↦ S.mkUnder (adjoin S (A := T) t)) fun g ↦
              (Subalgebra.inclusion (adjoin_mono g.le)).toUnder)
          -- the cocone of the inclusions in `T`
          ⟨_, NatTrans.mk fun _ ↦ (val _).toUnder⟩)) := by
  -- the base changes of `X` form a system that is affine over `X`, and base change preserves
  -- limits: `h` applies once `T` is the colimit of the subalgebras, which is checked on sets
  refine isFilteredColimit_iff_bijective.mpr (allBijective_iff_forall_bijectiveUpTo.mpr (h
    (isLimitOfPreserves _ (isLimitOfPreserves
      ((opEquivOpUnder R).inverse ⋙ Over.post uliftCoyoneda ⋙ pullbackOver s) (IsColimit.op ?_)))
    fun _ ↦ .baseChange (.map uliftCoyoneda _) isPullback_fibreProd) n)
  refine
    ((reflectsColimit_of_reflectsIsomorphisms _
      (Under.forget R ⋙ forget CommRingCat)).reflects ?_).some
  -- `x` lies in the subalgebra generated by `{x}`, and the maps to `T` are injective
  exact isColimitOf' _ _ (fun x ↦ ⟨{x}, ⟨x, by simp⟩, rfl⟩)
    fun i x y h_eq ↦ ⟨i, 𝟙 _, Subtype.ext h_eq⟩

end New.Variety

end ContinuityAtlas

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.HasAtlas.isChartCovered _root_.GRHReadable.New.Variety.IsChartCovered.prod _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsSeparatedFunctorTensorObjFunctorCommAlgType _root_.GRHReadable.New.Variety.instSmoothCarrierCoordRing _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isLocalGalois_padic _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p

This file sets up basic objects of the p-adic and crystalline comparison, for a prime p.
O_C = `New.OC` is the ring of integers of ℂ_p, O♭ = `New.Period.OFlat` is its tilt, and
ξ = `New.Period.xi` generates ker θ in A_inf = W(O♭). The prime p is implicit in `New.Period.OFlat`
and `New.Period.xi`. The file defines the ideal 𝔡(S) of the x with n! ∣ x^n for all n, and
categories of p-complete p-torsion-free test rings. Finally, it collects the commutative algebra of
flatness, reduction modulo an element and Witt vectors that is used throughout the p-adic
comparison.

## Main definitions and results

* `New.Variety.pdIdeal`: the ideal 𝔡(S) of the x with n! ∣ x^n for all n.
  `New.Variety.pdIdeal_le_comap`: ring maps send 𝔡(B) into 𝔡(k).
* `New.Variety.IsCompleteTorsionFree` and `New.Variety.CrysTest`: p-torsion-free p-complete rings,
  and the category of such S-algebras. `New.Variety.CrysTest.restrictScalars` restricts scalars.
* `New.Variety.baseChangeMap`, `New.Variety.HasFlatBaseChange`: the map M ⊗ H^n(N, Φ) → H^n(N,
  M ⊗ Φ), and the statement that it is bijective for flat M.
* `New.Variety.IsCell`, `New.Variety.PadicTest`: cells, and p-adic tests, which are non-empty
  products S of cells with a map from O_C = `New.OC`.
* `New.Variety.PadicTest.tilt`, `New.Variety.algCompletion`, `New.Variety.wittFunctor`,
  `New.Variety.periodAlg`: tilt, p-adic completion, Witt vectors, and the completion of T ⊗ W(b)
  over A_inf.

Notions from other files:
* `New.Variety.Comparison`: A comparison from F on C to F' on C': a functor φ: C' → C with a natural
  transformation β: F∘φ → F'.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Completion`,
`Lib.PadicComparison.Descent.AlmostDescent` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## The divided power ideal and p-complete p-torsion-free test rings

No divided power structure is chosen.
-/

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

namespace PadicTest

variable {p} (c : PadicTest)

/-- For g in the Galois group `New.Gp` p, which acts on O_C by ring automorphisms, the endofunctor
of p-adic tests that keeps the ring S and precomposes its structure map O_C → S with the action of
g. -/
def twist (g : Gp p) : PadicTest ⥤ PadicTest where
  obj c := ⟨c.Index, c.Cell, c.structureMap.comp (MulSemiringAction.toRingHom (Gp p) OC g)⟩
  map f := ⟨f.toRingHom, fun x ↦ f.commutes' (g • x)⟩

/-- The functor from p-adic tests to commutative rings sending a test to its underlying product
ring S. -/
abbrev ringFunctor : PadicTest ⥤ CommRingCat := algFunctor ⋙ forget₂ (CommAlg OC) CommRingCat

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

variable {p S}

/-- For R → O_C, the functor sending an R-scheme X to the functor S ↦ X(S) of its points over R
in p-adic tests. -/
def testPoints {R : CommRingCat} [Algebra R OC] :
    Over (AlgebraicGeometry.Spec R) ⥤ PadicTest ⥤ Type 1 :=
  algPoints R R ⋙ restrictAlong (algFunctor ⋙ restrictAlg R OC)

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CohomologyBaseChange
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat base change in functor cohomology, and the base change adjunction for algebras

Cohomology here is H^n(N, Φ) = Ext^n(N, Φ) in the category of functors from C to abelian groups,
where Φ is a functor to S-modules. For a module M over an S-algebra T, the base change map
`New.Variety.baseChangeMap` goes from M ⊗_S H^n(N, Φ) to H^n(N, M ⊗_S Φ).
`New.Variety.HasFlatBaseChange N` says that this map is bijective for all S, T, Φ, n and all M flat
over S. The file proves bijectivity for N = ℤ[h_A], with h_A the functor represented by A, by the
Yoneda lemma, shows that for flat M the maps admit dévissage in N, and transfers bijectivity along
bijective comparisons. It also shows that base change of algebras is left adjoint to restriction of
scalars, and that ring maps send powers of p to powers of p.

## Main definitions and results

* `New.Variety.HasBaseChange.baseChangeMap_bijective_freeAb_reprBy`: the base change map is
  bijective for N = ℤ[h_A], by the Yoneda lemma.
* `New.Variety.HasBaseChange.devissage`: for M flat it admits dévissage, being compatible with the
  long exact sequences of short exact sequences.
* `New.Variety.Comparison.IsBijective.baseChangeMap_bijective_iff`: along a bijective comparison
  from an N with flat base change, base change by a flat M on the target holds exactly when the
  comparison stays bijective after tensoring the coefficients with M.
* `New.Variety.algBaseChangeAdj`: for a k-algebra S, the functor A ↦ S ⊗_k A
  (`New.Variety.algBaseChange`) is left adjoint to restriction of scalars
  (`New.Variety.restrictAlg`).
* `New.Variety.pointMap_algBaseChange_unit_bijective`: the base change S ⊗_k B represents Hom(B, -)
  on S-algebras.

Notions from other files:
* `New.Variety.moduleCoeff`: A functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.tensorWith`: For a module M over the S-algebra T, the functor X ↦ M ⊗_S X from
  S-modules to T-modules.

## Relation to the literature

The arguments are the usual ones: the Yoneda lemma, exactness of tensoring with a flat module, and
the tensor-hom adjunction.
-/

namespace New.Variety

/-! ## Flat base change in functor cohomology: representable case and dévissage -/

section TensorCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.Module _root_.Module.Flat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.LongExactSeq _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor

variable {C C' : Type 1} [Category C] [Category C']
  {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]
  [Module T M] [IsScalarTower S T M]
  {Φ : C ⥤ ModuleCat S} {Φ' : C' ⥤ ModuleCat S} {φ : C' ⥤ C} {N K : AbFunctor C} {N' : AbFunctor C'}
  {n : ℕ} (β : φ ⋙ Φ ⟶ Φ') (α : N' ⟶ φ ⋙ N)

/-- The functor ℤ[h_A] has flat base change, h_A being the functor represented by A: the map
M ⊗_S H^n(ℤ[h_A], Φ) → H^n(ℤ[h_A], M ⊗_S Φ) is bijective for all n, all Φ and all flat M. -/
lemma hasFlatBaseChange_freeAb_reprBy (A : C) : HasFlatBaseChange (freeAb (reprBy A)) := by
  simp [HasFlatBaseChange, HasBaseChange.baseChangeMap_bijective_freeAb_reprBy]

variable {D : Type*} [Category D] {Ψ : C ⥤ D}

/-- Suppose β and α induce bijections H^n(N, Φ) → H^n(N', Φ'), M is flat over S and N has flat
base change (its base change maps are bijective for every flat tensor factor). Then
M ⊗ H^n(N', Φ') → H^n(N', M ⊗ Φ') is bijective for all n if and only if the comparison map
H^n(N, M ⊗ Φ) → H^n(N', M ⊗ Φ') is, which is what `CoeffCompBijective` says. -/
lemma Comparison.IsBijective.baseChangeMap_bijective_iff {β : φ ⋙ Φ ⟶ Φ'} {α : N' ⟶ φ ⋙ N}
    (hβ : (ofModuleHom φ β).IsBijective α) [Flat S M] (hN : HasFlatBaseChange N) :
    (AllBijective fun n : ℕ ↦ baseChangeMap T M N' Φ' n) ↔ CoeffCompBijective β α
      (tensorWith T M) := by
  -- In the commutative square `baseChangeMap_pull`, the comparison tensored with `M` and the map
  -- `baseChangeMap` for `N` are bijective; so one of the other two is bijective iff the other is.
  refine forall_congr' fun n ↦ ?_
  have h_ten : Bijective ((pullₗ β α n).lTensor M) := map_bijective bijective_id (hβ n)
  have h_square : baseChangeMap T M N' Φ' n ∘ (pullₗ β α n).lTensor M =
      pullₗ (Φ := Φ ⋙ tensorWith T M) (Φ' := Φ' ⋙ tensorWith T M)
        (whiskerRight β (tensorWith T M)) α n ∘ baseChangeMap T M N Φ n :=
    funext (baseChangeMap_pull β α)
  rw [← h_ten.of_comp_iff, h_square]
  exact (hN S T M Φ n).of_comp_iff _

end TensorCohomology

/-! ## Base change of algebras as left adjoint to restriction of scalars -/

end New.Variety

/-!
## Ring maps and powers of p

A ring map `f : A → B` sends powers of p to powers of p; this is the condition under which it
induces a map of localisations `A[1/p] → B[1/p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tensoring degree-two classes; cohomology theories with ℓ-torsion coefficients

The file works in categories of functors to abelian groups. First, a class in `Ext² (N, K)` between
functors with flat values is restricted along any functor and tensored with any abelian-group-valued
functor, compatibly (`New.Variety.exists_isTensorClass`). Then the cohomology of a space over `X` is
computed on the category of elements of `X`. Last, the file treats cohomology theories with
`ℓ`-torsion coefficients on categories over the test rings, families of ideals, and the theory of
locally constant functions.

## Main definitions and results

* `New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`: a family of classes that extends
  `S ⊗ ξ` from functors `S` with flat values to all functors, and its existence.
* `New.Variety.hasUniversalPoints_elements`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`: cohomology of a
  space over `X` is computed on the category of elements of `X` (`New.Variety.elementsProj`).
* `New.Variety.InvertsPrime`, `New.Variety.TestOver`: a local absolutely integrally closed ring `A`
  in which `ℓ` is invertible, and the category of test rings over `A`.
* `New.Variety.TorsionCoeff`, `New.Variety.Theory`: coefficients with Zariski descent, and theories,
  where classes also extend from closed loci. `New.Variety.Theory.locallyConstant` is the theory of
  locally constant functions.
* `New.Variety.IdealFamily`, `New.Variety.Theory.onZeros`: a compatible family of ideals, and the
  coefficient that sees only the locus where it is zero.
* `New.Variety.IdealFamily.isCohomEquiv_constToZeros`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`: the map from `ℤ/ℓ` relative to
  the locus where the ideal is the unit ideal to the locally constant functions on the zero locus is
  an equivalence for coefficients with Zariski descent, provided the locally constant functions
  along `g` underlie a theory `Θ`; hence every class on the constant functor `ℤ` with coefficients
  in a `TorsionCoeff g` (killed by `ℓ`, with Zariski descent) comes from one on the locally constant
  functions to `ℤ/ℓ`.

Notions from other files:
* `New.Variety.HasFlatValues F`: every value of `F` is a flat `ℤ`-module.
* `New.Variety.restrictAlong φ`, `New.Variety.freeAb`: the functor `N ↦ N ∘ φ`, and the functor
  sending a set-valued functor `Y` to `ℤ[Y]`, the free abelian group on `Y(A)` at each `A`.
* `New.Variety.relFreeAb U`, `New.Variety.abCoker α`: the functor `ℤ[V]/ℤ[U]` for `U ⊆ V`, whose Ext
  groups are the relative cohomology of `(V, U)`; the cokernel of `α`, formed objectwise.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.Comparison`: a functor φ : C' → C with a map F∘φ → F'; it `IsBijective` along α :
  N' → N∘φ if Ext^n(N, F) → Ext^n(N', F') is bijective for all n. `HasUniversalPoints u`, a
  sufficient condition: the fibres of u over points are representable, with the same coefficients.
* `New.Variety.IsCohomDense`, `New.Variety.HasZariskiDescent`: `U ⊆ Y` is dense for `F` if, for
  every point `h_A → Y`, the inclusion of the preimage of `U` induces bijections on Ext with
  coefficients `F`; `F` has Zariski descent if every `U` that contains `Y` near each maximal ideal
  (`New.Variety.IsZariskiLocallyTop`) is dense for `F`.

## Relation to the literature

Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as Ext.
Only the formal set-up is given, for Ext on test rings. It consists of ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

See also `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.Duality.GoodPairs`.
-/

noncomputable section

namespace New.Variety

/-!
## Tensoring a degree 2 class between flat functors with every functor

A class `ξ` in `Ext² (N, K)` between functors with flat values is written as a product of two
extension classes of short exact sequences that stay exact after tensoring, and a map.

Conventions: `New.Variety.AbFunctor` is the category of covariant functors to abelian groups,
`New.Variety.H` is `Ext` in it, `New.Variety.TotalH` the sum over all degrees with the Yoneda
product `New.Variety.TotalH.comp`, and `New.Variety.abTensor` the pointwise tensor product.
-/

/-! ## Slices, torsion coefficients, families of ideals and theories -/

section Theories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.QuotientAddGroup _root_.AddCommGrpCat _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.CategoryOfElements _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-! ### Slices: the category of elements of a set-valued functor -/

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

/-- Let `V` be a subfunctor of the one-point functor that is dense for `F`
(`New.Variety.IsCohomDense`); it picks the objects `c` with `⟨⟩ ∈ V c`. A map `α : M ⟶ N` of
functors to abelian groups that is bijective at each of these objects is an equivalence for `F`:
`Ext^n (N, F) → Ext^n (M, F)` is bijective for all `n`. -/
lemma IsCohomDense.isCohomEquiv_of_bijective_on {F M N : AbFunctor C} {α : M ⟶ N}
    {V : Subfunctor (onePointFunctor C)} (h_dense : IsCohomDense F V)
    (h_bij : ∀ c : C, ⟨⟩ ∈ V c → Bijective (α c)) :
    IsCohomEquiv F α := by
  -- kernel and cokernel of `α` vanish at the objects of `V`, so they are killed by a dense sieve
  have h_ker (c : C) (s : M.obj c) (hs : α c s = 0) : s ∈ locallyZero F M c := by
    refine h_dense.of_preimage_le (pointMap ⟨⟩) fun b f hb ↦ ?_
    -- `α b` is injective and sends `M.map f s` to `N.map f (α c s) = 0`
    refine (h_bij b hb).injective (?_ : α b (M.map f.down s) = α b 0)
    simp [α.naturality_apply, hs]
  have h_coker (c : C) (t : N.obj c) : abCoker.π α c t ∈ locallyZero F (abCoker α) c := by
    refine h_dense.of_preimage_le (pointMap ⟨⟩) fun b f hb ↦ ?_
    -- `α b` is onto, so the cokernel of `α` is zero at `b`
    exact (eq_zero_iff _).2 ((h_bij b hb).surjective _)
  exact LocalIso.isCohomEquiv ⟨h_ker, h_coker⟩

/-! ### The theory of locally constant functions -/

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate module, Kummer sequence and the first Chern class of O(1) on the projective line

Let `g` be a functor from `C` to tests over a ring `A`, and let `ℓ` be a prime. The Tate module `𝕋`
of `G_m` along `g` sits in the Kummer sequence. When `A` is local and absolutely integrally closed
and `ℓ` is invertible in `A`, a section `ε` of `𝕋` makes `𝕋` act on every coefficient `M`
(`New.Variety.TorsionCoeff`: killed by `ℓ`, with Zariski descent). On the projective line `ℙ¹`, the
cocycle of `O(1)` and the Kummer class give the first Chern class `η ∈ H²(ℙ¹, 𝕋)`, and the
projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)` is stated as a property of a coefficient.

## Main definitions and results

* `New.Variety.shortExact_kummerSeq`: the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0 is exact.
* `New.Variety.tateGen`, `New.Variety.isCohomEquiv_tensorPoint_tateGen`: a section ε of 𝕋 such that
  S → S ⊗ 𝕋, x ↦ x ⊗ ε, is bijective on Ext(−, F) for S killed by ℓ and F with Zariski descent. Here
  A is local and absolutely integrally closed, and the prime ℓ is invertible in A
  (`New.Variety.InvertsPrime`).
* `New.Variety.TorsionCoeff.tateAction`: the class in Ext⁰(M ⊗ 𝕋, M) inverse to x ↦ x ⊗ ε; it
  commutes with all classes between coefficients (`New.Variety.TorsionCoeff.tateAction_comm`).
* `New.Variety.TorsionCoeff.mulClass`: the product y · ξ of a class y in M with a class ξ in 𝕋,
  natural in M.
* `New.Variety.etaClass`: the class `η ∈ H²(ℙ¹, 𝕋)`, the cocycle class times the Kummer class.
* `New.Variety.TorsionCoeff.etaAt`, `New.Variety.TorsionCoeff.HasLineFormula`: product with `η`;
  `H(ℙ¹ × S) = H(S) ⊕ η H(S)`.

Notions from other files:
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.Cocycle`: A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d with
  D(gf) = G(g)D(f) + D(g)F(f). It defines an extension of F by G.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and
`Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Kummer sequence, Tate module and its action on torsion coefficients

`New.Variety.TotalH N F` is total Ext(N, F), `New.Variety.TotalH.comp` the Yoneda product in diagram
order, and `New.Variety.abTensor` the pointwise tensor product over ℤ.
-/

/-!
## The projective line, the class η and the line formula

The projective line `New.Variety.projLine` sends a ring `B` to the points `(1 + u v : v)`. Along a
ring map the chosen rows change by units, and these units form a cocycle from `ℤ[ℙ¹]` to `𝔾_m`
(`New.Variety.projLine.cocycle`), the cocycle of `O(1)`. For a coefficient `M`, the product with `η`
at a point is `New.Variety.TorsionCoeff.etaAt`; the projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that `1` and `η` are a basis over the cohomology of
every `S`.

Here `g : C ⥤ TestOver A` is a functor to tests over `A`, `New.Variety.ringOf g` gives the ring of
`g c`, `New.Variety.freeAb` is `Y ↦ ℤ[Y]`, and `New.Variety.H N F n` is `Extⁿ(N, F)` of functors
`C ⥤ Ab`.
-/

section LineChernClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

/-! ### The projective line and the cocycle of `O(1)` -/

namespace projLine

variable {B B' : CommRingCat} (f : B ⟶ B') (q : projLine B)

/-- The section of the projective line along g whose value at every object c is the base point
(1 : 1) over the ring g(c). -/
def basePt : (projLineAlong g).sections :=
  ⟨fun _ : C ↦ affinePt 1, fun {c d : C} (_ : c ⟶ d) ↦ by simp [map_affinePt]⟩

/-- A ring map `f` sends the determinant of the rows of `p` and `p'` to the value of `rowUnit f` at
`p + p'` times the determinant of the rows of the image points. -/
lemma map_rowDet (p p' : projLine B) :
    f (rowDet p p') = (rowUnit f (.of p + .of p')).down.toMul.val *
      rowDet (projLine.map f p) (projLine.map f p') := by
  have h_fst (r : projLine B) : f (unimodularRow r).fst =
      (rowUnit f (.of r)).down.toMul.val * (unimodularRow (projLine.map f r)).fst :=
    congrArg Prod.fst (unimodularRow_map f r)
  have h_snd (r : projLine B) : f (unimodularRow r).snd =
      (rowUnit f (.of r)).down.toMul.val * (unimodularRow (projLine.map f r)).snd :=
    congrArg Prod.snd (unimodularRow_map f r)
  -- The sum in `Gm` is the product of the units.
  have h_add : (rowUnit f (.of p + .of p')).down.toMul.val =
      (rowUnit f (.of p)).down.toMul.val * (rowUnit f (.of p')).down.toMul.val := by
    rw [map_add]
    rfl
  simp only [rowDet, map_sub, map_mul, h_fst, h_snd, h_add]
  ring

end projLine

open _root_.GRHReadable.New.Variety.projLine

/-! ### The class `η` -/

/-! ### The product with `η` on a coefficient, and the line formula -/

end LineChernClass

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Completion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Variety.CoeffAction end GRHReadable.New.Variety.CoeffAction
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring with uniformiser p, and `S` must be flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

noncomputable section

section Completion

namespace New.Variety

open _root_.GRHReadable.New.Variety.CoeffAction _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ModuleCat _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.H _root_.GRHReadable.Finset _root_.Finset _root_.Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

/-- Let `W` be a discrete valuation ring with uniformiser `π` and `S` a `W`-algebra. Assume that
`W`, `S` and the `W`-module `X` are derived π-complete and that `X` has finite rank. Then
`S ⊗[W] X` is derived π-complete. On `S`-modules `π` acts through its image in `S`. -/
lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W] (hπ : Irreducible π)
    (hX : IsDerivedComplete π X) (hW : IsDerivedComplete π W)
    (hS : IsDerivedComplete (algebraMap W S π) S)
    (h_rank : Module.rank W X < Cardinal.aleph0) :
    IsDerivedComplete (algebraMap W S π) (S ⊗[W] X) := by
  classical
  -- A maximal independent family gives `τ : W ^ s → X` whose range contains `π ^ (2 * m) • X`
  -- for some `m`. So `S ⊗ X` is a retract of `S ^ s` up to `π ^ (2 * m)`.
  obtain ⟨s, hs, hs_max⟩ : ∃ s : Set X, LinearIndepOn W id s ∧
      ∀ x ∉ s, ∃ b : W, b ≠ 0 ∧ b • x ∈ Submodule.span W (id '' s) :=
    exists_maximal_linearIndepOn W (id : X → X)
  obtain ⟨(fintype_s : Fintype s)⟩ :=
    Cardinal.lt_aleph0_iff_fintype.mp (hs.cardinal_le_rank.trans_lt h_rank)
  let τ : (s → W) →ₗ[W] X := Fintype.linearCombination W Subtype.val
  -- A Baire-type argument. Otherwise choose a bad `y j` for the partial sum `t j` in turn and sum
  -- the series `u 0 = ∑ π ^ j • y j`. By maximality some `π ^ n • u 0` is in the range of `τ`, and
  -- `u 0 = t n + π ^ n • (y n + π • u (n + 1))` contradicts the choice of `y n`.
  obtain ⟨m, r, h_bound⟩ : ∃ (m : ℕ) (r : X), ∀ y : X, ∃ z : X,
      π ^ m • (r + π ^ m • (y + π • z)) ∈ τ.range := by
    by_contra! bad
    have h_bad : ∀ (m : ℕ) (r : X), ∃ y : X, ∀ z : X,
        π ^ m • (r + π ^ m • (y + π • z)) ∉ τ.range := bad
    choose y hy using h_bad
    let t : ℕ → X := partialSums π y
    obtain ⟨u, hu⟩ : ∃ u : ℕ → X, shiftDiff X π u = fun j ↦ y j (t j) := hX.surjective _
    have u_succ (j : ℕ) : y j (t j) + π • u (j + 1) = u j := by simp [← congrFun hu, shiftDiff]
    have partial_sum (j : ℕ) : t j + π ^ j • u j = u 0 := by
      induction j with
      | zero => simp [t, partialSums]
      | succ j ih => simp [← ih, ← u_succ j, t, partialSums, pow_succ, mul_smul, add_assoc]
    obtain ⟨b, hb_ne, hb⟩ : ∃ b : W, b ≠ 0 ∧ b • u 0 ∈ Submodule.span W (id '' s) := by
      by_cases hu_mem : u 0 ∈ s
      · exact ⟨1, one_ne_zero, Submodule.smul_mem _ 1 (Submodule.subset_span ⟨u 0, hu_mem, rfl⟩)⟩
      · exact hs_max (u 0) hu_mem
    obtain ⟨n, c, rfl⟩ : ∃ (n : ℕ) (c : Wˣ), b = c * π ^ n :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne hπ
    -- `π ^ n • u 0` is in the range of `τ`, and `u 0 = t n + π ^ n • (y n (t n) + π • u (n + 1))`
    have h_mem : π ^ n • (t n + π ^ n • (y n (t n) + π • u (n + 1))) ∈ τ.range := by
      simpa [u_succ, partial_sum, τ, mul_smul] using hb
    exact hy n (t n) (u (n + 1)) h_mem
  -- Subtracting the claim for `0` from that for `y` gives
  -- `π ^ (2 * m) • X ⊆ range τ + π • π ^ (2 * m) • X`; approximate.
  have step (y : X) : ∃ (u : s → W) (z : X), π ^ (m + m) • y = τ u + π • π ^ (m + m) • z := by
    have h_bound' : ∀ y : X, ∃ (z : X) (u : s → W), τ u = π ^ m • (r + π ^ m • (y + π • z)) :=
      h_bound
    choose z u hu using h_bound'
    exact ⟨u y - u 0, z 0 - z y,
      by linear_combination (norm := module) hu 0 - hu y - τ.map_sub (u y) (u 0)⟩
  have mem_range (y : X) : (π ^ (m + m) • 1 : X →ₗ[W] X) y ∈ τ.range :=
    hX.exists_apply_eq_of_approx hW.pi τ (fun y ↦ π ^ (m + m) • y) step y
  -- `σ` is defined by `τ (σ y) = π ^ (m + m) • y`
  let σ : X →ₗ[W] (s → W) :=
    .codRestrictOfInjective _ τ hs.fintypeLinearCombination_injective mem_range
  have τ_σ (y : X) : τ (σ y) = π ^ (m + m) • y := by simp [σ]
  have h_free : IsDerivedComplete (algebraMap W S π) (S ⊗[W] (s → W)) :=
    hS.pi.congr (piScalarRight W S S s).symm
  refine h_free.of_retract (m + m) (τ.baseChange S) (σ.baseChange S) fun x ↦ ?_
  induction x with
  | tmul c y => simp [τ_σ, ← map_pow]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy, smul_add]

/-! ### Reduction modulo a scalar and the adic step -/

/-! ### p-adic completion of algebras and modules -/

open _root_.AdicCompletion _root_.GRHReadable.New.Adic _root_.Submodule.Quotient _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.GRHReadable.New.Variety.Comparison _root_.LinearEquiv

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

section CoefficientComparison

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor

/-- Let `θ : Ψ ⋙ G ≅ M` be an isomorphism of coefficient functors. The comparison maps
`Hⁿ(N, G∘Ψ) → Hⁿ(N', G∘Ψ∘φ)` along `α : N' ⟶ φ ⋙ N`, with identity map `𝟙 (φ ⋙ Ψ)` of coefficients
(the statement `CoeffCompBijective (𝟙 (φ ⋙ Ψ)) α G`), are bijective for all `n` if and only if
restriction along `φ` with coefficients `M`, `Hⁿ(N, M) → Hⁿ(N', M∘φ)`, is bijective for all `n`. -/
lemma New.Variety.Comparison.coeffCompBijective_id_iff_restrict {C C' : Type 1} {D : Type*}
    {S : Type} [Category C] [Category C'] [Category D] [CommRing S] {φ : C' ⥤ C}
    {N : C ⥤ AddCommGrpCat}
    {N' : AbFunctor C'} {α : N' ⟶ φ ⋙ N} {Ψ : C ⥤ D} {G : D ⥤ ModuleCat S} {M : C ⥤ ModuleCat S}
    (θ : Ψ ⋙ G ≅ M) :
    CoeffCompBijective (S := S) (𝟙 (φ ⋙ Ψ)) α G ↔ (restrict φ (moduleCoeff M)).IsBijective α := by
  -- `θ` gives isomorphisms of coefficients on `C` and, through `φ`, on `C'`. Both comparison maps
  -- are identities, so they are compatible with these isomorphisms.
  let γ : (Ψ ⋙ G) ⋙ moduleCoeff (𝟭 (ModuleCat S)) ⟶ M ⋙ moduleCoeff (𝟭 (ModuleCat S)) :=
    whiskerRight θ.hom (moduleCoeff (𝟭 _))
  apply isBijective_iff_of_coeff_iso γ (φ.whiskerLeft γ)
  -- what is left is the compatibility of the two identity comparison maps with `γ`, componentwise
  aesop

end CoefficientComparison

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.InvertsPrime end GRHReadable.New.Variety.InvertsPrime
namespace GRHReadable.New.Variety.TestCohomology end GRHReadable.New.Variety.TestCohomology
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

namespace New.Variety

/-!
## Cohomology under extension of algebraically closed fields and open zero sets

Consequences of proper base change (`New.Variety.IsProperOver.proper_base_change`) for a functor `W`
proper over `R` (`New.Variety.IsProperOver`), with coefficients `ℤ/ℓ` for a prime `ℓ` invertible in
`R`: over an absolutely integrally closed valuation ring a class is determined by the closed fibre,
cohomology does not change under an extension of algebraically closed fields, and over a test ring
the primes at which a class vanishes form an open set.

Here `New.Variety.baseChangeOf s a` is the base change `W_S` along `a : R ⟶ S`,
`New.Variety.baseChangeTransition` is the map `W_T ⟶ W_S` given by a map `S ⟶ T` over `R`, and
`New.Variety.TestCohomology.map` is pull-back of classes.
-/

section FieldExtension

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.RingHom _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.TestCohomology _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.IsLocalRing.PrimeSpectrum _root_.GRHReadable.Set _root_.Set

/-- If `v'` factors through `v`, a class with coefficients in `Λ` that pulls back to zero along `v`
pulls back to zero along `v'`. -/
lemma TestCohomology.map_eq_zero_of_factors {n : ℕ} {W : CommRingCat ⥤ Type 1} {Λ : Ab}
    {X Z : PointFunctor} {v : W ⟶ X} {v' : Z ⟶ X}
    {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {w : Z ⟶ W} (h_fac : w ≫ v = v') :
    map Λ (X := W) (Y := X) v n x = 0 → map Λ (X := Z) (Y := X) v' n x = 0 := by
  intro hx
  rw [← h_fac, map_comp, hx, map_zero]

/-- Pull-back of classes along the identity of `X` is the identity. -/
lemma TestCohomology.map_id_apply {n : ℕ} {Λ : Ab} {X : PointFunctor}
    (x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n) : map Λ (𝟙 X) n x = x := by
  simp [TestCohomology.map, mapOnTests]

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

/-- If every element of `I` divides `b`, then the points at which `b` becomes a unit lie among
the points at which every element of `I` becomes a unit. -/
lemma unitPoints_singleton_le_of_forall_dvd {X : PointFunctor} {B : CommRingCat}
    (p : X ⟶ reprBy B) {I : Set B} {b : B} (hb : ∀ c ∈ I, c ∣ b) :
    unitPoints p {b} ≤ unitPoints p I :=
  fun _ _ hy c hc ↦ isUnit_of_dvd_unit (map_dvd _ (hb c hc)) (hy b rfl)

/-- If a class vanishes on the points at which every element of `I` becomes a unit, and every
element of `I` divides `d`, then it vanishes on the points at which `d` becomes a unit. -/
lemma map_unitPoints_ι_eq_zero_of_forall_dvd {Λ : Ab} {X : PointFunctor} {B : CommRingCat}
    {p : X ⟶ reprBy B} {x : H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n} {I : Set B} {d : B}
    (hd : ∀ c ∈ I, c ∣ d) (hI : map Λ (unitPoints p I).ι n x = 0) :
    map Λ (unitPoints p {d}).ι n x = 0 :=
  map_eq_zero_of_factors (homOfLe_ι (unitPoints_singleton_le_of_forall_dvd p hd)) hI

end FieldExtension

/-! ## Powers of the projective line; proper base change for coefficients on a zero locus -/

section ProperBaseChange

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CommRingCat _root_.Function _root_.GRHReadable.New.Variety.projLine _root_.GRHReadable.Ideal _root_.Ideal _root_.AddEquiv _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.GRHReadable.New.Variety.InvertsPrime

variable {ℓ : ℕ} {A : Type} [CommRing A] {X : CommRingCat ⥤ Type 1} {D : Type _} [Category D]
  (g : D ⥤ TestOver A) (I : IdealFamily (elementsProj (X ⊗ reprBy (CommRingCat.of A))))
  (c : TestOver A)

/-- For every index type `ι`, the power `(ℙ¹)^ι` of the projective line (`projLinePow ι`) is
proper over `ℤ`, through its unique map to the terminal functor `reprBy ℤ`. -/
lemma isProperOver_projLinePow (ι : Type) :
    IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda (Opposite.op (CommRingCat.of ℤ))).from
      (projLinePow ι)) := by
  -- The universal point is the family `(1 + u_i v_i : v_i)` over `ℤ[u_i, v_i]`.
  refine
    { diagonal_closed := fun B x y ↦ ?_
      valuative_cover := ⟨of (FreeCommRing (ι ⊕ ι)), fun i ↦ ⟨⟦(.of (.inl i), .of (.inr i))⟧⟩,
        fun {K} _ _ O x _ ↦ ?_⟩ }
  · -- Separated: two families agree exactly where the determinants of their rows vanish.
    refine ⟨⨆ i, span {(unimodularRow (x i)).1 * (unimodularRow (y i)).2 -
      (unimodularRow (x i)).2 * (unimodularRow (y i)).1}, fun B' f ↦ ?_⟩
    rw [iSup_le_iff]
    refine funext_iff.trans (forall_congr' fun i ↦ ULift.up_inj.trans ?_)
    rw [← (x i).down.out_eq, ← (y i).down.out_eq]
    simp [Quotient.eq, projLineSetoid, unimodularRow, sub_eq_zero]
  · -- Valuative criterion: each point of the line over `K` is `(1 + u v : v)` with `u, v` in `O`,
    -- since one of its two homogeneous coordinates is a multiple of the other by an element of `O`.
    have h_point (a : K × K) : ∃ u v : O, (⟦(u, v)⟧ : Quotient (projLineSetoid K)) = ⟦a⟧ := by
      rcases le_total (O.valuation a.2) (O.valuation (1 + a.1 * a.2)) with h_le | h_le
      · obtain ⟨c, hc⟩ : ∃ c : O, (c : K) * (1 + a.1 * a.2) = a.2 :=
          (O.valuation_le_iff _ _).mp h_le
        exact ⟨0, c, by simp [Quotient.eq, projLineSetoid, hc]⟩
      · obtain ⟨c, hc⟩ : ∃ c : O, (c : K) * a.2 = 1 + a.1 * a.2 := (O.valuation_le_iff _ _).mp h_le
        exact ⟨c - 1, 1, by simp [Quotient.eq, projLineSetoid, hc]⟩
    choose u v huv using fun i : ι ↦ h_point (x i).down.out
    refine ⟨ofHom (FreeCommRing.lift (Sum.elim u v)), funext fun i ↦ congrArg ULift.up ?_⟩
    simpa using huv i

/-- For a test `c` over `A` and a prime `P` of `c`, the residue field of `c` at `P` as a test over
`A`, together with the canonical map from `c` to it. -/
def residueTest (P : PrimeSpectrum c.1) : Under c :=
  -- the residue field at `P` is a test, being that of an absolutely integrally closed local domain
  have := (c.2.exists_valuationSubring_atPrime P).1
  Under.mk (Y := ⟨CommAlgCat.of A P.1.ResidueField, isTest_of_preValuationRing⟩)
    ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

/-- Classes are detected at points, for a functor `g` from `D` to tests over `A` and a coefficient
`F` on `D`. For a test `c` over `A` the groups in question are `Extⁿ(ℤ[Hom(c, g –)], F)`, and a
class vanishes at a prime `P` of `c` if it restricts to zero over the residue field of `c` at
`P` (`residueTest c P`). -/
structure IsDetectedAtPoints (F : AbFunctor D) : Prop where
  /-- For a class `x` over a test `c`, the set `z` of primes of `c` at which `x` vanishes is open,
  and if `z` is all of `Spec c`, then `x = 0`. -/
  isOpen_zero_set_and_eq_zero (c : TestOver A) (n : ℕ)
    (x : H (freeAb.obj (g ⋙ reprFunctor.obj (Opposite.op c))) F n) :
    let z := {P : PrimeSpectrum c.obj |
      H.map F (freeAb.map (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}
    IsOpen z ∧ (z = Set.univ → x = 0)
  /-- A map `φ : V ⟶ k` of tests over `A` that are fields induces bijections on these groups. -/
  isCohomEquiv_map_of_isField (V k : TestOver A) (φ : V ⟶ k) (hV : IsField V.obj)
    (hk : IsField k.obj) :
    IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

/-- The family I on the points of X × Spec A, pulled back to tests: to a test B over A and x ∈ X(B)
it assigns the ideal of I at the point (x, A → B). -/
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  -- `a` is a test over `A` with a point `a.2` of `X`; its structure map is a point of
  -- `reprBy (of A)`, and a morphism `f` respects both.
  I.whisker
    (sectionLift (ringOf (testOfPoint A X))
      ⟨fun a ↦ (a.2, ⟨ofHom (algebraMap A a.1.1)⟩), fun f ↦
        congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)

/-- For a family `I` of ideals on the points of `X × Spec A` and `p : X ⟶ reprBy ℤ`, the subfunctor
of the base change `X_A` of the points at which `I` is zero. -/
def botLocusBaseChange (p : X ⟶ reprBy (CommRingCat.of ℤ)) :
    Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
  ⟨fun C ↦ {x : (baseChangeOf p (zIsInitial.to (CommRingCat.of A))).obj C | I.ideal
    (Functor.elementsMk _ C x.1) = ⊥},
    fun {C C'} f x ↦ @I.botLocus.map (Functor.elementsMk _ C x.1)
      (Functor.elementsMk _ C' ((baseChangeOf p (zIsInitial.to (of A))).map f x).1) ⟨f, rfl⟩ ⟨⟩⟩

/-- If `X` is proper over `ℤ`, the locus `botLocusBaseChange I p` in `X_A` where the family of
ideals `I` is zero is proper over `A`: a universal point `a` of `X_A`, taken modulo the ideal of
`I` at `a`, is a universal point of the locus. -/
lemma isProperOver_botLocusBaseChange {p : X ⟶ reprBy (CommRingCat.of ℤ)}
    (hX : IsProperOver p) :
    IsProperOver ((botLocusBaseChange I p).ι ≫
      fibreProd.snd p (reprMap (zIsInitial.to (of A)))) := by
  let XA : CommRingCat ⥤ Type 1 := baseChangeOf p (zIsInitial.to (of A))
  let W : Subfunctor XA := botLocusBaseChange I p
  obtain ⟨h_sep, T, a, ha⟩ := hX.baseChange (zIsInitial.to (of A))
  let J : Ideal T := I.ideal (Functor.elementsMk _ T a.val)
  -- The image under `f` of the universal point `a` lies in `W` exactly when `f` kills `J`.
  have h_mem {C : CommRingCat} (f : T ⟶ C) : XA.map f a ∈ W.obj C ↔ J ≤ RingHom.ker f.hom := by
    have h_map : J.map f.hom = I.ideal (Functor.elementsMk _ C (XA.map f a).val) :=
      I.map_eq (a := Functor.elementsMk _ T a.val)
        (b := Functor.elementsMk _ C (XA.map f a).val) ⟨f, rfl⟩
    exact h_map.symm.congr_left.trans (map_eq_bot_iff_le_ker _)
  -- So `a` modulo `J` is a universal point of `W`.
  refine
    { diagonal_closed := fun C x y ↦ ?_
      valuative_cover := ⟨of (T ⧸ J), ⟨_, (h_mem _).mpr mk_ker.ge⟩, fun O z hz ↦ ?_⟩ }
  · exact (h_sep C x.val y.val).imp fun _ h_iff C' f ↦ Subtype.ext_iff.trans (h_iff C' f)
  · obtain ⟨f, hf⟩ : ∃ f : T ⟶ of O, XA.map (f ≫ ofHom O.subtype) a = z.val := ha O z.val hz
    have h_ker : J ≤ RingHom.ker (f ≫ ofHom O.subtype).hom :=
      (h_mem _).mp (by simpa only [hf] using z.property)
    exact ⟨ofHom (Ideal.Quotient.lift J f.hom fun _ hb ↦ Subtype.ext (h_ker hb)),
      Subtype.ext ((Functor.map_comp_apply ..).symm.trans hf)⟩

end ProperBaseChange

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic tests: tilts, Fontaine's map, covers by tests and flat base change

A cell is a p-complete, absolutely integrally closed valuation ring in which p is neither zero nor a
unit. A p-adic test c is a non-empty product S = `c.ProdRing` of cells over O_C. Its tilt is
S♭ = `c.TiltRing`. ξ generates the kernel of Fontaine's map θ : W(S♭) → S, and
π = `New.Variety.pFlat` is ξ mod p. The file computes the tilt and the kernel of θ for tests. For
perfect b, it identifies algebra maps b → S♭ with algebra maps O_C ⊗ W(b) → S (`wittFunctor` sends b
to W(b) over A_inf, and `algBaseChange OC` is O_C ⊗_{A_inf} –), so tilting is fully faithful on
tests. It also produces cells over primes and covers by tests, and proves flat base change for
ℤ[Y∘ι], for ι full, faithful and with covering points, when Y is affinely covered.

## Main definitions and results

* `New.Variety.PadicTest.tiltPiEquiv`, `New.Variety.PadicTest.isPerfectTorsionFree_tilt`: S♭ is the
  product of the tilts of the cells; it is perfect and has no π-torsion.
* `New.Variety.PadicTest.ker_theta`: the kernel of Fontaine's θ : W(S♭) → S is generated by ξ.
* `New.Variety.PadicTest.thetaIso`: O_C ⊗_{A_inf} W(S♭) ≅ S, naturally in the test.
* `New.Variety.homTiltIso`: for perfect `b`, algebra maps `b → c.TiltRing` correspond to algebra
  maps `O_C ⊗ W(b) → c.ProdRing` by `f ↦ θ ∘ W(f)`, naturally in the test `c`.
* `New.Variety.hasCoveringPoints_padic`: if an algebra has a point in some test, then all its points
  in tests factor through a single point.
* `New.Variety.IsAffinelyCovered.hasFlatBaseChange`, `New.Variety.hasFlatBaseChange_of_iso_reprBy`:
  ℤ[Y∘ι] has flat base change (`New.Variety.HasFlatBaseChange`: its base change maps are bijective
  in all degrees) for affinely covered Y, when ι is full, faithful and has covering points. ℤ[Y] has
  flat base change for Y isomorphic to the points of an O_C-algebra.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Variety.PadicTest.algFunctor`: The functor from p-adic tests to commutative O_C-algebras
  sending a test to its product ring S with its structure map; `reprBy B` is the functor of points
  R ↦ (algebra maps B → R), and `Sigma F` is the type of pairs (c, point of `F c`).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsAffinelyCovered`: `X` is separated and, after restriction along `ι`, covered by one
  affine: there are a `k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`,
  each point of `X(ι c)` is the image of `y` under some map `B → ι c`.

## Relation to the literature

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated, and such a
ring is recovered from the Witt vectors of its tilt. Tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

See also `Lib.PadicComparison.Descent.AlmostDescent` and `Lib.Cohomology.Etale.FilteredLimits`.
-/

noncomputable section

namespace New.Variety

/-!
## Tilts of tests and the kernel of Fontaine's map

* `New.Variety.PadicTest.exists_isQuotientByElem`: the quotient of S by an idempotent e ≠ 1 is again
  a test.
-/

section TestProperties

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.CategoryTheory.ConcreteCategory _root_.Perfection _root_.WittVector _root_.RingHom

variable {p : ℕ} [ThePrime p] (c : PadicTest)

/-- For ring maps y_i from an O_C-algebra B to a non-empty family of cells W_i, this is the p-adic
test ∏ W_i with structure map O_C → B → ∏ W_i, together with the point (y_i) : B → ∏ W_i. -/
def cellPoint (B : CommAlg OC) {I : Type} [n : Nonempty I] {W : I → Type} [∀ i, CommRing (W i)]
    [∀ i, IsCell p (W i)] (y : ∀ i : I, B.1 →+* W i) :
    Sigma (PadicTest.algFunctor ⋙ reprBy B) where
  fst := { Index := I, Cell := W, structureMap := (RingHom.pi y).comp (algebraMap OC B) }
  snd := ⟨ofHom { toRingHom := RingHom.pi y, commutes' := fun _ ↦ rfl }⟩

namespace PadicTest

/-- For an idempotent e ≠ 1 in the ring of a p-adic test c, there is a map of tests f: c → d
that is universal among maps killing e and is the quotient by the ideal (e). -/
lemma exists_isQuotientByElem (e : c.ProdRing) (he : IsIdempotentElem e) (he_ne : e ≠ 1) :
    ∃ (d : PadicTest) (f : c ⟶ d), IsQuotientByElem (B := d) ringFunctor e f := by
  -- project onto the cells where `e i ≠ 1`, that is, where the idempotent `e i` is `0`
  let d := cellPoint (.of OC c.ProdRing) (I := {i // e i ≠ 1})
    (n := nonempty_subtype.mpr (ne_iff.mp he_ne)) fun i ↦ Pi.evalRingHom c.Cell i
  let f : c.ProdRing →ₐ[OC] d.fst.ProdRing := d.snd.down.hom
  have hf_surj : Surjective f := Subtype.surjective_restrict fun i ↦ e i ≠ 1
  have hf_zero : f e = 0 :=
    funext fun i ↦ eq_zero_of_mul_eq_self_left i.property (congrFun he i.val)
  have hf_ker : ker f ≤ span {e} := by
    -- `x ∈ ker f` vanishes on the cells where `e` is not `1`, so `x = x * e`
    refine fun x hx ↦ mem_span_singleton'.mpr ⟨x, ?_⟩
    have hx_zero (i : c.Index) (hi : e i ≠ 1) : x i = 0 := congrFun hx ⟨i, hi⟩
    simpa [funext_iff, mul_right_eq_self₀, or_iff_not_imp_left] using hx_zero
  refine ⟨d.fst, f, hf_zero, fun d' (g : c.ProdRing →ₐ[OC] d'.ProdRing) hg ↦ ?_, hf_surj, hf_ker⟩
  -- a map `g` that kills `e` kills `ker f`, so factors uniquely through the surjection `f`
  obtain ⟨g₀, h_fac⟩ : ∃ g₀ : d.fst.ProdRing →ₐ[OC] d'.ProdRing, g₀.comp f = g :=
    ⟨_, f.liftOfSurjective_comp hf_surj g (hf_ker.trans ((span_singleton_le_iff_mem _).mpr hg))⟩
  exact ⟨g₀, h_fac, fun g' hg' ↦ (AlgHom.cancel_right hf_surj).mp (hg'.trans h_fac.symm)⟩

end PadicTest

end TestProperties

/-! ## Maps into the tilt and full faithfulness of tilting -/

section TiltAdjunction

open _root_.NeZero _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.CategoryTheory.ConcreteCategory _root_.WittVector _root_.Perfection _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.CharP

variable {p : ℕ} [ThePrime p]

/-- For a perfect ring `R` of characteristic `p` and a p-adic test `c` (a non-empty family of cells
with a ring map from O_C to their product `c.ProdRing`), ring maps from `R` to the tilt of
`c.ProdRing` correspond bijectively to ring maps `W(R) → c.ProdRing`, by `f ↦ θ ∘ W(f)`, where θ
is Fontaine's map. -/
lemma theta_comp_bijective {R : Type*} {c : PadicTest} [CommRing R] [CharP R p] [PerfectRing R p] :
    Bijective fun f : R →+* PreTilt c.ProdRing p ↦
      (fontaineTheta c.ProdRing p).comp (WittVector.map f) := by
  constructor
  · -- Modulo `p`, the value at the Teichmüller lift of `x` is the zeroth coordinate of `f x`, and a
    -- map from a perfect ring to the tilt is determined by its zeroth coordinate.
    intro f g h_eq
    refine hom_ext p fun x ↦ ?_
    -- `θ [y]` reduces modulo `p` to the zeroth coordinate of `y`
    show PreTilt.coeff 0 (f x) = PreTilt.coeff 0 (g x)
    simpa using
      congrArg (algebraMap c.ProdRing (ModP c.ProdRing p))
        (RingHom.congr_fun h_eq (teichmuller p x))
  · -- Reduce `g` modulo `p` to a map `g₀` on `R = W(R) / p` and lift `g₀` to the tilt.
    intro g
    let g₀ : R →+* ModP c.ProdRing p := constantCoeff.liftOfRightInverse (teichmuller p) .refl
      ⟨.comp (algebraMap _ _) g, by simp [cast_eq_zero, ker_constantCoeff]⟩
    -- It is enough to compare values at Teichmüller lifts
    -- (`wittVector_ringHom_ext_of_teichmuller`).
    refine ⟨Perfection.lift p R _ g₀, wittVector_ringHom_ext_of_teichmuller fun x ↦ ?_⟩
    rw [RingHom.comp_apply]
    -- `Perfection.lift` lands in `Perfection (ModP _) p`, which is `PreTilt` only after unfolding,
    -- so `map_teichmuller` is applied through `congrArg`.
    refine (congrArg (fontaineTheta c.ProdRing p) (map_teichmuller _ _ x)).trans ?_
    -- `θ [y]` is the untilt of `y`, the Teichmüller map of `c.ProdRing`: its value is fixed by
    -- `teichmuller_spec`, as the `n`-th coordinate lifts to `g [x ^ (1 / p ^ n)]`, whose
    -- `p ^ n`-th power is `g [x]`.
    rw [fontaineTheta_teichmuller]
    exact teichmuller_spec fun n ↦ ⟨_, rfl, by simp [← map_pow]⟩

end TiltAdjunction

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

section TestCover

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.ValuationRing _root_.Pi _root_.CategoryTheory.Pi _root_.Filter _root_.Germ _root_.Filter.Germ _root_.GRHReadable.New.Variety.Envelope _root_.Quot _root_.GRHReadable.New.Adic _root_.IsLocalization _root_.Function _root_.Pi.Function _root_.GRHReadable.New.Variety.HasBaseChange _root_.GRHReadable.New.Variety.PadicTest

variable {p : ℕ}

/-- An ultrapower of a ring in which divisibility is total, along the hyperfilter on `ℕ`, is again
such a ring (`PreValuationRing`): of two germs, one divides the other at almost all indices. -/
lemma preValuationRing_hyperfilter_germ {R : Type} [CommRing R] [PreValuationRing R] :
    PreValuationRing ((hyperfilter ℕ).Germ R) := by
  let γ : (ℕ → R) →+* (hyperfilter ℕ).Germ R := coeRingHom _
  have hγ : Surjective γ := exists_rep
  refine ⟨hγ.forall₂.mpr fun a b ↦ ?_⟩
  choose c hc using fun n ↦ cond (a n) (b n)
  have h_ae : (∀ᶠ n in hyperfilter ℕ, a n * c n = b n) ∨ ∀ᶠ n in hyperfilter ℕ, b n * c n = a n :=
    Ultrafilter.eventually_or.mp (Filter.Eventually.of_forall hc)
  exact ⟨γ c, h_ae.imp sound sound⟩

/-- In an ultrapower along the hyperfilter on `ℕ`, every system `x j - a * x (j + 1) = c j` is
solvable (`shiftDiff`), for a natural number `a`. -/
lemma surjective_shiftDiff_hyperfilter_germ {R : Type} [CommRing R] (a : ℕ) :
    Surjective (shiftDiff ((hyperfilter ℕ).Germ R) (a : (hyperfilter ℕ).Germ R)) := by
  let γ : (ℕ → R) →+* (hyperfilter ℕ).Germ R := coeRingHom _
  have hγ : Surjective γ := exists_rep
  refine hγ.comp_left.forall.mpr fun c ↦ ?_
  -- At index `k`, the finite sum `c j + a * c (j + 1) + ⋯ + a ^ (k - 1 - j) * c (k - 1)` solves
  -- the equations with `j < k`.
  let x : ℕ → ℕ → R := fun j k ↦ (List.Ico j k).foldr (fun i z ↦ c i k + a * z) 0
  refine ⟨fun j ↦ γ (x j), funext fun j ↦ sound (Nat.hyperfilter_le_atTop ?_)⟩
  exact (eventually_gt_atTop j).mono fun k hk ↦ by simp [x, List.Ico.eq_cons hk]

/-! ### Cells and universal covers -/

/-- If B is p-torsion-free and m is a prime ideal of B containing p, there are a cell W
(`New.Variety.IsCell`) and a ring map B → W sending every element of m to a non-unit. -/
lemma exists_cell_over {B : Type} [CommRing.{0} B] {m : Ideal B} (hm_prime : IsPrime m)
    (hp_reg : IsSMulRegular B p) (hp : ↑p ∈ m) :
    ∃ W : Type, ∃ (_ : CommRing W) (_ : IsCell p W) (y : B →+* W), ∀ z ∈ m, ¬IsUnit (y z) := by
  -- Take an absolutely integrally closed valuation ring `U` with centre `m` in which `p ≠ 0`, and
  -- its ultrapower `G`. Then `G` maps onto its `p`-adic completion `W`, which is the cell.
  let L : Type := Localization.AtPrime m
  let K : Type :=
    AlgebraicClosure (Classical.arbitrary (PrimeSpectrum (FractionRing L))).asIdeal.ResidueField
  -- `K` is an algebraically closed field with a map from `FractionRing L`, and `U ⊆ K` a
  -- valuation subring that receives `L` by a local map
  obtain ⟨U, hU, hU_local⟩ : ∃ (U : ValuationSubring K) (hU : ∀ x, algebraMap L K x ∈ U.toSubring),
      IsLocalHom ((algebraMap L K).codRestrict U.toSubring hU) :=
    IsLocalRing.exists_factor_valuationRing _
  let G : Type := (hyperfilter ℕ).Germ U
  let γ : (ℕ → U) →+* G := coeRingHom _
  have hγ : Surjective γ := exists_rep
  let φ : B →+* G := γ.comp (.pi fun _ ↦ .comp (.codRestrict _ U.toSubring hU) (algebraMap B L))
  -- An inverse of `φ z` in `G` gives an inverse in `U` at some index, and `L → U` is local.
  have hφ (z : B) (hz : z ∈ m) : ¬φ z ∣ 1 := by
    intro h_dvd
    obtain ⟨w, hw⟩ := hγ.exists.mp h_dvd
    obtain ⟨n, hn⟩ := (coe_eq.mp hw).exists
    have h_unit : IsUnit ((algebraMap L K).codRestrict U.toSubring hU (algebraMap B L z)) :=
      isUnit_of_dvd_one ⟨w n, hn⟩
    exact (AtPrime.isUnit_to_map_iff L m z).mp (hU_local.map_nonunit _ h_unit) hz
  have hG_val : PreValuationRing G := preValuationRing_hyperfilter_germ
  have h_precomplete : IsPrecomplete (span {(p : G)}) G := by
    simpa using isPrecomplete_of_shiftDiff_surjective (surjective_shiftDiff_hyperfilter_germ p)
      (surjective_shiftDiff_hyperfilter_germ p)
  let W : Type := PrincipalCompletion G p
  let π : G →+* W := algebraMap G W
  have hπ : Surjective π := AdicCompletion.of_surjective_iff.mpr h_precomplete
  -- `p` is regular in `B`, so also in `L`; hence it is a unit in `FractionRing L` and in `K`.
  have hp_mem : (p : B) ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    hp_reg.right_eq_zero_of_smul (by simpa using hx)
  have hp_nzd : algebraMap B L p ∈ nonZeroDivisors L :=
    map_nonZeroDivisors_le m.primeCompl L ⟨p, hp_mem, rfl⟩
  have hp_unit : IsUnit (p : K) := by
    simpa using (map_units (FractionRing L) ⟨_, hp_nzd⟩).map (algebraMap _ K)
  have hG_reg : IsSMulRegular G p := by
    refine hγ.forall₂.mpr fun a b hab ↦ sound ((coe_eq.mp hab).mono fun n hn ↦ ?_)
    -- In `K`, cancel the unit `p`.
    exact Subtype.ext (hp_unit.mul_left_cancel (by simpa using congrArg Subtype.val hn))
  have h_reg : IsSMulRegular W p := isSMulRegular_completion (R := G) hG_reg
  -- `W` is nontrivial: `π p = 1` would make `φ p` divide `1`.
  have hW_nontrivial : Nontrivial W :=
    nontrivial_of_ne (π p ^ 1) (π 1) fun h_eq ↦ hφ p hp (by simpa using pow_dvd_iff.mp h_eq.dvd)
  have hW_val : PreValuationRing W := hπ.preValuationRing π.toMulHom
  -- Let `a * b = 0`, `b ≠ 0`. If `a ∣ p ^ n` then `p ^ n * b = 0`, which is impossible; so all
  -- powers of `p` divide `a`, and `a = 0` in the completion.
  have hW_nzd : NoZeroDivisors W := by
    refine ⟨fun {a b} hab ↦ or_iff_not_imp_right.mpr fun hb ↦ eq_zero_of_forall_pow_dvd fun n ↦ ?_⟩
    refine (dvd_total _ a).resolve_right ?_
    rintro ⟨d, hd⟩
    refine hb (h_reg.pow n ?_)
    have h_pow : (p : W) ^ n = a * d := by rwa [← map_natCast π]
    simp [h_pow, mul_right_comm, hab]
  have hW_domain : IsDomain W := NoZeroDivisors.to_isDomain W
  -- `U` is absolutely integrally closed as `K` is; so are `ℕ → U` and its quotients
  have h_test : IsTest (ℕ → U) := IsTest.pi fun _ ↦ isTest_of_preValuationRing
  have h_cell : IsCell p W :=
    { toIsAdicComplete := isAdicComplete
      toIsAbsIntegrallyClosed := (h_test.of_surjective hγ).of_surjective hπ
      p_ne_zero := by simpa using h_reg.ne one_ne_zero }
  -- the elements of `m` go to non-units, as `π` is local
  exact ⟨W, inferInstance, h_cell, π.comp φ,
    fun z hz hu ↦ hφ z hz (hπ.isLocalHom.map_nonunit _ hu).dvd⟩

/-- A subring `g : W → V` of a cell is again a cell if every equation `IsSolution` with coefficients
in `W` that is solvable in `V` is solvable in `W` (`New.Variety.Envelope.IsSolutionClosed`). -/
lemma isCell_of_isSolutionClosed {W V : Type} [CommRing W] [CommRing V] {g : W →+* V}
    (hg : Envelope.IsSolutionClosed g) [hV : IsCell p V] :
    IsCell p W := by
  -- `g` is injective and reflects divisibility, so most properties are read off in `V`. The `↓`
  -- lets `smodEq_span_pow_iff_dvd` rewrite before `simp` unfolds the `SMOD` relation.
  have hW_domain : IsDomain W := hg.1.isDomain
  have hW_val : ValuationRing W := iff_dvd_total.mpr ⟨by simp [← hg.map_dvd_iff, dvd_total]⟩
  refine
    { haus' := by simp_all [← hg.1.eq_iff, ← hg.map_dvd_iff, hV.haus, ↓ smodEq_span_pow_iff_dvd]
      prec' f hf := ?_
      toIsAbsIntegrallyClosed := (hg.isTest isTest_of_preValuationRing).toIsAbsIntegrallyClosed
      p_ne_zero := by simp [← hg.1.eq_iff, hV.p_ne_zero] }
  -- `g ∘ f` is again Cauchy in `V`, as `g` reflects divisibility.
  have h_cauchy {m n : ℕ} (h_le : m ≤ n) :
      g (f m) ≡ g (f n) [SMOD (span {(p : V)} ^ m • ⊤ : Submodule V V)] := by
    simp_all [← hg.map_dvd_iff, ↓ smodEq_span_pow_iff_dvd]
  -- the limit is a solution of equation `1`, `∀ n, a 0 ^ n ∣ a (n + 1) - x`, with coefficients
  -- `a = p, f 0, f 1, …`
  let a : ℕ → W := fun n ↦ n.casesOn (p : W) f
  have h_lim : ∃ x : V, IsSolution (g ∘ a) x 1 := by
    simpa [a, IsSolution, ↓ smodEq_span_pow_iff_dvd] using hV.prec' (g ∘ f) h_cauchy
  -- the solution `x` in `W` is the limit: `p ^ n ∣ f n - x` for every `n`, read back along `g`
  obtain ⟨x, hx⟩ := hg.2 1 a h_lim
  exact ⟨x, by simpa [a, IsSolution, ← hg.map_dvd_iff, ↓ smodEq_span_pow_iff_dvd] using hx⟩

variable [ThePrime p]

/-- Universal cover by a test: `New.Variety.PadicTest.algFunctor` has covering points
(`New.Variety.HasCoveringPoints`). If the O_C-algebra B has a point (an O_C-algebra map to the ring
of the test) in some p-adic test, then there are a test c and a point y of B in c through which
every point of B in any test d factors by a map of tests c → d. -/
instance hasCoveringPoints_padic : HasCoveringPoints algFunctor :=
  .mk fun B c z₀ ↦ by
    -- Every map from `B` to a cell factors through a cell that is a quotient of one fixed
    -- polynomial ring over `B`. The product of all such quotients is the covering test. `φ d z j`
    -- extends the `j`-th component of the point `z` to the polynomial ring (`hφ`), and its image
    -- holds solutions of all equations solvable in the cell (`hφ_clo`)
    have h_ext (d : PadicTest) (z : B →+* PadicTest.ProdRing d) (j : d.Index) :
        ∃ g : MvPolynomial (SolutionName B) B →+* d.Cell j,
          g.comp MvPolynomial.C = (evalRingHom d.Cell j).comp z ∧ IsSolutionClosed g.kerLift :=
      exists_isSolutionClosed ((evalRingHom d.Cell j).comp z)
    choose φ hφ hφ_clo using h_ext
    let Idx : Type := {q : Ideal (MvPolynomial (SolutionName B) B) // IsCell p (_ ⧸ q)}
    let idx (d : PadicTest) (z : B →+* d.ProdRing) (j : d.Index) : Idx :=
      ⟨RingHom.ker (φ d z j), isCell_of_isSolutionClosed (hφ_clo d z j) (hV := d.isCell j)⟩
    have h_cell (q : Idx) : IsCell p (MvPolynomial (SolutionName B) B ⧸ q.val) := q.property
    let y := cellPoint B (n := ⟨idx c z₀.down.hom.toRingHom c.nonempty.some⟩)
      fun q : Idx ↦ algebraMap B (_ ⧸ q.val)
    refine ⟨y.fst, y.snd, fun d z ↦ ?_⟩
    -- the map to the `j`-th cell of `d`: project to the quotient by `ker (φ d z j)`, then embed
    let ψ : y.fst.ProdRing →+* d.ProdRing :=
      .pi fun j ↦ (φ d z.down.hom.toRingHom j).kerLift.comp
        (evalRingHom (fun q : Idx ↦ _ ⧸ q.val) (idx d z.down.hom.toRingHom j))
    have hψ (x : B) : ψ (y.snd.down.hom x) = z.down.hom x :=
      funext fun j ↦ RingHom.congr_fun (hφ d z.down.hom.toRingHom j) x
    exact ⟨⟨⟨ψ, fun a ↦ (hψ _).trans (z.down.hom.commutes a)⟩⟩,
      congrArg ULift.up (ConcreteCategory.ext_apply hψ)⟩

/-- The functor `New.Variety.PadicTest.algFunctor` is full: maps of tests are by definition the
`O_C`-algebra maps between their product rings. -/
instance instFullPadicTestCommAlgOCAlgFunctor : algFunctor.Full := ⟨by tauto⟩

variable {C : Type _} [Category C] {A : Type} [CommRing A] {ι : C ⥤ CommAlg A}

/-! ### Flat base change for affinely covered functors -/

/-- Flat base change (`New.Variety.HasFlatBaseChange`) defines a closed class of functors from C to
abelian groups: it contains 0, and for M' ⊂ M with M' in the class, M is in it exactly when M/M'
is. -/
lemma HasFlatBaseChange.isClosedClass : IsClosedClass (D := C) HasFlatBaseChange := by
  simp_all [IsClosedClass, HasFlatBaseChange, AllBijective, devissage.isClosedClass.1,
    devissage.isClosedClass.2]

/-- The functor of points of an A-algebra B in the algebras ι(c) is affinely covered. -/
lemma isAffinelyCovered_reprBy (B : CommAlg A) : IsAffinelyCovered ι (reprBy B) := by
  refine ⟨⟨fun R x y ↦ ?_⟩, B, ⟨𝟙 B⟩, by tauto⟩
  -- a map equalises two points `x y : B ⟶ R` if and only if it kills all differences `x a - y a`
  refine ⟨⨆ a, span {x.down.hom a - y.down.hom a}, fun _ _ ↦ ULift.up_inj.trans ?_⟩
  simp [ConcreteCategory.hom_ext_iff, sub_eq_zero]

variable [ι.Full] [ι.Faithful] [HasCoveringPoints ι] {Y : CommAlg A ⥤ Type 1}

open _root_.CategoryTheory.Limits _root_.CommAlgCat _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.ShortComplex

omit [ι.Full] [ι.Faithful] [HasCoveringPoints ι] in
/-- Let `ι` be any functor from `C` to `A`-algebras, and let `X` be a separated functor on
`A`-algebras, meaning that for any two points of X(B) there is an ideal J of B such that a map φ :
B → B' makes them equal exactly when φ kills J. Let `y` be a point of `X` over `B` and `η : B ⟶ T`.
Then the fibre powers (`New.Variety.cech`, `m + 1` factors) of the composite h_T → h_B → X, given by
`η` and `y`, are affinely covered relative to `ι`: each is separated and has a single point over
some `A`-algebra from which every point over every `ι c` is obtained by some map
(`New.Variety.IsAffinelyCovered`). -/
lemma isAffinelyCovered_cech {X : CommAlg A ⥤ Type 1} (hX : IsSeparatedFunctor X) {T B : CommAlg A}
    (η : B ⟶ T) (y : X.obj B) (m : ℕ) :
    IsAffinelyCovered ι (cech (reprMap η ≫ pointMap y) m) := by
  constructor
  · -- two tuples agree exactly where the differences of their coordinates vanish
    refine ⟨fun _ x x' ↦ ⟨⨆ (i) (a), span {(x.val i).down.hom a - (x'.val i).down.hom a}, ?_⟩⟩
    simp +instances [cech, funext_iff, reprFunctor, ConcreteCategory.hom_ext_iff, sub_eq_zero]
  -- On the tensor power of `T`, with coprojections `e i`, the images of `y` along `e i` and `e j`
  -- become equal exactly when an ideal `J i j` is killed, because `X` is separated.
  let e : Fin (m + 1) → (T ⟶ ∐ fun _ ↦ T) := Sigma.ι fun _ ↦ T
  choose J hJ_raw using fun i j ↦ hX.exists_ideal _ (X.map (η ≫ e i) y) (X.map (η ≫ e j) y)
  have hJ : ∀ (i j : Fin (m + 1)) (B' : CommAlg A) (φ : (∐ fun _ ↦ T) ⟶ B'),
      X.map (η ≫ Sigma.ι (fun _ ↦ T) i ≫ φ) y = X.map (η ≫ Sigma.ι (fun _ ↦ T) j ≫ φ) y ↔
        J i j ≤ RingHom.ker φ.hom := by
    simpa [e, ← X.map_comp_apply, -Functor.map_comp] using hJ_raw
  -- so the universal tuple over the quotient by all `J i j` lies in the fibre power
  let π : (∐ fun _ : Fin (m + 1) ↦ T) ⟶ of A ((↑(∐ fun _ ↦ T) : Type) ⧸ iSup (uncurry J)) :=
    ofHom (mkₐ A (iSup J.uncurry))
  refine ⟨_, ⟨fun i ↦ ⟨e i ≫ π⟩, fun i j ↦ ?_⟩, fun d x ↦ ?_⟩
  · exact (hJ i j _ π).mpr ((le_iSup J.uncurry (i, j)).trans mk_ker.ge)
  -- and every point `x` of the fibre power kills all `J i j`, so it factors through the quotient
  let σ : (∐ fun _ ↦ T) ⟶ ι.obj d := Limits.Sigma.desc fun i : Fin (m + 1) ↦ (x.val i).down
  have h_agree (i j : Fin (m + 1)) :
      X.map (η ≫ Sigma.ι (fun _ ↦ T) i ≫ σ) y = X.map (η ≫ Sigma.ι (fun _ ↦ T) j ≫ σ) y := by
    -- `using!`: the maps `pointMap y` and `reprMap η` unfold to `X.map` only by definition.
    simpa [σ, -Functor.map_comp] using! x.prop i j
  have h_kill : iSup J.uncurry ≤ RingHom.ker σ.hom :=
    iSup_le fun ⟨i, j⟩ ↦ (hJ i j (ι.obj d) σ).mp (h_agree i j)
  -- coordinate `i` of the factored tuple is `Sigma.ι i ≫ σ`, which is `x.val i`
  exact ⟨⟨ofHom (liftₐ _ _ h_kill)⟩, Subtype.ext <| funext fun i ↦
    congrArg ULift.up (Sigma.ι_desc (fun i ↦ (x.val i).down) i)⟩

/-- Let ι from C to A-algebras be fully faithful, and suppose that each A-algebra B with a point in
some ι(c) has one point through which all its points factor (`New.Variety.HasCoveringPoints`). Let
`f` be a family of maps `M N' n → N N' n`, indexed by functors `N'` from C to abelian groups and
degrees n. Suppose it satisfies the five and four lemmas like a map of contravariant δ-functors
(`New.Variety.Devissage`). If f is bijective in all degrees at ℤ[h_c] for every object c of C, then
it is so at ℤ[Y∘ι] for every affinely covered Y. Here Y is separated and has one point y ∈ Y(B) of
which every point of each Y(ι c) is an image (`New.Variety.IsAffinelyCovered`). -/
lemma IsAffinelyCovered.devissage_bijective {M N : C ⥤ Ab → ℕ → Type _}
    {f : (N' : C ⥤ Ab) → (n : ℕ) → M N' n → N N' n} (h : Devissage (D := C) (A := M) (B := N) f)
    (h_rep : ∀ c : C, AllBijective (f (freeAb.obj (reprBy c)))) (hY : IsAffinelyCovered ι Y) :
    AllBijective (f (freeAb.obj (ι ⋙ Y))) := by
  -- Induction on the number `r` of conditions in `BijectiveUpTo`, for all affinely covered `Y`.
  refine allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing Y with
  | zero => simp [BijectiveUpTo]
  | succ r ih =>
    obtain ⟨d, ⟨w⟩⟩ | h_empty := em (∃ d, Nonempty ((ι ⋙ Y).obj d))
    swap
    · -- without points, `freeAb.obj (ι ⋙ Y)` is zero
      have h_id_zero : 𝟙 (freeAb.obj (ι ⋙ Y)) = 0 :=
        freeAb.hom_ext fun d w ↦ (h_empty ⟨d, ⟨w⟩⟩).elim
      exact allBijective_iff_forall_bijectiveUpTo.mp (h.isClosedClass.1 _ h_id_zero) _
    -- cover `ι ⋙ Y` by a representable functor
    obtain ⟨hY_sep, B, y, hy⟩ := hY
    obtain ⟨c, ⟨η⟩, hη⟩ := HasCoveringPoints.exists_surjective_point B (hy d w).choose
    let q := reprMap η ≫ pointMap y
    let Q : Subfunctor (ι ⋙ Y) := range (ι.whiskerLeft q)
    -- the image `Q` is all of `ι ⋙ Y`, as every point of `Y` comes from `y` and `η`
    have h_iso : IsIso Q.ι := by
      refine Q.eq_top_iff_isIso.mp (top_unique fun d x _ ↦ ?_)
      obtain ⟨a, ha⟩ := (hy d).comp (hη d) x
      exact ⟨⟨ι.map a.down⟩, ha⟩
    -- Čech descent: `r + 1` conditions on the cover and `r` on its fibre powers give `r + 1` on the
    -- image, which is all of `ι ⋙ Y`
    have h_cover : AllBijective (f (freeAb.obj (ι ⋙ reprBy (ι.obj c)))) :=
      h.isClosedClass.freeAb_of_bijective _ (pointMap_id_bijective_of_fullyFaithful ι c) (h_rep c)
    have h_range : BijectiveUpTo (f (freeAb.obj Q.toFunctor)) (r + 1) :=
      cech_descent_step _ h.toStepwiseFourLemma (allBijective_iff_forall_bijectiveUpTo.mp h_cover _)
        fun m ↦ ih (isAffinelyCovered_cech hY_sep η y m)
    -- pass along the isomorphism from the image, whose kernel is zero
    have h_ker : AllBijective (f (kernel (freeAb.map Q.ι))) :=
      h.isClosedClass.1 _ ((isZero_kernel_of_mono _).eq_of_src _ _)
    exact h.bijectiveUpTo_quotient ⟨exact_kernel (freeAb.map Q.ι)⟩ h_range
      (allBijective_iff_forall_bijectiveUpTo.mp h_ker _)

/-- Let ι from C to A-algebras be fully faithful, and suppose each A-algebra B with a point in some
ι(c) has one point through which all its points factor (`New.Variety.HasCoveringPoints`). If Y is
affinely covered (`New.Variety.IsAffinelyCovered`), then ℤ[Y∘ι] has flat base change. -/
lemma IsAffinelyCovered.hasFlatBaseChange (hY : IsAffinelyCovered ι Y) :
    HasFlatBaseChange (freeAb (ι ⋙ Y)) := by
  simp_all [HasFlatBaseChange, devissage_bijective devissage
    HasBaseChange.baseChangeMap_bijective_freeAb_reprBy]

end TestCover

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and perfected blow-up charts,
and it shows that étale algebras lift along surjections and are perfect over a perfect base in which
p = 0. It also proves that a Laurent polynomial that is a polynomial both in T and in T⁻¹ is
constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.exists_etale_lift`: an étale algebra over a quotient of C lifts to an étale algebra
  over C.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

noncomputable section

/-! ## Constant Laurent polynomials -/
section LaurentConstant

open _root_.Polynomial _root_.LaurentPolynomial

/-- `H⁰(ℙ¹, 𝒪) = k`: if `P(T) = Q(T⁻¹)` as Laurent polynomials over the commutative ring `k`, then
`P` and `Q` are the same constant. -/
lemma New.Variety.eq_C_of_toLaurent_eq {k : Type} [CommRing k] (P Q : k[X])
    (hPQ : P.toLaurent = invert Q.toLaurent) :
    ∃ c : k, P = Polynomial.C c ∧ Q = Polynomial.C c := by
  -- `trunc` cuts off the negative powers of `T`: it returns `P` on the left side, and of the right
  -- side, with `Q` written as a sum of monomials, only the constant term of `Q` remains.
  have hP : P = .C (Q.coeff 0) := by
    rw [Q.as_sum_range] at hPQ
    simpa using congrArg trunc hPQ
  -- So `Q(T⁻¹) = P(T)` is that constant, and `Q ↦ Q(T⁻¹)` is injective.
  have hQ : Q = .C (Q.coeff 0) := by
    rw [← toLaurent_inj, ← invert.injective.eq_iff, ← hPQ, hP]
    simp
  exact ⟨Q.coeff 0, hP, hQ⟩

end LaurentConstant

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and blow-up charts

The category `New.Variety.PerfectAlg S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

section PerfectAlgebras

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.PerfectClosure _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AlgHom _root_.Polynomial _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.Function _root_.NeZero _root_.Algebra.TensorProduct _root_.CategoryTheory.ObjectProperty _root_.CharP

/-! ### Perfect algebras and Frobenius -/

/-- The full subcategory of commutative S-algebras on which x ↦ x^p is bijective. -/
abbrev PerfectAlg (S : Type) [CommRing S] [ThePrime p] : Type 1 :=
  FullSubcategory fun A : CommAlg S ↦ PerfectRing A p

variable {S : Type} [CommRing S] [ThePrime p]

/-- The underlying ring of a perfect S-algebra is perfect. -/
instance instPerfectRingCarrierObjCommAlg (b : PerfectAlg S) : PerfectRing b.obj p := b.property

/-- The functor from p-adic tests to perfect O^♭-algebras sending S to its tilt S^♭. -/
def PadicTest.perfectTilt : PadicTest ⥤ PerfectAlg OFlat :=
  ObjectProperty.lift _ tilt fun c ↦ c.isPerfectTorsionFree_tilt.1

/-- The prime p is zero in every O^♭-algebra, as O^♭ has characteristic p. -/
lemma natCast_eq_zero_of_algebra_oFlat [Algebra OFlat S] : (p : S) = 0 := by
  simp [← map_natCast (algebraMap OFlat S), cast_eq_zero]

lemma isReduced_of_perfectRing (h_perf : PerfectRing S p) : IsReduced S := by
  refine (isReduced_iff_pow_one_lt p out).2 fun x hx ↦ ?_
  exact h_perf.bijective_frobenius.injective (by simpa [ne] using hx)

open _root_.LaurentPolynomial hiding C

/-- Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
constant term: the map (P, Q) ↦ P(T) + T⁻¹ Q(T⁻¹) from S[X] × S[X] to S[T, T⁻¹] is surjective,
that is, H¹(ℙ¹, 𝒪) = 0. -/
lemma surjective_toLaurent_add_invert :
    Surjective fun ((P, Q) : S[X] × S[X]) ↦ P.toLaurent + invert (X * Q).toLaurent := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add u v hu hv =>
    obtain ⟨⟨P₁, Q₁⟩, rfl⟩ := hu
    obtain ⟨⟨P₂, Q₂⟩, rfl⟩ := hv
    exact ⟨(P₁ + P₂, Q₁ + Q₂), by simp [mul_add, add_add_add_comm]⟩
  | C_mul_T n a =>
    -- it remains to treat the monomials `a Tⁿ` and `a T⁻⁽ⁿ⁺¹⁾`
    obtain n | n := n
    · exact ⟨(monomial n a, 0), by simp⟩
    · exact ⟨(0, monomial n a), by simp [Int.negSucc_eq]⟩

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

omit [ThePrime p] in
lemma natCast_eq_zero_of_algebra (hp : (p : S) = 0) (B : Type) [CommRing B] [Algebra S B] :
    (p : B) = 0 := by
  rw [← map_natCast (algebraMap S B), hp, map_zero]

/-- For a prime `p` (fixed by the class `ThePrime p`) with `p = 0` in the commutative ring `S`, an
`S`-algebra `B` and an element `t ∈ B`, there is a perfection of `B/t`: a perfect `S`-algebra `c`
(one on which x ↦ x^p is bijective) with an `S`-algebra map `e : B → c` such that (a) every
`S`-algebra map `φ` from `B` to a perfect `S`-algebra with `φ t = 0` factors as `ψ ∘ e`; (b)
`e r = e s` implies `t ∣ r^{p^n} − s^{p^n}` for some `n`; (c) `e t = 0`; (d) every `y` in `c` has
some power `y^{p^n}` in the image of `e`. -/
lemma exists_perfection_quotient (hp : (p : S) = 0) (B : Type) [CommRing B] [Algebra S B] (t : B) :
    ∃ (c : PerfectAlg S) (e : B →ₐ[S] c.obj),
      (∀ {d : PerfectAlg S} (φ : B →ₐ[S] d.obj), φ t = 0 → ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp e = φ) ∧
      (∀ r s : B, e r = e s → ∃ n : ℕ, t ∣ r ^ p ^ n - s ^ p ^ n) ∧
      e t = 0 ∧
      ∀ y : c.obj, ∃ (n : ℕ) (r : B), e r = y ^ p ^ n := by
  let Q : Type := B ⧸ span ({t} : Set B)
  let π : B →ₐ[S] Q := Ideal.Quotient.mkₐ S (span {t})
  have h_ker (r : B) : π r = 0 ↔ t ∣ r := Ideal.Quotient.eq_zero_iff_dvd t r
  -- A map that kills `t` descends to the quotient `Q`.
  let descend {d : PerfectAlg S} (φ : B →ₐ[S] d.obj) (hφ : φ t = 0) : Q →ₐ[S] d.obj :=
    liftₐ (span {t}) φ ((RingHom.ker φ).span_singleton_le_iff_mem.2 hφ)
  obtain _ | _ := subsingleton_or_nontrivial Q
  · -- The zero ring is perfect, so `Q` itself will do, and `t` divides every element of `B`.
    exact ⟨⟨.of S Q, ⟨bijective_of_subsingleton _⟩⟩, π,
      fun φ hφ ↦ ⟨descend φ hφ, AlgHom.ext fun _ ↦ rfl⟩,
      fun r s _ ↦ ⟨0, (h_ker _).1 (Subsingleton.elim _ 0)⟩, (h_ker t).2 dvd_rfl,
      fun y ↦ ⟨0, 0, Subsingleton.elim (α := Q) _ _⟩⟩
  -- Otherwise take the perfect closure of `Q`; nonzero `S`-algebras have characteristic `p`.
  have h_charP (A : Type) [CommRing A] [Algebra S A] [Nontrivial A] : CharP A p :=
    (CharP.charP_iff_prime_eq_zero out).2 (natCast_eq_zero_of_algebra hp A)
  algebraize [(of Q p).comp (algebraMap S Q)]
  let ι : Q →ₐ[S] PerfectClosure Q p := ⟨of Q p, fun _ ↦ rfl⟩
  refine ⟨⟨.of S (PerfectClosure Q p), inferInstance⟩, ι.comp π, ?_, ?_, ?_, fun y ↦ ?_⟩
  · -- (a) This is the universal property of the perfect closure.
    intro d φ hφ
    obtain _ | _ := subsingleton_or_nontrivial d.obj
    · simp [nontriviality]
    obtain ⟨ψ, hψ⟩ : ∃ ψ : PerfectClosure Q p →+* d.obj, ψ.comp (of Q p) = descend φ hφ :=
      (lift Q p d.obj).symm.surjective _
    exact ⟨⟨ψ, fun s ↦ (RingHom.congr_fun hψ _).trans ((descend φ hφ).commutes s)⟩,
      AlgHom.ext fun b ↦ RingHom.congr_fun hψ (π b)⟩
  · -- (b) Two elements of `Q` have the same image iff an iterate of Frobenius identifies them.
    intro r s (hrs : of Q p (π r) = of Q p (π s))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, π r ^ p ^ n = π s ^ p ^ n := by
      simpa [of_apply, mk_eq_iff, iterate_frobenius] using hrs
    exact ⟨n, (h_ker _).1 (by simp [hn])⟩
  · simp [(h_ker t).2 dvd_rfl]
  · -- (d) The perfect closure is purely inseparable over `Q`.
    obtain ⟨n, q, hq⟩ := (isPRadical Q p).pow_mem' y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨n, r, hq⟩

/-! ### Tensor products and blow-up charts -/

/-- The relation f = g T in terms of T⁻¹: (g - f T⁻¹) = -(f - g T) T⁻¹. -/
lemma invert_toLaurent_C_sub_C_mul_X {R : Type} [CommRing R] (f g : R) :
    invert (C g - C f * X).toLaurent = -(C f - C g * X).toLaurent * T (-1) := by
  have h_inv : (T 1 * T (-1) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  simp only [map_sub, map_mul, toLaurent_C, toLaurent_X, invert_C, invert_T]
  linear_combination -LaurentPolynomial.C g * h_inv

/-- If P(T) - Q(T⁻¹) = (f - g T)(U(T) + T⁻¹ V(T⁻¹)), then P - (f - g X) U and Q - (g - f X) V are
the same constant. -/
lemma exists_C_of_toLaurent_sub_invert_eq {R : Type} [CommRing R] (f g : R) (P Q U V : R[X])
    (h_eq : P.toLaurent - invert Q.toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1))) :
    ∃ c : R, P - (C f - C g * X) * U = C c ∧ Q - (C g - C f * X) * V = C c := by
  refine eq_C_of_toLaurent_eq _ _ ?_
  calc (P - (C f - C g * X) * U).toLaurent
      = P.toLaurent - (C f - C g * X).toLaurent * U.toLaurent := by rw [map_sub, map_mul]
    _ = invert Q.toLaurent - invert (C g - C f * X).toLaurent * invert V.toLaurent := by
        rw [invert_toLaurent_C_sub_C_mul_X]
        linear_combination h_eq
    _ = invert (Q - (C g - C f * X) * V).toLaurent := by simp only [map_sub, map_mul]

/-- If p = 0 in S, every S-algebra k that is a field maps injectively to a perfect S-algebra. -/
lemma exists_injective_algHom_perfect (hp : (p : S) = 0) (k : Type) [Field k] [Algebra S k] :
    ∃ (K : PerfectAlg S) (η : k →ₐ[S] K.obj), Injective η := by
  -- The perfection of `k = k/0` will do: an element of its kernel is nilpotent, so zero.
  obtain ⟨K, η, -, h_ker, -⟩ := exists_perfection_quotient hp k 0
  refine ⟨K, η, (injective_iff_map_eq_zero η).2 fun u hu ↦ ?_⟩
  obtain ⟨n, hn⟩ := h_ker u 0 (by rw [hu, map_zero])
  exact eq_zero_of_pow_eq_zero (n := p ^ n) (by simpa [ne] using hn)

lemma bijective_pow_prime_pow (A : PerfectAlg S) (n : ℕ) : Bijective fun x : A.obj ↦ x ^ p ^ n :=
  (A.property.pow _ p n).bijective_frobenius

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let B, B₁, B₂, B₀ be perfect S-algebras with maps E₁ : B[X] → B₁, E₂ : B[X] → B₂ and
E₀ : B[T, T⁻¹] → B₀. Suppose E₀ kills f - g T, maps B[X] → B₀ that kill f - g X factor through E₁,
and those that kill g - f X factor through E₂. Then X ↦ T and X ↦ T⁻¹ induce maps j₁ : B₁ → B₀ and
j₂ : B₂ → B₀. -/
lemma exists_blowup_gluing_maps {B B₁ B₂ B₀ : PerfectAlg S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (h_rel : E₀ (C f - C g * X).toLaurent = 0)
    (h_lift₁ : ∀ φ : B.obj[X] →ₐ[S] B₀.obj, φ (C f - C g * X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] B₀.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ φ : B.obj[X] →ₐ[S] B₀.obj, φ (C g - C f * X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] B₀.obj, ψ.comp E₂ = φ) :
    ∃ (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj),
      (∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent) ∧
      ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent) := by
  obtain ⟨j₁, hj₁⟩ := h_lift₁ (E₀.comp ⟨toLaurent, by simp⟩) h_rel
  obtain ⟨j₂, hj₂⟩ := h_lift₂ (E₀.comp ⟨.comp invert.toRingHom toLaurent, by simp⟩)
    (show E₀ (invert (C g - C f * X).toLaurent) = 0 by
      simp [invert_toLaurent_C_sub_C_mul_X, h_rel, -map_sub])
  exact ⟨j₁, j₂, AlgHom.congr_fun hj₁, AlgHom.congr_fun hj₂⟩

/-- Let p = 0 in S and B, B₁, B₂, B₀ be perfect S-algebras. Let E₁, E₂ map B[X] to B₁, B₂, let E₀
map B[T, T⁻¹] to B₀, and let j₁, j₂ map B₁, B₂ to B₀ with j₁ (E₁ P) = E₀ (P(T)) and
j₂ (E₂ P) = E₀ (P(T⁻¹)). If every element of B₀ has a p^n-th power in the image of E₀, then
(y, z) ↦ j₁ y - j₂ z maps onto B₀. -/
lemma surjective_blowup_difference (hp : (p : S) = 0) {B B₁ B₂ B₀ : PerfectAlg S}
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_root : ∀ w : B₀.obj, ∃ (n : ℕ) (r : B.obj[T;T⁻¹]), E₀ r = w ^ p ^ n) :
    Surjective (j₁.toLinearMap.coprod (-j₂.toLinearMap)) := by
  intro w
  -- `w ^ p ^ n` is the image of `P(T) + T⁻¹ Q(T⁻¹)`; take roots of both terms.
  obtain ⟨n, r, hw⟩ := h_root w
  obtain ⟨⟨P, Q⟩, rfl⟩ := surjective_toLaurent_add_invert r
  obtain ⟨y, hy⟩ : ∃ y, y ^ p ^ n = E₁ P := (bijective_pow_prime_pow B₁ n).surjective _
  obtain ⟨z, hz⟩ : ∃ z, z ^ p ^ n = E₂ (X * Q) := (bijective_pow_prime_pow B₂ n).surjective _
  refine ⟨(y, -z), (bijective_pow_prime_pow B₀ n).injective ?_⟩
  calc j₁.toLinearMap.coprod (-j₂.toLinearMap) (y, -z) ^ p ^ n
      = j₁ y ^ p ^ n + j₂ z ^ p ^ n := by
        simp [add_pow_prime_pow_eq out, natCast_eq_zero_of_algebra hp]
    _ = j₁ (E₁ P) + j₂ (E₂ (X * Q)) := by rw [← map_pow, ← map_pow, hy, hz]
    _ = w ^ p ^ n := by rw [hj₁, hj₂, ← hw, map_add]

/-- Let B, B₁, B₂, B₀ be perfect S-algebras (x ↦ x^p is bijective on them). Let E₁, E₂ map B[X] to
B₁, B₂, let E₀ map B[T, T⁻¹] to B₀, and let j₁, j₂ satisfy j₁ (E₁ P) = E₀ (P(T)) and j₂ (E₂ P) = E₀
(P(T⁻¹)). Suppose E₁, E₂ kill f - g X, respectively g - f X, every element of B₁, B₂ has a p^n-th
power in the image of E₁, E₂, and elements with the same image under E₀ have p^n-th powers congruent
modulo f - g T. Then y in B₁ and z in B₂ with j₁ y = j₂ z are E₁ r and E₂ r for one constant r in
B. -/
lemma exists_eq_of_blowup_glue_eq {B B₁ B₂ B₀ : PerfectAlg S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_rel₁ : E₁ (C f - C g * X) = 0) (h_rel₂ : E₂ (C g - C f * X) = 0)
    (h_root₁ : ∀ y : B₁.obj, ∃ (n : ℕ) (P : B.obj[X]), E₁ P = y ^ p ^ n)
    (h_root₂ : ∀ z : B₂.obj, ∃ (n : ℕ) (Q : B.obj[X]), E₂ Q = z ^ p ^ n)
    (h_ker₀ : ∀ r s : B.obj[T;T⁻¹], E₀ r = E₀ s →
      ∃ n : ℕ, (C f - C g * X).toLaurent ∣ r ^ p ^ n - s ^ p ^ n)
    {y : B₁.obj} {z : B₂.obj} (hyz : j₁ y = j₂ z) :
    ∃ r : B.obj, E₁ (C r) = y ∧ E₂ (C r) = z := by
  -- Powers of `y` and `z` are images of polynomials, and some powers of these differ in
  -- `B[T, T⁻¹]` by a multiple of `f - g T`.
  obtain ⟨n, P, hP⟩ := h_root₁ y
  obtain ⟨m, Q, hQ⟩ := h_root₂ (z ^ p ^ n)
  have h_same : E₀ (P.toLaurent ^ p ^ m) = E₀ (invert Q.toLaurent) := by
    simp [← hj₁, ← hj₂, hP, hQ, hyz]
  obtain ⟨N, W, hW⟩ := h_ker₀ _ _ h_same
  obtain ⟨⟨U, V⟩, rfl⟩ := surjective_toLaurent_add_invert W
  -- As `(f - g T) T⁻¹ = -(g - f T⁻¹)`, the polynomials corrected by multiples of the relations
  -- agree as Laurent polynomials, so both are one constant `c`. Its root maps to `(y, z)`.
  have h_diff : ((P ^ p ^ m) ^ p ^ N).toLaurent - invert (Q ^ p ^ N).toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1)) := by
    simpa using hW
  obtain ⟨c, hPc, hQc⟩ := exists_C_of_toLaurent_sub_invert_eq f g _ _ U V h_diff
  obtain ⟨r, rfl⟩ : ∃ r, r ^ p ^ (n + m + N) = c := (bijective_pow_prime_pow B _).surjective c
  have hy : E₁ (C r) ^ p ^ (n + m + N) = y ^ p ^ (n + m + N) := by
    simpa [hP, h_rel₁, pow_add, pow_mul] using (congrArg E₁ hPc).symm
  have hz : E₂ (C r) ^ p ^ (n + m + N) = z ^ p ^ (n + m + N) := by
    simpa [hQ, h_rel₂, pow_add, pow_mul] using (congrArg E₂ hQc).symm
  exact ⟨r, (bijective_pow_prime_pow B₁ _).injective hy,
    (bijective_pow_prime_pow B₂ _).injective hz⟩

/-- Let p = 0 in S. Suppose maps from B[X] to perfect S-algebras that kill f - g X factor through
E₁ : B[X] → B₁, and those that kill g - f X factor through E₂ : B[X] → B₂. Then every point
a : B → k of B in a field becomes, after some injective map η from k to a perfect S-algebra, a
point that factors through B → B₁ × B₂. -/
lemma exists_factor_through_blowup_charts (hp : (p : S) = 0) {B B₁ B₂ : PerfectAlg S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (h_lift₁ : ∀ {K : PerfectAlg S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C f - C g * X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] K.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ {K : PerfectAlg S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C g - C f * X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] K.obj, ψ.comp E₂ = φ)
    (k : Type) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k) :
    ∃ (K : PerfectAlg S) (η : k →ₐ[S] K.obj) (ψ : (B₁.obj × B₂.obj) →ₐ[S] K.obj),
      Injective η ∧ ψ.comp ((E₁.comp CAlgHom).prod (E₂.comp CAlgHom)) = η.comp a := by
  obtain ⟨K, η, hη⟩ := exists_injective_algHom_perfect hp k
  -- In `k` either `g ∣ f` or `f ∣ g`, so the point `η ∘ a` of `B` lifts to a chart.
  obtain ⟨w, hw | hw⟩ := ValuationRing.cond (a g) (a f)
  · obtain ⟨ψ, hψ⟩ := h_lift₁ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.fst S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩
  · obtain ⟨ψ, hψ⟩ := h_lift₂ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.snd S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.New.Variety.IsCohomEquiv end GRHReadable.New.Variety.IsCohomEquiv
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Almost coefficients, v-descent for perfect algebras and acyclicity of tilt points

The tilt O♭ (`New.Period.OFlat`) has maximal ideal 𝔪 (`New.Variety.MaxIdealFlat`) and contains p♭
(`New.Variety.pFlat`); N is an O♭-module killed by p♭. The coefficient functor
`New.Variety.almostCoeff N` sends an O♭-algebra b to b ⊗ N ⊗ 𝔪, a case of
`New.Variety.tensorCoeff`.
For these coefficients, a map of perfect O♭-algebras that is onto on points in tilts of tests is a
cover. By Čech descent, the points of a perfect algebra in tilts are acyclic. Auxiliary results
treat 𝔪² = 𝔪 and Witt vectors of O♭-algebras.

## Main definitions and results

* `New.Variety.isCover_of_points`: if p^♭ kills N, a map b → b' of perfect O^♭-algebras that is onto
  on points with values in tilts of tests is a cover (`New.Variety.IsCover`) for the coefficients
  D ↦ D ⊗ N ⊗ 𝔪.
* `New.Variety.isAcyclicAt_perfectTilt`: for N killed by p♭, the points of a perfect O♭-algebra in
  tilts of tests are acyclic (`New.Variety.IsAcyclicAt`) for the coefficients b ↦ b ⊗ N ⊗ 𝔪. This
  holds on the category of perfect O♭-algebras.
* `New.Variety.isAcyclicOnPerfect_almostCoeff`: the same on all O♭-algebras, for b perfect.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Variety.moduleCoeff`, `New.Variety.tensorWith`: A functor Φ to S-modules regarded as
  coefficients for cohomology, and M ⊗_S Φ for an S-module M.
* `New.Variety.pFlat`: The element p^♭ = ξ mod p of O^♭ = A_inf/p, the zeroth Witt coefficient of
  the generator ξ of the kernel of θ.
* `New.Variety.PadicTest`: A non-empty family of cells (`New.Variety.IsCell`) with a ring map from
  O_C = `New.OC` to their product; `TiltRing` is the tilt of the product.

## Relation to the literature

Known result: Almost acyclicity of the structure sheaf for the v-topology. The statement holds for
any perfect algebra over the tilt of O_C, as cohomology on products of complete absolutely
integrally closed valuation rings modulo p♭, with the maximal ideal put into the coefficients so
that the result is exact. The proof passes to a valuation ring. Source: P. Scholze, Étale cohomology
of diamonds, arXiv 1709.07343 (2017), Theorem 8.7, Proposition 8.8; for perfect rings B. Bhatt, P.
Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017), Theorem 4.1;
points argument O. Gabber, S. Kelly, Points in algebraic geometry, J. Pure Appl. Algebra 219 (2015),
Theorem 2.3.
-/

noncomputable section

namespace New.Variety

/-!
## Almost coefficient functors and idempotence of 𝔪

`New.Variety.MaxIdealFlat.exists_smul_eq` is a sharp form of 𝔪² = 𝔪: every element of 𝔪 is s • k
with k in 𝔪 and s nilpotent modulo a given t ≠ 0.
-/

section AlmostCoefficients

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period

variable {p : ℕ} [ThePrime p]

/-- For an O^♭-module M, the functor B ↦ B ⊗_{O^♭} M from commutative O^♭-algebras to
O^♭-modules. -/
noncomputable abbrev tensorCoeff (M : ModuleCat OFlat) : CommAlg OFlat ⥤ ModuleCat OFlat :=
  asModules (𝟭 (CommAlg OFlat)) ⋙ MonoidalCategory.tensorRight M

end AlmostCoefficients

/-!
## The zeroth Witt coefficient and p-torsion-freeness

An O^♭-algebra b is an algebra over A_inf = W(O^♭) through the zeroth Witt coefficient.
-/

/-!
## v-descent for almost coefficients

* Suppose a relative class z with coefficients E ⊗ D ⊗ N ⊗ 𝔪 is nonzero, of least degree. It is
  pushed along maps E → E' (`New.Variety.tensorPush`) and stays nonzero up to a valuation ring V
  (`New.Variety.exists_maximal_tensorPush_ne_zero`,
  `New.Variety.exists_perfect_valuationRing_factor`);
* `New.Variety.exists_faithfullyFlat_padicTest`, `New.Variety.tensorPush_quotient_ne_zero`: to a
  quotient of V over which the tilt of a test is faithfully flat;
* `New.Variety.faithfullyFlat_descent`: there it vanishes, as this point of b lifts to b'.

`New.Variety.PerfectAlg` S is the category of perfect S-algebras, `New.Variety.H` K F n is Ext^n(K,
F) for functors to abelian groups, and `New.Variety.relFreeAb` U = ℤ[Y]/ℤ[U], for a subfunctor U of
Y, gives relative cohomology. For an object X, h_X = Hom(X, −).
-/

section VDescent

open _root_.RingHom hiding mk
open _root_.LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.Function _root_.GRHReadable.New.Period _root_.ValuationRing _root_.Module _root_.NeZero _root_.Algebra _root_.TensorProduct.Algebra _root_.Ideal.Algebra _root_.ULift _root_.IsLocalRing _root_.Module.IsLocalRing _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.HasBaseChange _root_.Filter _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MonoidalCategory _root_.Module.Flat _root_.WittVector _root_.AlgHom
open _root_.ModuleCat hiding ofHom

variable {p : ℕ} [ThePrime p] {S M : Type}
  {M' M'' V A : Type _} [CommRing S] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [CommRing V] [CommRing A]
  (N : Type) [AddCommGroup N] [Module OFlat N] [Algebra OFlat S] [Module S M] [Module S M']
  [Module S M''] {a b d : PerfectAlg S} (φ : b ⟶ d) {C : Type 1} [Category C]
  {K : AbFunctor C} {n : ℕ} {Φ : C ⥤ ModuleCat S} {z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n}
  {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

/-! ### Two facts of commutative algebra over O^♭ -/

attribute [local instance] GRHReadable.New.Variety.instIsScalarTower_solutions
lemma coeffMap_id : coeffMap (𝟙 Φ) = 𝟙 (moduleCoeff Φ) :=
  rfl

lemma tensorCoeffMap_id :
    tensorCoeffMap Φ (LinearMap.id : M →ₗ[S] M) = 𝟙 (Φ ⋙ tensorWith S M) :=
  congrArg Φ.whiskerLeft ((curriedTensor (ModuleCat S)).map_id (ModuleCat.of S M))

/-- Let M → M' → M'' → 0 be exact via f, g, with f ⊗ Φ(A) injective for every object A of C. If
H^m(K, M'' ⊗ Φ) = 0 for all m < n, then classes z and y in H^n(K, M ⊗ Φ) with the same image under
`tensorPush f` are equal. -/
lemma eq_of_tensorPush_eq {y : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n} (h_exact : Exact f g)
    (h_surj : Surjective g) (h_inj : ∀ A : C, Function.Injective (f.rTensor (Φ A)))
    (h_vanish : ∀ m < n, Subsingleton (H K (moduleCoeff (Φ ⋙ tensorWith S M'')) m)) :
    tensorPush f z = tensorPush f y → z = y := by
  -- The sequence of coefficients `0 → M ⊗ Φ → M' ⊗ Φ → M'' ⊗ Φ → 0` is short exact.
  obtain ⟨_, h_short⟩ := shortExact_of_app
    (α := whiskerRight (tensorCoeffMap Φ f) (forget₂ (ModuleCat S) Ab))
    (g := whiskerRight (tensorCoeffMap Φ g) (forget₂ (ModuleCat S) Ab)) h_inj
    (fun A ↦ rTensor_exact (Φ.obj A) h_exact h_surj) fun A ↦ rTensor_surjective (Φ.obj A) h_surj
  -- In its long exact sequence the third terms vanish below degree `n`, so the first map is
  -- injective in degree `n`.
  intro h_eq
  exact (LongExactSeq.covariant
      (h_short.map_of_exact ((whiskeringRight C _ _).obj AddCommGrpCat.uliftFunctor))
      K).f_injective_of_g_surjective (fun m hm x ↦ ⟨0, (h_vanish m hm).elim _ x⟩) h_eq

/-- For a map φ: b → d of perfect S-algebras, the functor D ↦ ℤ[Hom(b,D)]/ℤ[maps that factor
through φ] from perfect S-algebras to abelian groups. -/
abbrev relFreeAbOfHom : PerfectAlg S ⥤ Ab := relFreeAb (Subfunctor.range (reprMap φ))

instance (priority := low) instAlgebraCarrierObjCommAlgPerfectRing [Algebra V S] : Algebra V a.obj := .compHom _ (algebraMap V S)

instance instIsScalarTowerCarrierObjCommAlgPerfectRing [Algebra V S] : IsScalarTower V S a.obj := .of_compHom ..

variable {N}

/-! ### Reduction to valuation rings -/

/-- For a map φ: b → d of perfect S-algebras, the ring d regarded as a perfect b-algebra through
φ. -/
def perfectAlgAlong {b d : PerfectAlg S} (φ : b ⟶ d) : PerfectAlg b.obj :=
  letI : Algebra b.obj d.obj := φ.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of b.obj d.obj, d.property⟩

end VDescent

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

section AlmostAcyclic

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.freeAb _root_.CategoryTheory.Category _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Variety.IsCohomEquiv _root_.TensorProduct.Eqv

variable {C C' D : Type 1} [Category C] [Category C'] [Category D]
  {F : AbFunctor C} {F' : AbFunctor C'} {G : AbFunctor D} {p : ℕ} [ThePrime p]
  {N : Type} [AddCommGroup N] [Module OFlat N]

/-- Let `c` and `c'` compare the coefficients `F` on `C` and `F'` on `C'` with the same coefficients
`G` on `D`, and let `u` and `v` map a functor `Y` on `D` to the points of `B` and of `B'`. A point
`y` of `Y A` gives maps `F B → G A` and `F' B' → G A`; suppose that they agree through a bijection
`γ : F B → F' B'`. If `c` is bijective along `u`, then `c'` is bijective along `v`. -/
lemma Comparison.IsBijective.transfer {Y : D ⥤ Type 1} {B : C} {B' : C'}
    {c : Comparison F G} {c' : Comparison F' G}
    {u : Y ⟶ c.functor ⋙ reprBy B} {v : Y ⟶ c'.functor ⋙ reprBy B'}
    (hc : c.IsBijective (freeAbMap u)) {γ : F.obj B → F'.obj B'} (hγ : Bijective γ)
    (h_compat : ∀ (A : D) (y : Y.obj A) (x : F.obj B),
      c.coeffHom A (F.map (u A y).down x) = c'.coeffHom A (F'.map (v A y).down (γ x))) :
    c'.IsBijective (freeAbMap v) := by
  -- By `isBijective_reprBy_iff` each side says that the higher cohomology of `Y` in `G` vanishes
  -- and that the map `homOfValue` from the value of the functor to the sections is bijective.
  have h_sec : ⇑(c.homOfValue u) = c'.homOfValue v ∘ γ :=
    funext fun x ↦ hom_ext (by simp [homOfValue_app, h_compat])
  rwa [isBijective_reprBy_iff, h_sec, hγ.of_comp_iff, ← isBijective_reprBy_iff] at hc

/-- For every perfect O^♭-algebra b, the functor S ↦ Hom(b, S^♭) on p-adic tests, with coefficients
S ↦ F(S^♭), has cohomology F(b), in degree 0. -/
abbrev IsAcyclicOnPerfect (F : AbFunctor (CommAlg OFlat)) : Prop :=
  ∀ (b : CommAlg OFlat) [PerfectRing b p], IsAcyclicAt tilt F b

end AlmostAcyclic

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²

Let `c` be a p-adic test with ring R = `c.ProdRing`, a product of valuation rings over O_C. Put K =
R[1/p] (`New.Variety.PadicTest.GenericRing`) and B = W(R♭)[1/p]/(ker θ)², where θ is Fontaine's map.
Since p is not a zero divisor in R, the map R → K is injective. B is a square-zero extension of K by
K, and the map ℚ̄_p → K lifts uniquely to B over ℤ_p. Both constructions are functorial in `c`.

## Main definitions and results

* `New.Variety.genericOver`, `New.Variety.thickeningOver`: `c ↦ K` and `c ↦ B` as functors to
  `k`-algebras.
* `New.Variety.thickeningOver.exact_mulMu_proj`: `0 → K → B → K → 0` is exact; the first map comes
  from multiplication by `μ` (`New.Period.mu`).
* `New.Variety.exists_periodAlg_iso_genericAlg`, `New.Variety.hasZariskiDescent_genericOver`: `K` as
  a completed tensor product; Zariski descent.

Notions from other files:
* `New.Variety.PadicTest.TiltRing`: The tilt R♭, the inverse limit of R/p along Frobenius.
* `New.Period.Ainf`: The ring A_inf of p-typical Witt vectors over the tilt O♭ of O_C.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

/-! ## The ring R[1/p] and injectivity of R → R[1/p] -/

namespace New.Variety.PadicTest

variable {p : ℕ} [ThePrime p] (c : PadicTest)

/-- The ring R[1/p] obtained by inverting p in the ring R of a p-adic test. -/
abbrev GenericRing : Type := Localization.Away (p : c.ProdRing)

/-- The map `R → R[1/p]` is injective: an element of the ring `R` of a p-adic test that becomes
zero in `R[1/p]` is zero, since `p` is not a zero divisor in `R`. -/
lemma eq_zero_of_algebraMap_genericRing (x : c.ProdRing)
    (hx : algebraMap c.ProdRing c.GenericRing x = 0) :
    x = 0 := by
  -- A power of `p` kills `x`, and `p` is not a zero divisor of `c.ProdRing`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : c.ProdRing) ^ n * x = p ^ n * 0 :=
    IsLocalization.Away.exists_of_eq (p : c.ProdRing) (hx.trans (map_zero _).symm)
  exact c.isLeftRegular_p.pow n hn

end New.Variety.PadicTest

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.IsLocalization _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Variety.PadicTest _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.Quot _root_.Algebra.FormallySmooth _root_.RingHom.FormallySmooth _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified

/-- The field k has characteristic zero and comes with an embedding in Q̄_p, the algebraic
closure of ℚ_p, for the fixed prime p. -/
class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends ThePrime p,
  Algebra k (PadicAlgCl p), CharZero k

section

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- The ℂ_p-algebra structure on R[1/p] of a p-adic test with ring R, induced from its structure map
O_C → R by inverting p. It is introduced through a choice, so that its definition does not
unfold. -/
instance algebraGenericRing : ∀ c : PadicTest, Algebra ℂ_[p] c.GenericRing :=
  (@exists_eq _ (map _ ·.structureMap (powers_le_comap_powers p _) |>.toAlgebra)).choose

/-- For a p-adic test c with ring R, the structure map ℂ_p → K = R[1/p]. -/
def genericStructureMap : ℂ_[p] →+* c.GenericRing := algebraMap ℂ_[p] c.GenericRing

/-- On `O_C`, the structure map `ℂ_p → R[1/p]` is the structure map `O_C → R` of the test followed
by `R → R[1/p]`. -/
lemma genericStructureMap_coe (x : OC) :
    c.genericStructureMap x.val = algebraMap ((i : c.Index) → c.Cell i) c.GenericRing
      (c.structureMap x) := by
  -- The algebra structure is defined through a choice, so the proof opens that choice.
  simpa +instances [genericStructureMap, algebraGenericRing] using! map_eq ..

variable {c} {d : PadicTest} (f : c ⟶ d)

/-! ### Maps induced by a morphism of tests -/

/-- For a morphism of p-adic tests with rings R, R', the induced ℂ_p-algebra map
R[1/p] → R'[1/p]. -/
def mapGeneric : c.GenericRing →ₐ[ℂ_[p]] d.GenericRing where
  toRingHom := IsLocalization.map d.GenericRing f.1 (powers_le_comap_powers p f.toRingHom)
  commutes' _ := by
    simp +instances [algebraMap_toAlgebra, algebraGenericRing, IsLocalization.map_map]
    congr
    exact f.comp_algebraMap

/-- `mapGeneric f` extends the map `f : R → R'` of the rings of the tests. -/
lemma mapGeneric_algebraMap (x : c.ProdRing) :
    mapGeneric f (algebraMap c.ProdRing c.GenericRing x) =
      algebraMap d.ProdRing d.GenericRing (f.toRingHom x) :=
  lift_eq ..

/-! ### The functors `c ↦ c.GenericRing` and `c ↦ c.Thickening` -/

/-- The functor sending a p-adic test with ring R to R[1/p], as a ℂ_p-algebra. -/
def genericAlg : PadicTest ⥤ CommAlg ℂ_[p] where
  obj c := CommAlgCat.of ℂ_[p] c.GenericRing
  map f := ofHom (mapGeneric f)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext IsLocalization.map_id)
  map_comp := by aesop (add simp [mapGeneric, IsLocalization.map_map])

/-- The functor from p-adic tests to test rings (`TestRing`: commutative rings with the test
property, which passes from R to R[1/p]) sending a test with ring R to R[1/p]. -/
def genericTest : PadicTest ⥤ TestRing :=
  -- The maps are written out, so that the kernel compares a test with its twists without
  -- unfolding `genericAlg`.
  ObjectProperty.lift _
    { genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) CommRingCat with
      obj := _,
      map f := CommRingCat.ofHom (mapGeneric f).1 }
    fun c ↦ c.isTest.localization

end PadicTest

/-! ### Comparison with completed tensor products, and Zariski descent -/

end

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

/-- `ℂ_p` is a `k`-algebra through `k → ℚ̄_p → ℂ_p`. -/
instance instAlgebraPadicComplex_solutions : Algebra k ℂ_[p] := .restrictScalars k (PadicAlgCl p) _

/-- For a field k with an embedding in Q̄_p, the functor sending a p-adic test with ring R to
R[1/p], as a k-algebra. -/
def genericOver : PadicTest ⥤ CommAlg k := genericAlg ⋙ restrictAlg k ℂ_[p]

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.ToricTower
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
namespace GRHReadable.New.Variety.TimesBNat end GRHReadable.New.Variety.TimesBNat
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Wang sequence on C × Bℕ, lines, and root systems of units via periodic sequences

Write Bℕ for the one-object category of the monoid ℕ. A functor on C × Bℕ (`New.Variety.TimesBNat`)
is a functor Y on C with an endomorphism γ. Its cohomology plays the part of that of the homotopy
quotient by γ. Cohomology is Hⁿ(Y, F) = Extⁿ(ℤ[Y], F) in functors to abelian groups. Y is a line
over a functor U on C (`New.Variety.IsLine`) if a map from Y to U is bijective on cohomology. Root
systems of a unit are defined on O_C-algebras, twisted by the character s ↦ (ε^s)^♯. For a unit `v`
of a `p`-adic test (`New.Variety.PadicTest`: its ring `ProdRing` is a product of cells `Cell j`,
`TiltRing` is its tilt, and `algFunctor` sends it to `ProdRing` as an O_C-algebra), they form a line
for the coefficients `tilt ⋙ moduleCoeff (tensorCoeff M)`, provided `moduleCoeff (tensorCoeff M)` is
acyclic on perfect rings (`New.Variety.IsAcyclicOnPerfect`). This is proved by representing them,
through tilting, by the ring of periodic sequences. There the twist becomes the shift.

## Main definitions and results

* `New.Variety.TimesBNat.shortExact_wangComplex`: the short exact sequence
  0 → ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] → 0 (`New.Variety.TimesBNat.wangComplex`;
  `New.Variety.TimesBNat.shortExact_induced` is the same with the two maps written out). Its long
  exact sequence is the Wang sequence, since Y × ℕ on C × Bℕ has the cohomology of Y on C
  (`New.Variety.TimesBNat.isLine_fst`).
* `New.Variety.IsLine.of_acyclic`: a criterion for Y to be a line over a representable functor
  Hom(A, −), in terms of the kernel and cokernel of γ - 1 on coefficients
  (`New.Variety.KoszulExact`).
* `New.Variety.compatibleRoots`: A ↦ characters ℚ≥0 → A, that is, elements with a compatible system
  of n-th roots for all n ≥ 1.
* `New.Variety.CompatibleRootsAreLines`: the property of coefficients F and a functor ψ to
  O_C-algebras that the root systems of every unit of every ψ(A) form a line (`New.Variety.IsLine`)
  over Hom(A, −).
* `New.Variety.periodicSeq.koszulExact_shift`: in characteristic `p`, the constants contain the
  kernel of the shift minus the identity, and this map is onto (`New.Variety.KoszulExact`). This
  also holds after tensoring with a module.
* `New.Variety.PadicTest.isLine_compatibleRoots`: if `moduleCoeff (tensorCoeff M)` is acyclic on
  perfect rings (`New.Variety.IsAcyclicOnPerfect`), root systems of `v` have flat base change
  (`New.Variety.HasFlatBaseChange`) and form a line (`New.Variety.IsLine`) for the coefficients
  `tilt ⋙ moduleCoeff (tensorCoeff M)`.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.

## Relation to the literature

Known result: Faltings' toric towers and their Koszul complexes. Here the variables are treated one
at a time, and the discrete monoid generated by one automorphism replaces continuous cohomology of
Z_p^d, so that Wang sequences replace the Koszul complex. Source: P. Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5; Bhatt, Morrow, Scholze
2018, Lemma 7.3; Stacks project, tag 0EBS; G. Faltings, p-adic Hodge theory, J. Amer. Math. Soc. 1
(1988).
-/

noncomputable section

/-!
## Homotopy quotients on C × Bℕ, the Wang sequence and lines

`IsBijective (.restrict φ F) (freeAbMap u)` says that Hⁿ(Y, F) → Hⁿ(Y', F ∘ φ) along u : Y' → Y ∘ φ
is bijective for all n.
-/

section WangSequence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.FreeAbelianGroup _root_.AddCommGrpCat

namespace New.Variety

variable (C : Type 1) {C' : Type 1} [Category C] [Category C'] {F : AbFunctor C} {F' : AbFunctor C'}
  {U : C ⥤ Type 1}

/-- For a category C, the product category C × Bℕ, where Bℕ is the one-object category whose
endomorphism monoid is the additive natural numbers. -/
abbrev TimesBNat : Type 1 := C × SingleObj (Multiplicative ℕ)

/-- The projection functor from the product category C × Bℕ to its first factor C. -/
abbrev TimesBNat.fst : TimesBNat C ⥤ C := .mk (·.1) (·.1)

/-- The functor C → C × Bℕ sending an object A to (A, ∗) and a morphism f to (f, identity). -/
abbrev TimesBNat.incl : C ⥤ TimesBNat C where
  obj X := (X, ⟨⟩)
  map f := (f, 𝟙 _)

open _root_.GRHReadable.New.Variety.TimesBNat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.freeAb _root_.CategoryTheory.ShortComplex _root_.GRHReadable.New.Variety.LongExactSeq _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.AddChar _root_.AddChar

variable {C} (Y : TimesBNat C ⥤ Type 1)

/-- The set-valued functor on C × Bℕ with value ℕ at every object, on which morphisms of C act
trivially and k in Bℕ acts by adding k. -/
abbrev TimesBNat.natWithShift : TimesBNat C ⥤ Type 1 :=
  { obj X := X.2, map f := f.2 } ⋙ uliftCoyoneda ⟨⟨⟩⟩

/-- For a set-valued functor Y on C × Bℕ, the additive character of ℕ sending k to the endomorphism
of the restriction of Y to C given at A by Y(id_A, k). -/
def TimesBNat.shiftEnd : AddChar ℕ (End (incl C ⋙ Y)) :=
  toMonoidHomEquiv.invFun ((Y.curryObj.flip.mapEnd _).comp (SingleObj.toEnd _).toMonoidHom)

/-! ### Criteria for a bijection on cohomology -/

variable {Y} (F) in
/-- For Y on C × Bℕ, U on C and a map a from Y to U (with ℕ acting trivially on U), the property
that Hⁿ(U, F) → Hⁿ(Y, F) is bijective for all n, the coefficients F being pulled back to C × Bℕ. -/
abbrev IsLine (a : Y ⟶ TimesBNat.fst C ⋙ U) : Prop := IsBijective (.restrict _ F) (freeAbMap a)

/-- For a set-valued functor X on C, the projection X(A) × ℕ → X(A) induces bijections from
Hⁿ(X, F) to the cohomology of X × ℕ on C × Bℕ, ℕ acting by translation, with coefficients F
pulled back. -/
lemma TimesBNat.isLine_fst {X : C ⥤ Type 1} :
    IsLine F (SemiCartesianMonoidalCategory.fst (fst C ⋙ X) natWithShift) := by
  -- Above a point `y` of `X` at `A`, the point `(y, 0)` of `X × ℕ` at `(A, ⋆)` is universal:
  -- a point `(x, k)` above `X.map f y` is its image under `(f, k)` and under no other map over `f`.
  refine HasUniversalPoints.isBijective fun (A : C) (y : X.obj A) ↦
    ⟨(A, ⟨⟩), (y, ⟨.zero⟩), 𝟙 A, (X.map_id_apply A y).symm, ?_, ?_⟩
  · rintro D ⟨x, ⟨k⟩⟩ f hf
    refine ⟨(f, k), ⟨Prod.ext hf.symm rfl, Category.id_comp f⟩, ?_⟩
    rintro ⟨g₁, g₂⟩ ⟨h_image, h_comp⟩
    -- the second coordinate of the image of `(y, 0)` is `0` shifted by `g₂`, which is `g₂`
    have h_snd : g₂ = k := congrArg (fun p ↦ p.snd.down) h_image
    have h_fst : g₁ = f := by simpa using h_comp
    rw [h_fst, h_snd]
  · -- the coefficients are pulled back along the identity of `A`
    simpa [Function.id_def] using bijective_id

/-- The retraction in the Wang sequence at one object, for a map `t` of a set `X` to itself: it
sends `(x, 0)` to `0` and `(x, k + 1)` to its value at `(t x, k)` minus `(x, k)`. -/
def wangRetraction {X : Type 1} (t : X → X) : ℕ → X → FreeAbelianGroup (X × ULift.{1} ℕ)
  | 0, _ => 0
  | k + 1, x => wangRetraction t k (t x) - of (x, ⟨k⟩)

/-- The maps `(x, k) ↦ γ^k x` from `Y × ℕ` to `Y`, with `γ = shiftEnd Y 1`, are natural on
C × Bℕ: a map `(f, j)` sends `(x, k)` to `(Y(f, 0) x, k + j)`, and `Y(f, j) ∘ γ^k` is
`γ^(k + j) ∘ Y(f, 0)`. -/
lemma TimesBNat.shiftEnd_naturality {D D' : TimesBNat C} (f : D ⟶ D') :
    (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).map f ≫
        (↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D'.1 x.1 :
          (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).obj D' ⟶ Y.obj D') =
      (↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1 :
          (fst C ⋙ incl C ⋙ Y ⊗ natWithShift).obj D ⟶ Y.obj D) ≫ Y.map f := by
  ext ⟨x, ⟨k⟩⟩
  -- `Y` maps the commuting square `(f.1, 𝟙) ≫ (𝟙, k ≫ f.2) = (𝟙, k) ≫ f` of C × Bℕ to a commuting
  -- square of maps; at the point `x` it is the claim.
  have h_sq : CommSq ((f.1, 𝟙 _) : (D.1, ⟨⟩) ⟶ (D'.1, ⟨⟩)) ((𝟙 D.1, k) : (D.1, ⟨⟩) ⟶ D)
      ((𝟙 D'.1, k ≫ f.2) : (D'.1, ⟨⟩) ⟶ D') f := ⟨Prod.ext (by simp) (Category.id_comp _)⟩
  exact ConcreteCategory.congr_hom (Y.map_commSq h_sq).w x

/-- For Y on C × Bℕ with endomorphism γ, the sequence 0 → ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] → 0 is short
exact. Here Y × ℕ is the product of the restriction of Y to C, pulled back to C × Bℕ, with
`New.Variety.TimesBNat.natWithShift`; the first map is (x, k) ↦ (γ x, k) - (x, k + 1), the second is
(x, k) ↦ γ^k x, and `w` is the proof that their composite is zero. -/
lemma TimesBNat.shortExact_induced :
    ∃ w, ShortExact (ShortComplex.mk
      (X₂ := freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift)) (X₃ := freeAb.obj Y)
      -- the first map, `(x, k) ↦ (γ x, k) - (x, k + 1)`
      (Sub.sub (freeAb.map ((fst C).whiskerLeft (shiftEnd Y 1).asHom ▷ natWithShift))
        (freeAb.map ((fst C ⋙ incl C ⋙ Y) ◁ { app _ := ↾ULift.map.{_, _, 1, 1} Nat.succ })))
      -- the second map, `(x, k) ↦ γ^k x`
      (freeAb.map ⟨fun D : TimesBNat C ↦ ↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1,
        fun _ _ f ↦ shiftEnd_naturality Y f⟩)
      w) := by
  -- With `t = shiftEnd Y 1` the maps are `(x, k) ↦ (t x, k) - (x, k + 1)` and `(x, k) ↦ tᵏ x`. The
  -- sequence splits at each object `A`.
  have h_at (A : C) : ∃ w, ShortExact
      ⟨ofHom (map (Prod.map ((shiftEnd Y 1).asHom.app A) id) -
          map (Prod.map id (ULift.map.{_, _, 1, 1} .succ))),
        ofHom (map fun (x, ⟨k⟩) ↦ (shiftEnd Y k).asHom.app A x), w⟩ := by
    -- The retraction is `(x, k) ↦ wangRetraction t k x`; the section is `x ↦ (x, 0)`.
    refine ⟨?_, Splitting.shortExact
      { r := ofHom (lift fun (x, ⟨k⟩) ↦ wangRetraction ((shiftEnd Y 1).asHom.app A) k x)
        s := ofHom (map fun x ↦ (x, ⟨0⟩)), f_r := ?_, s_g := ?_, id := ?_ }⟩
    · -- the composite of the two maps is zero
      ext ⟨x, ⟨k⟩⟩
      simp [map_add_eq_mul]
    · -- the retraction is a left inverse of the first map
      ext ⟨x, ⟨k⟩⟩
      simp [wangRetraction]
    · -- the section is a right inverse of the second map
      ext
      simp
    · -- the retraction and the section split the middle term
      ext ⟨x, ⟨k⟩⟩
      induction k generalizing x with
      | zero => simp [wangRetraction]
      | succ k ih =>
        -- The claim at `(x, k + 1)` is the claim at `(t x, k)`, rearranged.
        simp [wangRetraction, map_add_eq_mul] at ih ⊢
        linear_combination (norm := abel1) ih ((shiftEnd Y 1).asHom.app A x)
  -- Exactness of functors is tested object by object.
  choose w h_short using h_at
  exact shortExact_of_app (fun A ↦ (h_short A.1).ab_injective_f)
    (fun A ↦ exact_of_shortComplex_exact (h_short A.1).exact) fun A ↦ (h_short A.1).ab_surjective_g

/-- The first map of the Wang sequence, ℤ[Y × ℕ] → ℤ[Y × ℕ], `(x, k) ↦ (γ x, k) - (x, k + 1)` with
`γ = shiftEnd Y 1`. Here Y × ℕ is the restriction of Y to C, pulled back to C × Bℕ, times
`New.Variety.TimesBNat.natWithShift`. -/
def TimesBNat.wangSub :
    freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) ⟶
      freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) :=
  freeAb.map ((fst C).whiskerLeft (shiftEnd Y 1).asHom ▷ natWithShift) -
    freeAb.map ((fst C ⋙ incl C ⋙ Y) ◁ ({ app _ := ↾ULift.map.{_, _, 1, 1} Nat.succ } :
      (natWithShift : TimesBNat C ⥤ Type 1) ⟶ natWithShift))

/-- The second map of the Wang sequence, ℤ[Y × ℕ] → ℤ[Y], `(x, k) ↦ γ^k x` with
`γ = shiftEnd Y 1`. -/
def TimesBNat.wangPow : freeAb.obj ((fst C ⋙ incl C ⋙ Y) ⊗ natWithShift) ⟶ freeAb.obj Y :=
  freeAb.map ⟨fun D ↦ ↾fun x ↦ (shiftEnd Y x.2.down).asHom.app D.1 x.1,
    fun _ _ f ↦ shiftEnd_naturality Y f⟩

/-- The two maps of the Wang sequence compose to zero, as `γ^k (γ x) = γ^(k + 1) x`. -/
lemma TimesBNat.wangSub_comp_wangPow : wangSub Y ≫ wangPow Y = 0 :=
  (shortExact_induced Y).fst

/-- The Wang sequence ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] (`wangSub`, then `wangPow`), a short complex of
functors from C × Bℕ to abelian groups. -/
abbrev TimesBNat.wangComplex : ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{1}) :=
  .mk (wangSub Y) (wangPow Y) (wangSub_comp_wangPow Y)

/-- For Y on C × Bℕ with endomorphism γ, the Wang sequence 0 → ℤ[Y × ℕ] → ℤ[Y × ℕ] → ℤ[Y] → 0 is
short exact (`wangComplex`): the first map is `(x, k) ↦ (γ x, k) - (x, k + 1)`, the second
`(x, k) ↦ γ^k x`. -/
lemma TimesBNat.shortExact_wangComplex : (wangComplex Y).ShortExact :=
  (shortExact_induced Y).snd

/-- The map i is injective, every fixed point of g lies in its image, and z ↦ g(z) − z is onto. -/
abbrev KoszulExact {A : Sort*} {B : Type*} [Sub B] (i : A → B) (g : B → B) : Prop :=
  Injective i ∧ fixedPoints g ⊆ Set.range i ∧ Surjective (g - id)

end New.Variety

end WangSequence

namespace New.Variety

/-!
## Compatible root systems twisted by ε

`New.Period.epsPow` is the chosen homomorphism s ↦ ε^s from ℚ to the tilt O^♭ of O_C. The symbol ♯
is Mathlib's `PreTilt.untilt`.

* `New.Variety.compatibleRoots.atOne`: the value at 1. The twist does not change it, since ε^♯ = 1.
-/

section RootSystems

open _root_.GRHReadable.New.Variety.TimesBNat _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Period _root_.PreTilt _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.CategoryTheory.SingleObj

variable {p : ℕ} [ThePrime p]

/-- The character s ↦ ε^s of ℚ≥0 with values in O^♭, the restriction of the chosen character
`New.Period.epsPow` of ℚ. -/
abbrev epsPowNNRat : Multiplicative ℚ≥0 →* OFlat :=
  epsPow.comp NNRat.coeHom.toAddMonoidHom.toMultiplicative

/-- The functor sending a commutative O_C-algebra to its underlying set, lifted to an arbitrary
universe. -/
abbrev underlyingSet.{u} : CommAlg OC ⥤ Type u := forget (CommAlg OC) ⋙ uliftFunctor.{u}

/-- The functor on (O_C-algebras) × Bℕ sending A to the monoid homomorphisms χ from (ℚ≥0, +) to
(A, ·). A map (f, k) from A to B sends χ to η^k · (f ∘ χ), where η is the character s ↦ (ε^s)^♯
read in B. -/
def compatibleRoots : TimesBNat (CommAlg OC) ⥤ Type 1 where
  obj A := ULift (Multiplicative ℚ≥0 →* A.1)
  -- a map `(f, k)` pushes a character forward along `f`, then multiplies it `k` times by
  -- the character `a ↦ (ε ^ a)^♯`
  map {_ B} f := ↾fun χ ↦
    ⟨(fun φ ↦ (algebraMap OC B.1).1.comp (untilt.comp epsPowNNRat) * φ)^[f.2.toAdd]
      (MonoidHom.comp f.1.hom χ.1)⟩
  map_id _ := by
    ext
    simp [id_as_one]
  map_comp _ _ := by
    ext
    simp [comp_as_mul, toAdd_mul (α := ℕ), pow_add, mul_assoc]

/-- The natural map, on O_C-algebras times Bℕ, sending a character ℚ≥0 → A to its value at 1. -/
def compatibleRoots.atOne : compatibleRoots ⟶ TimesBNat.fst (CommAlg OC) ⋙ underlyingSet where
  app _ := ↾fun χ ↦ ⟨χ.1 (Multiplicative.ofAdd 1)⟩
  naturality A B f := by
    -- the twist `η` does not change the value at `1`: there it is the untilt of `ε`, which is `1`
    ext χ
    let η : Multiplicative ℚ≥0 →* B.1 := (algebraMap OC B.1).1.comp (untilt.comp epsPowNNRat)
    change ULift.up ((η * ·)^[f.2.toAdd] (MonoidHom.comp f.1.hom χ.1) (.ofAdd 1)) =
      ⟨f.1.hom (χ.1 (.ofAdd 1))⟩
    simp [η]

variable {C : Type 1} [Category C] (F : AbFunctor C) (ψ : C ⥤ CommAlg OC)

/-- Let ψ be a functor from C to O_C-algebras and y a point of ψ(A). This is the functor on C × Bℕ,
the fibre product (`fibreProd`) of `compatibleRoots.atOne` along ψ with the point `pointMap y`,
sending B to the pairs of a character w : ℚ≥0 → ψ(B) and a map f : A → B with w(1) = ψ(f)(y). Such a
w is a system of roots of the image of y. -/
abbrev compatibleRootsAt {A : C} (y : (ψ ⋙ underlyingSet).obj A) :
    C × SingleObj (Multiplicative ℕ) ⥤ Type 1 :=
  fibreProd ((ψ.prod (𝟭 (SingleObj (Multiplicative ℕ)))).whiskerLeft compatibleRoots.atOne)
    ((TimesBNat.fst C).whiskerLeft (pointMap (Y := ψ ⋙ underlyingSet) (A := A) y))

/-- For every object A and unit y of ψ(A), the root systems of y (`New.Variety.compatibleRootsAt`)
form a line over Hom(A, −). That is, the projection to Hom(A, −) is bijective on cohomology with
coefficients F. -/
abbrev CompatibleRootsAreLines : Prop :=
  ∀ (A : C) (y : (ψ ⋙ underlyingSet) A), IsUnit y.down →
    IsLine F (Y := compatibleRootsAt ψ y) (fibreProd.snd ..)

end RootSystems

/-!
## Periodic sequences and root systems of a unit of a test

A root system of a unit `v` of a `p`-adic test (`New.Variety.PadicTest`) is a character of `ℚ≥0`
with value `v` at `1`.

* `New.Variety.periodicSeq.koszulExact_shift`: the constants contain the kernel of the shift minus
  the identity, and this map is onto.
* `New.Variety.periodicSeq.existsUnique_hom`: the universal property, over one domain.
* `New.Variety.PadicTest.isLine_compatibleRoots`: the root systems of a unit have flat base change
  and form a line.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

attribute [instance] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-! ### Periods and crystalline cocycles -/

/-! ### Weil pairs and potentially crystalline representations -/

/-- The element `y` of `ℂ_p ⊗ T` (over `ℤ_p`) has Hodge–Tate weight `u`:
`(j(g) ⊗ ρ(g)) y = χ(j(g)) ^ (-u) • y` for all `g` in `Γ`, with `χ` the cyclotomic character. -/
def _root_.GRHReadable.New.HasHodgeTateWeight (y : ℂ_[p] ⊗[ℤ_[p]] T) : Prop :=
  ∀ g : Γ,
    tensorAction ℂ_[p] (toGp g) (ρ g) y = ((cyclotomicGp (toGp g) ^ (-u) : ℤ_[p]ˣ) : ℤ_[p]) • y

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.PEL end GRHReadable.New.PEL
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# PEL data, the adelic Riemann form and theta coordinates of polarised period maps

Let `E` be a CM field with ring of integers `𝓞 E`. The file sets up the PEL data for the moduli
problem of abelian schemes with an action of `𝓞 E`. It studies polarised period maps
`x : New.ThetaTori.PeriodMap` for such data `D`. With `T = D.dualTorsion` the kernel of the
polarisation, of odd order, and `L = D.lagrangian ≤ T` Lagrangian, the file constructs lattices over
groups of torsion classes and canonical theta coordinates `θ_t` for `t ∈ T`.

## Main definitions and results

* `New.PEL`: the data (rank, polarization type, level, theta structure) and their numerical
  conditions. `New.PEL.levelTorsion` is the torsion of the level.
* `New.PEL.HasClassLaws`: the laws required of the class of the embedding line bundle.
* `New.ThetaTori.PeriodMap`: a period map onto a complex vector space, with a polarisation whose
  Riemann form pulls back to `New.Variety.polarisationForm`.
* `New.Variety.fourierChar_polarisationForm`: if `gᴴ β g = a · 1`, its exponential is a value of
  `New.ψf` in the coordinates of `g`.
* `New.ThetaTori.PeriodMap.latticeOver`: the lattice in `V` over a group `S` of torsion classes.
  `New.ThetaTori.PeriodMap.periodLattice` is the lattice for `S = 0`, and its dual for the Riemann
  form is the lattice over `T` (`New.ThetaTori.PeriodMap.dualLattice_periodLattice`).
* `New.ThetaTori.PeriodMap.thetaCoord`: for `t ∈ T`, the normalised translate `θ_t` by a lift of `t`
  of the theta function `New.ThetaTori.PeriodMap.lagrangianTheta` for the
  lattice over `L`. That theta function is unique up to a scalar.
* `New.ThetaTori.PeriodMap.formSpan_eq_normBall`,
  `New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`: at a valuation of good reduction, the forms
  of degree `r^j` in the `θ_t` fill a ball of theta functions. The `θ_t` have no common zero.

Notions from other files:
* `New.ψf`: the standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Variety.toRealVectors`: the additive map E^n → (∏_v C)^n applying the CM-type embedding
  x ↦ (Φ_v(x))_v to each coordinate.
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with
  f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L.
* `New.RealComplexForm.thetaShift`, `New.ThetaTori.normalizedShift`: the twisted translation
  f ↦ exp(−B(a,z) − B(a,a)/2)·f(z + a), and the same divided by the multiplier at a.
* `New.AdelicTorsion`, `New.Variety.frameTorsionClass`: the torsion O_E-module (𝔸_f / Ô)ⁿ of
  n-tuples of finite adeles of E modulo integral ones (an adelic model of (E / O_E)ⁿ), and the
  O_E-linear map sending y in Eⁿ to the class of the adelic vector g⁻¹y in it.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert`
and `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

/-!
## PEL data, good primes and the class laws of a line bundle

* `New.PEL.IsGoodAt`: the ideals of `𝓞 E` at which the data are good.

`star` is complex conjugation, and `New.Pic` is written additively.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.New.Variety _root_.Submodule _root_.GRHReadable.New.Variety.ThetaNull

variable {E : Type} [Field E] [CMBase E] {m : Type} [Fintype m]

variable (E)

namespace PEL

variable {E} (D : PEL E)

/-- `T` is finite, as its order is odd and so nonzero. -/
instance instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion : Finite D.dualTorsion := Nat.finite_of_card_ne_zero D.odd_card.pos.ne'

end PEL

end New

/-!
## The Riemann form on rational vectors and its adelic character value

* `New.Variety.polarisationForm`: the form `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)`.
-/

/-!
## Lattices of polarised period maps and the theta coordinates θ_t

* `New.ThetaTori.ThetaTorus`: period maps on which `𝓞 E` acts by the standard diagonal maps.

The multiplier `New.ThetaTori.PeriodMap.multiplier` is `χ(u) = exp (π i e(β₁ u, u))`, with `e` the
Riemann form of `x.automorphyForm` and `β₁ = D.rescaledBeta`, for which `β₁ + β̄₁ = 1`. The phase
`x.automorphyForm.riemannPhase u w` is exp(2πi·e(u, w)).
-/

namespace New

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

namespace ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

lemma torsionLift_mem_latticeOver : x.torsionLift s ∈ x.latticeOver D.dualTorsion := by
  simp [torsionLift]

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.LieExponential
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponential of compact commutative Lie groups and uniformisation of abelian varieties

The complex points `New.ComplexPoint A` of a scheme `A` over ℂ carry the classical topology. Here
`A` is an object of `Over (Spec ℂ)`, and a point is a morphism from `Spec ℂ` over it. A smooth
scheme has holomorphic charts, and a projective variety has compact complex points. For an abelian
variety A with a projective embedding (`New.LineBundle.IsProjEmbedding`), the group A(ℂ) is
therefore compact and commutative with a holomorphic chart at 0. An exponential map exists for any
such group, and it gives a uniformisation of A by ℂᵈ, where d is the dimension of A.

## Main definitions and results

* `New.exists_lie_exponential` constructs the exponential map of a compact commutative group with a
  chart at `0` in which addition is complex analytic. The value at `v` is a limit of `n • ψ (v / n)`
  along an ultrafilter on `ℕ`, which exists by compactness; no differential equation is solved.
* `New.exists_holomorphic_chart`: a smooth scheme has a holomorphic chart at every complex point.
* `New.LineBundle.IsProjEmbedding.compactSpace_complexPoint`: the complex points of a projective
  variety are compact.
* `New.LineBundle.IsProjEmbedding.nonempty_uniformisation`: an abelian variety of dimension d is
  uniformised by ℂᵈ.

Notions from other files:
* `New.IsFullRankLattice L`: the `ℤ`-submodule `L` of `V` is discrete and spans `V` over `ℝ`. Here
  `V` is a `FinComplexSpace`, that is, a finite-dimensional complex normed space.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.Uniformisation`: a surjective homomorphism from a complex vector space V to the complex
  points of A, with kernel a lattice, holomorphic and immersive, through which homomorphisms
  holomorphic at 0 factor ℂ-linearly.
* `New.LineBundle.IsProjEmbedding`: The linear system N embeds the proper scheme X in projective
  space: points in one chart with the same affine coordinates and the same base point are equal.
* `New.HasGermAt`: For each open U of X containing φ(w₀) and each f regular on U: φ(w) lies in U for
  w near w₀, and the function f∘φ satisfies Q. `New.HolomorphicAt` is the case where Q is
  analyticity at w₀.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

/-! ## The exponential map of a compact commutative complex Lie group -/

/-! ## Classical topology, charts, compactness and uniformisation -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Topology _root_.GRHReadable.New.PointFn _root_.GRHReadable.New.ProjSpace _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.Function _root_.AnalyticAt _root_.TopologicalSpace _root_.ContinuousLinearMap.HasRightInverse _root_.ContinuousLinearEquiv _root_.MvPolynomial

attribute [local instance low] Fintype.ofFinite

variable {A : Over (Spec (CommRingCat.of ℂ))} {T : Type*} {ι : Type} {d : ℕ}
  {t₀ : T} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N : LineBundle A.left ι}

lemma concreteCategory_hom_eq_hom {R S : CommRingCat} (f : R ⟶ S) :
    ConcreteCategory.hom f = f.hom :=
  rfl

end New
end GRHReadable
end


