-- Prove2me | Definitions.hex_e3.hex_b5.Def_GRHReadableT012
-- name    : GRHReadableT012
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:17:37.598852+00:00
-- url     : https://prove2.me/theorems/e3b5977c-04c5-50c1-a482-d5a121071b35
-- title:
--   Definitions bundle GRHReadableT012 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 127 declarations of that development: 23 definitions, 6 inductive types or structures, 3 instances and 95 theorems. The definitions and types are `GRHReadable.New.HasConstFunctions`, `GRHReadable.New.IsAdditive`, `GRHReadable.New.IsBadPrime`, `GRHReadable.New.IsIsogeny`, `GRHReadable.New.IsPrimeWithTwistZero`, `GRHReadable.New.ProjSpace.hyperplaneBundle`, `GRHReadable.New.TwoGridPath.Turn`, `GRHReadable.New.TwoGridPath.squares`, `GRHReadable.New.Variety.ComesFromPoints`, `GRHReadable.New.Variety.Envelope.IsSolution`, `GRHReadable.New.Variety.Envelope.IsSolutionClosed`, `GRHReadable.New.Variety.Envelope.SolutionName`, `GRHReadable.New.Variety.HodgeH.scale`, `GRHReadable.New.Variety.HodgeTest.baseProj`, `GRHReadable.New.Variety.HodgeTest.formBasis`, `GRHReadable.New.Variety.HodgeTest.scaleModule`, `GRHReadable.New.Variety.HodgeTest.withIndex`, `GRHReadable.New.Variety.IsFilteredColimit`, `GRHReadable.New.Variety.IsFiniteKernelRing`, `GRHReadable.New.Variety.ResiduePlace`, `GRHReadable.New.Variety.ResiduePlace.PlaceField`, `GRHReadable.New.Variety.ResiduePlace.denominator`, `GRHReadable.New.Variety.ResiduePlace.fractionGraph`, `GRHReadable.New.Variety.ResiduePlace.numerator`, `GRHReadable.New.Variety.ResiduePlace.prodValuationRing`, `GRHReadable.New.Variety.ResiduePlace.projHom`, `GRHReadable.New.Variety.ResiduePlace.toFieldProd`, `GRHReadable.New.Variety.zeroPoints`, `GRHReadable.New.regularL`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.LineCount`, `Lib.Adelic.Unitary.Defs`, `Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth`, `Lib.Analytic.QuadraticTwist`, `Lib.Cohomology.Etale.Basic`, `Lib.Cohomology.Etale.BijectiveComparisons`, `Lib.Cohomology.Etale.DenseSubfunctors`, `Lib.Cohomology.Etale.FilteredLimits`, `Lib.Cohomology.Hodge.CupProduct`, `Lib.Cohomology.Hodge.Site`, `Lib.Cohomology.ProperBaseChange.PlaceSpace`, `Lib.Cyclotomic.Voronoi`, `Lib.General.Algebra.MultivariatePolynomials`, `Lib.General.Geometry.DenseComplexPoints`, `Lib.General.Geometry.EtaleCharts`, `Lib.General.Geometry.GeometricPoints`, `Lib.General.Geometry.LineBundles`, `Lib.General.Geometry.ProjectiveSpace`, `Lib.Shimura.AbelianScheme.Basic`, `Lib.Shimura.ComplexTheta.AppellHumbertData`, `Lib.Speed`, `New.Determinant.AuxiliaryForms.GridPaths`.
--
--   **Imports.** It imports the bundles `GRHReadableT000`, `GRHReadableT001`, `GRHReadableT002`, `GRHReadableT003` and `GRHReadableT004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT020` and `GRHReadableT021`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_46.hex_33.Def_GRHReadableT000
import Definitions.hex_df.hex_e9.Def_GRHReadableT001
import Definitions.hex_bb.hex_fc.Def_GRHReadableT002
import Definitions.hex_7a.hex_e0.Def_GRHReadableT003
import Definitions.hex_33.hex_91.Def_GRHReadableT004

section
-- module Solutions.GRHReadable.Lib.Speed
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Speed settings

The three settings of this file make instance search and `simp` faster in all files of the
development. They add no axiom, and no proof relies on them: with this file emptied, the other files
still compile, more slowly.
-/

-- Instance search tries these instances late (the default priority is 1000). Tried early,
-- they start long searches that fail.
attribute [instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass  
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral

-- These lemmas leave the default `simp` set of every importing file. They match very many terms
-- and then fail on a side condition. Tagging a lemma in both directions erases both, and, unlike
-- `attribute [-simp]`, the effect passes to importers. The reversed tags last one command only,
-- so the warning about their head symbols does not apply.
set_option warning.simp.varHead false in
attribute [simp ←, simp] Matrix.conjTranspose_eq_transpose_of_trivial MonoidHom.CompTriple.comp_eq
  LinearMap.identityMapOfZeroModuleIsZero LowerAdjoint.closure_le_closed_iff_le smul_left_cancel_iff
  PartialOrder.mkOfAddGroupCone_le_iff mul_cancel_left_mem_nonZeroDivisors IsAddKleinFour.card_four'
  MeasureTheory.lintegral_of_isEmpty PartialOrder.mkOfGroupCone_le_iff Nat.card_eq_zero_of_infinite
  IsRegular.smul_eq_zero_iff_right
  Unitary.star_mul_self_of_mem Representation.isTrivial_def inv_mul_cancel_of_invertible bot_eq_one'
  EmbeddingLike.map_eq_one_iff Submodule.smul_coe_torsionBy Valuation.IsUniformizer.val star_trivial
  SetLike.GradeZero.coe_ofNat Associates.coe_unit_eq_one inv_mul_cancel_comm_assoc nsmul_eq_zero_iff
  SetLike.GradeZero.coe_mul RingHomCompTriple.comp_eq Finset.Ioc_eq_empty_of_le Finset.univ_eq_empty
  IsRegular.smul_right_inj IsAddKleinFour.card_four RootPairing.indexNeg_neg BooleanRing.mul_add_mul
  Submodule.smul_mem_iff' IsKleinFour.card_four' Nat.sub_eq_zero_of_le IsUnit.inv_mul_cancel
  IsUnit.mul_inv_cancel GroupWithZero.dvd_iff Ring.inverse_non_unit ciSup_of_not_bddAbove tsum_empty
  inv_mul_cancel_comm mul_inv_cancel_comm Set.iInter_of_empty CharP.cast_eq_zero IsEmpty.exists_iff
  IsMin.finsetIio_eq Set.Icc_eq_empty RCLike.star_def map_one_eq_zero inf_of_le_right inf_of_le_left
  FunLike.coe_mul Nat.card_unique map_inv_eq_map map_neg_eq_map nhds_discrete smul_left_inj norm_map
  RKHS.coe_smul tsum_comp_neg Nat.sub_self conj_trivial bot_eq_zero'

/-- Many `simp` lemmas have a hypothesis `[IsEmpty α]`. When instance search does not find it,
`simp` tries to prove it. This lemma ends the attempt at once. -/
@[simp 1001]
lemma New.isEmpty_iff_isVoid (α : Sort*) : IsEmpty α ↔ IsVoid α := .rfl
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineCount
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lines and hyperplanes over a field

This file describes the stabilisers in `GL_n` of the line of a basis vector `e_i` and of the
complementary coordinate hyperplane. Over a finite field it counts the linear forms with value `1`
at `e_i`, and those with value `1` both at `e_i` and at a vector off its line. It shows that `0`
is a simple root of the characteristic polynomial of a matrix of block shape `(0 ∗; 0 g')`
with `g'` invertible.

Notions from other files:
* `parabolic lev`: the subgroup of `GL_n` of the matrices `g` with `g a b = 0` whenever
  `lev b < lev a`. The two stabilisers use level functions with values in `Prop`, ordered by
  implication.

## Relation to the literature

Standard linear algebra.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

/-! ### Stabilisers and counts -/

attribute [local instance] Prop.linearOrder

section Field

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {g h : GL n F}

/-- An element lies in `parabolic lev` exactly when its matrix is block triangular for `lev`. -/
lemma mem_parabolic_iff_blockTriangular {α : Type} [LinearOrder α] {lev : n → α} :
    g ∈ parabolic lev ↔ (g : Matrix n n F).BlockTriangular lev :=
  Iff.rfl

/-- An element `g` lies in `parabolic (· ≠ i)`, the block triangular matrices for the levels
`(· ≠ i)`, exactly when `g j i = 0` for all `j ≠ i`: the group is the stabiliser of the line of
`e_i`. -/
lemma mem_parabolic_ne : g ∈ parabolic (· ≠ i) ↔ ∀ j ≠ i, g j i = 0 := by
  rw [mem_parabolic_iff_blockTriangular]
  refine ⟨fun hg j hj ↦ hg (prop_lt_iff_not_and.2 ⟨not_not.2 rfl, hj⟩), fun hg a b h_lt ↦ ?_⟩
  obtain ⟨rfl, ha⟩ : b = i ∧ a ≠ i := by simpa [prop_lt_iff_not_and] using h_lt
  exact hg a ha

/-- The elements `g` and `h` have the same left coset of `parabolic (· ≠ i)`, the stabiliser of
the line of `e_i`, exactly when `h e_i` lies on the line of `g e_i`. -/
lemma inv_mul_mem_parabolic_ne :
    g⁻¹ * h ∈ parabolic (· ≠ i) ↔
      ∃ c : F, (h : Matrix n n F).col i = c • (g : Matrix n n F).col i := by
  have h_col (j : n) : (g⁻¹ * h) j i = ((g⁻¹ : GL n F) *ᵥ (h : Matrix n n F).col i) j := by
    simp [mul_apply, mulVec, dotProduct]
  simp only [mem_parabolic_ne, h_col, ← exists_eq_smul_single_iff]
  refine exists_congr fun c ↦ ?_
  rw [← mulVec_single_one (g : Matrix n n F), ← mulVec_smul]
  exact ⟨fun h_eq ↦ by simp [← h_eq, mulVec_mulVec],
    fun h_eq ↦ by simp [h_eq, mulVec_mulVec]⟩

end Field

/-! ### Matrices that keep a line -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

This file defines unitary groups over the adeles of a CM field `E`, with signs `s` at the infinite
places. `New.Gf` is the finite adelic unitary group of the identity form, `New.stdLevel` is its
integral subgroup K_0, and `New.G` is the product G_∞ × G_f. A level is an open subgroup of K_0.
Given a CM type of `E` (`CMType E`, which fixes a complex embedding at each infinite place), a
hermitian space with a point is a form J over E together with an adelic matrix x such that xᴴJx is
diag(s) at the infinite places and 1 at the finite ones; it yields a rational subgroup and a
lattice. The mass is defined for the standard space, where J = 1 and x = 1.

Notions from earlier files:
* `𝔸 E`, `𝔸f E`: the adeles of `E` and its finite adeles; `Ô E`: the integral finite adeles;
  `toAdele : E →+* 𝔸 E` is the embedding of E in its adeles.
* `LocField w`, `LocInt w`: the completion E_w at a finite place w and its ring of integers;
  `evalAt w` takes a finite adele to its component at w.
* `U J`: the group of invertible matrices g with gᴴJg = J.
* `intGL n O`: the matrices in GL_n(R) that, with their inverses, have entries in the subring O;
  `congruenceGL M e`: those of them whose rows e(i) are congruent to rows of 1 modulo M.
* `star w`: the complex conjugate of a finite place w; w is split (`IsSplit`) if `star w ≠ w`.
  `star` on finite adeles is complex conjugation, and `conjLoc h : E_u →+* E_w` is the map it
  induces when `star u = w`.

## Main definitions and results

* `New.Gf`: the finite adelic unitary group G_f.
* `New.G`: the adelic unitary group G = G_∞ × G_f.
* `New.mass`: the mass of the genus of O_E^l.

## Relation to the literature

Known; see `Lib.Adelic.Unitary.WeakApproximation` and `Lib.Adelic.Witt.IwasawaDecomposition` for
sources.
-/

noncomputable section

section SpaceDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

/-! ### The local and adelic groups -/

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

instance instPolishSpaceGeneralLinearGroup𝔸f : PolishSpace (GL n (𝔸f E)) where

end

attribute [local simp] G.adeleMatrix

/-! ### Hermitian spaces with a point -/

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
attribute [-instance] _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Growth of Dirichlet L-functions near the line `re s = 1`

Let `χ` be a character modulo `N`, and let `𝖿_χ(s)` (`regularL χ s`) be `L(s, χ)`, times
`(s - 1) / s` if `χ` is principal. Partial summation gives `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in
`re s ≥ 1 / 2`, and the three-lines theorem improves this to `|𝖿_χ(s)| ≤ l²` for `re s ≥ 1 - 1 / l`
and `|s| ≤ 3 e^l`, whenever `l ≥ 10¹⁰` and `N ≤ e^l`.

Notions from other files:
* `entireL χ`: the entire function equal to `L(s, χ)` if `χ` is not principal, and to the
  continuation of `(s - 1) L(s, χ)` if it is.

## Relation to the literature

Known result: the bound `L(s, χ) ≪ log (N |s|)` near `re s = 1` and away from the pole. It is proved
here for `𝖿_χ` and with a square in place of the first power. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Lemma 10.15.
-/

noncomputable section

open _root_.Complex _root_.Real _root_.Set _root_.Filter _root_.Topology _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.Asymptotics _root_.DirichletCharacter _root_.Complex.HadamardThreeLines
open scoped _root_.Classical

namespace New

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-- `𝖿_χ(s)` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. The entire function `entireL χ`
has the factor `s - 1` in that case; dividing by `s` keeps the size of `L(s, χ)` for large `|s|`. -/
def regularL (s : ℂ) : ℂ := entireL χ s / if χ = 1 then s else 1

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Analytic.QuadraticTwist
attribute [-instance] _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a class modulo `N` whose primes are `≡ 7` modulo `8` and prime to `N`, and a box
`re s ≥ β = 1/2 + 9 δ`, `|im s| ≤ H`. A prime `d` of the class is bad (`IsBadPrime`) if some
`L(s, ξ (·/d))`, with `ξ` modulo `N`, has a zero in the box. The main estimate is the count
`zero_density_quadTwist`: there are `O(X ^ (1 - δ / 2))` bad primes up to `X`. Such a count also
follows from the large sieve inequality for real characters; the proof here needs only the
Pólya–Vinogradov inequality, because theta series keep all sums short.

1. For a primitive character `χ ≠ 1` of conductor `q ≤ T²` let `J(χ, T)` be the integral over
   `u ≥ 1 / T` of `|θ_χ(u)| + |θ_{μχ}(u)|` against `du / u` (`thetaTailIntegral`). If `χ` has parity
   `j`, the Mellin transform of `θ_χ` at `s - 1/2` is `Γ_j L`, and by the functional equation the
   integral of `|θ_χ(u)| du / u` over `u < q ^ (-1/2)` equals that over `u > q ^ (-1/2)`. The
   truncated transform `𝓜` of `θ_{μχ}` (`mollifier`) approximates `Γ_j / L` on `re s = 2`.
2. For large `T` a zero in the box forces `J(χ, T) > T ^ (2 δ)`
   (`eventually_rpow_lt_thetaTailIntegral`). Otherwise `Γ_j L 𝓜 - Γ_j²` is `≪ T ^ (4 δ)` on
   `re s = 1/2` and `≪ 1 / T` on `re s = 2`, so it is small at the zero by the three-lines theorem,
   while it equals `-Γ_j²` there.
3. In the mean over `v ≤ T²` the theta series with coefficients `αₙ (-v/n°)`, where `n°` is the odd
   part of `n`, are small (`sum_sq_thetaSeries_jacobiSym_le`): expand the square, bound the pairs
   with `(n n')°` a square trivially and the others by Pólya–Vinogradov. So the sum of the `J` is
   `≪ T ^ (2 + δ)`.
4. By reciprocity `(n/d) = (-d/n°)`, so 2 and 3 give the count, with `T² = N X`, after passing from
   `ξ` to the primitive character that induces it.
5. If all primes of an invertible class were bad, the sum of `log p / p` over the class would
   converge; it diverges, so some prime of the class is not bad
   (`exists_entireL_quadTwist_ne_zero`).

Notions from other files:
* `gaussianMonomial j` is the weight `w(z) = z ^ j e^(-π z²)` of parity `j`, and `gaussianMellin j`
  is its Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z`.
* `thetaSeries j c u` is `θ_c(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`.
* `quadTwist χ d` is the character `χ (·/d)` modulo `N d`, for `χ` modulo `N` and a prime `d`.

## Relation to the literature

Known result: zero density for quadratic twists by mean values over real characters. Sources:
Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975);
Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995). Form here: a weak
density bound for the twists of the characters of a fixed modulus, by a smoothed mean square of
Jacobi symbol sums.
-/

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.ArithmeticFunction.Moebius _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ZMod _root_.ArithmeticFunction.vonMangoldt _root_.LSeries _root_.DirichletCharacter.LSeries _root_.Filter _root_.jacobiSym _root_.legendreSym _root_.jacobiSym.legendreSym _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.NumberTheorySymbols

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

/-- The number `d` is a prime, and the `L`-function of the twist `ψ (·/d)` (`quadTwist ψ d`) has a
zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  /-- The number `d` is prime. -/
  [prime : Fact d.Prime]
  /-- The function `L(s, ψ (·/d))` vanishes at a point of the box. -/
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ (quadTwist ψ d).LFunction s = 0

/-- A prime `d` of the class `a` modulo `N` is bad if some `L(s, ξ (·/d))`, with `ξ` modulo `N`, has
a zero in the box `re s ≥ β`, `|im s| ≤ H`. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.IsAbsIntegrallyClosed end GRHReadable.New.Variety.IsAbsIntegrallyClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cohomology of functors as Ext: test rings, points, functoriality, coefficients

Fix a category `C` of test objects and a coefficient functor `F : C ⥤ Ab`. A space is a functor
`Y : C ⥤ Type 1`, and its cohomology is `New.Variety.H N F n = Extⁿ(N, F)` with `N = ℤ[Y]`, computed
in the category `New.Variety.AbFunctor C` of functors `C ⥤ Ab`. Here `H.map` is pull-back in `N` and
`H.push` is push-forward in `F`. In the main case `C` is the category of test rings, a scheme is
replaced by its functor of points, and `F` sends `A` to the locally constant functions `Spec A → Λ`
for an abelian group `Λ`. The file proves stability properties of test rings, formal functoriality
of `H` and the additive Yoneda lemma, and it fixes vocabulary for fixed point formulas and
congruence relations with Frobenius.

## Main definitions and results

* `New.Variety.H N F n = Extⁿ(N, F)` and `New.Variety.freeAb` (the functor `Y ↦ ℤ[Y]`), with
  pull-back `New.Variety.H.map` in `N` and push-forward `New.Variety.H.push` in `F`.
* `New.Variety.IsCohomEquiv F α`: `α` is bijective on all `Extⁿ(-, F)`.
  `New.Variety.IsCohomDense F U`: the subfunctor `U` gives such an equivalence over every point
  `New.Variety.pointMap y`.
* `New.Variety.IsTest`, `New.Variety.TestRing`: test rings and their category. A test ring is
  reduced and absolutely integrally closed, and divisibility in it is total after a partition by an
  idempotent.
* `New.Variety.locConstCoeff`, `New.Variety.TestCohomology.map`: the coefficients A ↦ {locally
  constant Spec A → Λ} on test rings, and pull-back on cohomology.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.H.dimension_shift_induction`: induction on classes by dimension shifting. Identities
  between maps of `Ext` groups are checked in degree zero and on connecting maps.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.WoodsHole` for sources.
-/

noncomputable section

/-!
## Cohomology as Ext, comparisons and Zariski descent

* `New.Variety.Comparison`: a comparison of two theories, with the induced map
  `New.Variety.Comparison.pull`.
* `New.Variety.HasPartitions` and `New.Variety.HasZariskiDescent`: for tests with rings `ι A`,
  cutting along idempotents, and Zariski descent (a subfunctor that holds near every maximal ideal,
  `New.Variety.IsZariskiLocallyTop`, is dense).
-/

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

section TestCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.ObjectProperty _root_.CategoryTheory.Subfunctor

namespace New.Variety

variable (A : Type*) [CommRing A] (Λ : Ab.{0})

/-! ### Test rings -/

/-! ### Spaces and their cohomology -/

variable {X Y : PointFunctor} (u : X ⟶ Y) {R : CommRingCat} (s : X ⟶ reprBy R) (I : Set R)
  {B : CommRingCat} (φ : R ⟶ B)

/-! ### Spaces over a ring -/

/-- For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B) whose structure map
R → B sends I to 0. -/
def zeroPoints : Subfunctor X :=
  Subfunctor.mk (fun _ ↦ {x | ∀ a ∈ I, baseRingMap s x a = 0}) (by aesop)

end New.Variety

end TestCohomology
namespace New.Variety

/-!
## Stability of test rings; local rings as valuation rings

Stability properties of test rings, the rings on which points and cohomology are evaluated.

* `New.Variety.isTest_of_preValuationRing`: an absolutely integrally closed domain in which of any
  two elements one divides the other is a test ring.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.IsTest.exists_valuationSubring_atPrime`: the local rings of a test ring are valuation
  rings of algebraically closed fields.
-/

section TestRings

open _root_.IsLocalRing _root_.ValuationRing _root_.IsLocalization _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.LocallyConstant _root_.Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-- The group of locally constant functions `Spec A → Λ` is generated by the functions equal to
a constant `a` on the basic open set `D(e)` of an idempotent `e` and to `0` elsewhere: a subgroup
that contains these functions contains every locally constant function. -/
lemma locallyConstant_mem_of_indicator {Λ : Type*} [AddCommGroup Λ]
    {S : AddSubgroup (LocallyConstant (PrimeSpectrum A) Λ)}
    (h : ∀ (a : Λ) (e : A) (he : IsIdempotentElem e),
      indicator (const (PrimeSpectrum A) a) (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) ∈ S)
    (y : LocallyConstant (PrimeSpectrum A) Λ) : y ∈ S := by
  classical
  -- Each fibre of `y` is clopen, hence of the form `D(e a)` with `e a` idempotent, and `y` is
  -- the finite sum over its values `a` of the functions equal to `a` on `D(e a)` and `0` elsewhere.
  choose e he_idem h_fiber_eq using show ∀ a : Λ,
      ∃ e : A, IsIdempotentElem e ∧ {x | y.toFun x = a} = PrimeSpectrum.basicOpen e from
    fun a ↦ PrimeSpectrum.isClopen_iff.mp (y.isLocallyConstant.isClopen_fiber a)
  have h_clopen (a : Λ) : IsClopen (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e a, he_idem a, rfl⟩
  have h_sum : y = ∑ a ∈ y.range_finite.toFinset,
      indicator (const (PrimeSpectrum A) a) (h_clopen a) := by
    ext x
    -- at `x` only the term of `a = y x` is non-zero
    change evalAddMonoidHom x y = evalAddMonoidHom x _
    rw [map_sum]
    simp [Set.indicator, ← h_fiber_eq]
  rw [h_sum]
  exact sum_mem fun a _ ↦ h a (e a) (he_idem a)

/-- If divisibility in `A` is total, every element of the extension of an ideal `J` along
`f : A →+* B` is a multiple of `f i` for a single `i ∈ J`. -/
lemma exists_map_dvd_of_mem_map [PreValuationRing A] {J : Ideal A} {x : B}
    (hx : x ∈ Ideal.map f J) : ∃ i ∈ J, f i ∣ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, dvd_rfl⟩
  | zero => exact ⟨0, J.zero_mem, dvd_zero _⟩
  | add x y _ _ ih_x ih_y =>
    -- of the two elements of `J`, one divides the other, and its image divides both terms
    obtain ⟨i, hi, h_dvd_x⟩ := ih_x
    obtain ⟨j, hj, h_dvd_y⟩ := ih_y
    obtain h_ij | h_ji := dvd_total i j
    · exact ⟨i, hi, dvd_add h_dvd_x ((map_dvd f h_ij).trans h_dvd_y)⟩
    · exact ⟨j, hj, dvd_add ((map_dvd f h_ji).trans h_dvd_x) h_dvd_y⟩
  | smul a x _ ih =>
    obtain ⟨i, hi, h_dvd_x⟩ := ih
    exact ⟨i, hi, h_dvd_x.mul_left a⟩

/-! ### Products, localisations and quotients of test rings -/

end TestRings

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`New.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

end New.Variety

/-!
## Module coefficients and points of an `R`-scheme in `k`-algebras

* `New.Variety.algPoints`: a scheme `X` over `R` gives the functor `A ↦ X(A)` on commutative
  `k`-algebras.
-/

/-!
## Tangent polynomials at coincidences and congruence relations

Maps `W ⟶ Z` of schemes over `R` are described through points with values in rings:
`New.Variety.PointsIn X A` is `X(A)`. A tangent vector at `y ∈ W(k)` is a point of `W(k[ε])` over
`y`.

* `New.Variety.IsTangentPoly`: a polynomial `P` with `P t = P 0 * det (1 - t (dc)⁻¹ du)` at a
  coincidence `c y = u y`.
* `New.Variety.IsNullFamily`: the local terms of a fixed point formula for a linear combination of
  maps add up to zero in weight `h`.
* `New.Variety.CongruenceRelation`: a congruence relation between maps and Frobenius powers modulo
  `𝔭`.
-/

section LocalTerms

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommAlgCat _root_.TrivSqZeroExt _root_.Module

namespace New.Variety

variable {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M] {R : CommRingCat} [Algebra R k]
  {Z W : Over (Spec R)} {A B : CommAlg k} (c : W ⟶ Z)

/-- The first projection `k ⊕ M → k` of the trivial square-zero extension is surjective, and its
kernel ideal squares to zero. -/
lemma fst_surjective_and_kerIdeal_sq_eq_bot :
    (fst (R := k) (M := M)).Surjective ∧ kerIdeal k M ^ 2 = ⊥ :=
  ⟨fst_surjective, by simp⟩

end New.Variety

end LocalTerms

/-!
## Additive Yoneda and objectwise exactness for functors to abelian groups

* `New.Variety.freeAb.desc`, `New.Variety.freeAb.hom_ext`: maps out of ℤ[Y] are natural families
  of elements indexed by the points of `Y`.
* `New.Variety.homReprEquiv`: the additive Yoneda lemma; it follows that ℤ[h_A] is projective.
* `New.Variety.exact_of_app`, `New.Variety.shortExact_of_app`: exactness is checked objectwise.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.BijectiveComparisons
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Criteria for comparison maps of Ext cohomology of functors of points to be bijective

For a set-valued functor of points `Y` on a category `C` with coefficients `F`, cohomology is
`Hⁿ(Y, F) = New.Variety.H (freeAb.obj Y) F n`, an `Ext` group in functors to abelian groups, where
`ℤ[Y]` is the free abelian functor on `Y`; `reprBy A` is the functor `B ↦ (A ⟶ B)` (lifted), and a
point `y` of `Y A` gives `pointMap y : reprBy A ⟶ Y`, `f ↦ Y.map f y`. A comparison `c = (φ, β)`
with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, together with a map `u : Y' ⟶ φ ⋙ Y`, gives maps
`c.pull (freeAbMap u) n : Hⁿ(Y, F) → Hⁿ(Y', F')`. The file gives criteria for these maps to be
bijective. The tools are dévissage and Čech descent along covers, and pointwise descriptions of
bijections and pull-back squares. The file also builds cocycle classes from witnesses of a relation
`R ⊆ V × L`, relative to a subfunctor `U ⊆ V`, by a Čech-type complex.

## Main definitions and results

* `New.Variety.witnessed.universalClass`, `New.Variety.witnessed.cocycleClass`: splicing the short
  exact sequences into which the complex of points with witnesses splits gives a universal class;
  its push-forward along a cocycle with values in `F` is a class in `Extⁿ(ℤ[V]/ℤ[U], F)`.
* `New.Variety.cech_descent_step`, `New.Variety.Devissage.allBijective_freeAb_range_of_cech`: Čech
  descent of bijectivity from `E` and its fibre powers `New.Variety.cech p m` to the image of
  `p : E ⟶ Y`.
* `New.Variety.IsCover`: `p` is a cover for `F`, that is, the inclusion of its image induces
  bijections on all `Extⁿ(ℤ[-], F)`; pointwise surjections are covers
  (`New.Variety.IsPointwiseSurjective.isCover`).
* `New.Variety.Comparison.IsBijective`: for a natural map `α : N' ⟶ c.functor ⋙ N`, the maps
  `c.pull α n : Extⁿ(N, F) → Extⁿ(N', F')` are bijective in all degrees; for `α = freeAbMap u` these
  are the maps `Hⁿ(Y, F) → Hⁿ(Y', F')`.
* `New.Variety.Comparison.isBijective_of_fibres`: it is enough to test on the fibres over the points
  of `Y`; the proof is Čech descent (`New.Variety.Comparison.bijectiveUpTo_of_cech_pred`), one
  condition of `New.Variety.BijectiveUpTo` at a time.
* `New.Variety.Comparison.HasUniversalPoints.isBijective`: representable fibres with equal
  coefficients (`New.Variety.Comparison.IsUnivPoint`) suffice;
  `New.Variety.Comparison.isBijective_of_adj` is the case of an adjunction.

Notions from other files:
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups;
  `H.map F α n` is the pull-back along α: N' → N and `H.push N β n` the push-forward along β:
  F → F'.
* `New.Variety.Comparison`: A comparison from F on C to F' on C' is a functor φ: C' → C with a map
  β: F∘φ → F'. For α: N' → N∘φ, `Comparison.pull` is the map Ext^n(N,F) → Ext^n(N',F') that
  restricts along φ, pushes by β and pulls by α.
* `New.Variety.BijectiveUpTo`: For maps f_n: A_n → B_n, the first r of the conditions: f₀ injective,
  f₀ surjective, f₁ injective, f₁ surjective, and so on.
* `New.Variety.IsCohomEquiv`: α: N' → N is an equivalence for F: the pull-back
  Ext^n(N,F) → Ext^n(N',F) is bijective for every n.
* `New.Variety.freeAbMap`: For u: Y' → Y∘φ, the induced map of free abelian group functors
  Z[Y'] → Z[Y]∘φ.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and `Lib.Cohomology.Etale.FilteredLimits` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## Witnesses, a Čech-type resolution and the universal cocycle class

Cohomology classes from witnesses. A relation `R ⊆ V × L` between functors of points gives each
point `x` of `V` a set of witnesses `l`. A subfunctor `U ⊆ V` consists of points that have one. The
chains on tuples `(x, l₁, …, lₘ)` form a Čech-type complex, exact in positive degrees.
-/

section WitnessCocycles

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup _root_.QuotientAddGroup _root_.Fin _root_.CategoryTheory.ShortComplex _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.freeAb

variable {C : Type _} [Category C] {m n : ℕ} {V L : C ⥤ Type _} (R : Subfunctor (V ⊗ L))

-- Needed: without it, instance search fails on the quotient groups in
-- `shortExact_boundaryFromCoker` and several later steps fail.
set_option backward.isDefEq.respectTransparency false

/-! ### The complex of points with witnesses -/

namespace witnessed

variable {R}

variable {U : Subfunctor V} (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
  {F : AbFunctor C} {C' : Type 1} [Category C'] {F' : AbFunctor C'} {V' L' : C' ⥤ Type _}
  {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
  (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)

/-! ### The class of a cocycle -/

/-! ### Naturality -/

/-- Let `γ` and `y` be compatible maps between the last two terms of short exact sequences `S`
and `T`, let `β : T.X₁ ⟶ F`, and let `x` be a class in `Extⁿ(N, S.X₃)`. Then there is a map
`z : S.X₁ ⟶ F` with `z s = β t` whenever `t` and `s` have the same image in `T.X₂`, and the
product of `y_* x` with `β_* [T]` equals `z_*` of the product of `x` with `[S]`. Here `[S]` and
`[T]` are the extension classes. -/
lemma exists_map_extClass_comp {S T : ShortComplex (AbFunctor C)} (hS : S.ShortExact)
    (hT : T.ShortExact) (β : T.X₁ ⟶ F) {N : AbFunctor C} (x : H N S.X₃ n) (γ : S.X₂ ⟶ T.X₂)
    (y : S.X₃ ⟶ T.X₃) (h_comm : S.g ≫ y = γ ≫ T.g) :
    ∃ z : S.X₁ ⟶ F,
      (∀ (A : C) (s : S.X₁.obj A) (w : F.obj A),
        (∃ t : T.X₁.obj A, T.f.app A t = γ.app A (S.f.app A s) ∧ β.app A t = w) →
          w = z.app A s) ∧
      (H.push N y n x).comp (hT.extClass.comp (mk₀ β) rfl) rfl =
        H.push N z (n + 1) (x.comp hS.extClass rfl) := by
  -- `γ` restricts to a map `z₁ : S.X₁ ⟶ T.X₁`, which completes a morphism of short exact sequences.
  have h_mono : Mono T.f := hT.mono_f
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : S.X₁ ⟶ T.X₁, z₁ ≫ T.f = S.f ≫ γ :=
    hT.exact.lift' (S.f ≫ γ) (by simp [← h_comm])
  refine ⟨z₁ ≫ β, fun A s w ⟨t, ht, hw⟩ ↦ ?_, ?_⟩
  · obtain rfl : t = z₁.app A s := ConcreteCategory.injective_of_mono_of_preservesPullback _
      (ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hz₁ A) s).symm)
    exact hw.symm
  · simp [← comp_assoc_of_third_deg_zero,
      ← hS.extClass_naturality hT ⟨z₁, γ, y, hz₁, h_comm.symm⟩, H.push]

end witnessed

end WitnessCocycles

/-!
## Closed classes, dévissage, Čech descent and covers

* `New.Variety.IsClosedClass`: the class P of functors D → Ab contains 0 and, along a short exact
  sequence whose subobject is in P, contains the middle term exactly when it contains the quotient.
* `New.Variety.Devissage`: the five and four lemmas for a family of maps f_{N,n};
  `New.Variety.Comparison.devissage` shows that comparison maps of Ext groups have them.

`New.Variety.cech p m` is the (m+1)-fold fibre power of `E` over `Y`.
-/

/-!
## Pointwise bijections and pull-back squares of set-valued functors

* `New.Variety.IsCohomEquiv.of_bijective`: a map that is bijective at every object induces
  bijections on all `Extⁿ(ℤ[-], F)`.
* `New.Variety.isPullback_iff`: a square is a pull-back exactly when it commutes and is a pull-back
  of sets at every object; fibre products and fibre powers give such squares.
-/

/-! ## Bijective comparisons: representable case, fibres, universal points -/

section BijectiveComparisons

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.Arrow _root_.CategoryTheory.Iso

/-! ### Bijective comparisons and representable functors -/

namespace Comparison

attribute [instance] subsingleton_of_projective

end Comparison

end BijectiveComparisons

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.DenseSubfunctors
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.TotalH.comp_id _root_.GRHReadable.New.Variety.TotalH.map_of _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense subfunctors, Mayer–Vietoris and partitions along idempotents

This file studies the cohomology Hⁿ(Y) = Extⁿ(ℤ[Y], F) of a set-valued functor Y on a category C
with coefficients in a functor F : C → Ab, where ℤ[Y] = `New.Variety.freeAb` Y. A map is an
equivalence for F (`New.Variety.IsCohomEquiv`) if it induces bijections on all Extⁿ(-, F). A
subfunctor U of Y is dense (`New.Variety.IsCohomDense`) if, over every point h_A → Y with h_A =
Hom(A,−), the inclusion of the preimage of U is an equivalence. The Mayer–Vietoris sequence, the
calculus of dense subfunctors and closed classes of functors are used to cut functors into pieces.
When ι attaches commutative rings to objects and `New.Variety.HasPartitions ι F` holds, partitions
along idempotents are dense. Locally constant coefficients on test rings satisfy
`New.Variety.HasPartitions`.

## Main definitions and results

* `New.Variety.mayer_vietoris_shortExact`: 0 → ℤ[U ∩ V] → ℤ[U] ⊕ ℤ[V] → ℤ[U ∪ V] → 0 is short exact.
* `New.Variety.IsCohomDense.isCohomEquiv`: the inclusion of a dense subfunctor is an equivalence.
* `New.Variety.IsClosedClass.freeAb_iSup`: if a closed class contains ℤ[V] for all V in a set of
  subfunctors closed under intersection, it contains ℤ[-] of their finite unions (Mayer–Vietoris).
* `New.Variety.HasPartitions.isCohomDense_partition`: for an idempotent `e`, the maps that kill `e`
  or `1 - e` are dense.
* `New.Variety.HasPartitions.hasZariskiDescent`: Zariski descent for rings `κ` that receive an
  injective map from `ι`, when any two elements of `κ` are comparable for divisibility after a cut
  along an idempotent of `ι`.
* `New.Variety.IsCohomDense.isCohomEquiv_of_fromPreimage`: a map is an equivalence if it is one over
  a dense subfunctor.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: a class of functors C → Ab that contains every zero functor and, for
  a short exact sequence whose first term lies in it, contains the middle term exactly when it
  contains the last.
* `New.Variety.HasPartitions`: Each idempotent e ≠ 1 of ι(A) has a `New.Variety.IsQuotientByElem`
  A → B, and ι(A) ≅ ι(B₁) × ι(B₂) via maps A → B₁, B₂ implies F(A) ≅ F(B₁) × F(B₂).

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` for sources.
-/

/-! ## Mayer–Vietoris sequence and the calculus of dense subfunctors -/

/-!
## Closed classes of functors

Properties of closed classes of functors C → Ab (`New.Variety.IsClosedClass`), used to prove a
property of ℤ[Y] for many set-valued functors Y by cutting them up.
-/

namespace New.Variety

/-!
## Relations among pull-backs from the relation locus

For finitely many maps `f i : W ⟶ Y` of set-valued functors and integers `c i`,
`New.Variety.relationLocus c f` is the subfunctor of the points `x` of `W` at which the formal sum
`∑ c i [f i x]` vanishes. If its inclusion into `W` is an equivalence for `F`, the same relation
holds among the pull-backs along the `f i` on cohomology.
-/

/-!
## Partitions along idempotents and Zariski descent

Here `ι` attaches a commutative ring to each object of `C`, and `New.Variety.HasPartitions ι F` says
that objects can be cut along idempotents and that `F` respects products of two rings.
-/

section Partitions

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.Ideal _root_.Ideal _root_.RingHom _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.H

-- `hF` is not used below; the lemmas that need it take it as an argument. The variable fixes the
-- type elaborated for `elemKillingMaps`.
variable {C : Type 1}
  [Category C]
  {Y : C ⥤ Type 1}
  {ι : C ⥤ CommRingCat}
  {F : AbFunctor C}
  {A : C}
  (e : ι A)

/-- Let `e` be an idempotent of the ring `ι A`, let `π : A ⟶ B` kill `e` and `ρ : A ⟶ E` kill
`1 - e`, both onto on rings, with kernels in the ideals `(e)` and `(1 - e)`. Then
`x ↦ (ι π x, ι ρ x)` is bijective: the ring of `A` is the product of the rings of `B` and `E`. -/
lemma bijective_map_prod_map_of_idempotent {B E : C} {π : A ⟶ B} {ρ : A ⟶ E}
    (he : IsIdempotentElem e) (π_kill : ι.map π e = 0) (π_surj : Surjective (ι.map π))
    (π_ker : RingHom.ker (ι.map π).hom ≤ Ideal.span {e}) (ρ_kill : ι.map ρ (1 - e) = 0)
    (ρ_surj : Surjective (ι.map ρ)) (ρ_ker : RingHom.ker (ι.map ρ).hom ≤ Ideal.span {1 - e}) :
    Bijective fun x : ι.obj A ↦ (ι.map π x, ι.map ρ x) := by
  constructor
  · -- an element of both kernels is a multiple of both `e` and `1 - e`, hence `0`
    refine (injective_iff_map_eq_zero ((ι.map π).hom.prod (ι.map ρ).hom)).mpr fun x hx ↦ ?_
    have hx_π : ι.map π x = 0 := congrArg Prod.fst hx
    have hx_ρ : ι.map ρ x = 0 := congrArg Prod.snd hx
    obtain ⟨a, ha⟩ : ∃ a : ι.obj A, a * e = x := mem_span_singleton'.mp (π_ker hx_π)
    obtain ⟨b, hb⟩ : ∃ b : ι.obj A, b * (1 - e) = x := mem_span_singleton'.mp (ρ_ker hx_ρ)
    -- `x = e * x + (1 - e) * x`, and `e * (1 - e) = 0`
    linear_combination (-(a + b)) * he.eq - e * hb - (1 - e) * ha
  · -- `x + e * (y - x)` goes to `x` under `π`, which kills `e`, and to `y` under `ρ`, which kills
    -- `1 - e`
    refine (π_surj.prodMap ρ_surj).forall.mpr fun (x, y) ↦ ⟨x + e * (y - x), ?_⟩
    grind

end Partitions

/-! ## Pull-back along composites and equivalences over dense subfunctors -/

section DenseRestriction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory

variable {C : Type 1} [Category C] {F : AbFunctor C} {Y : C ⥤ Type 1} {n : ℕ} {X K : C ⥤ Type 1}
  {W : Subfunctor Y}

/-- Pull-back along `v` and then along `u` is pull-back along `u ≫ v`. -/
lemma H.map_map (u : X ⟶ Y) (v : Y ⟶ K) (x : H (freeAb.obj K) F n) :
    map F (freeAb.map u) n (map F (freeAb.map v) n x) = map F (freeAb.map (u ≫ v)) n x := by
  simp [map]

end DenseRestriction

end New.Variety

/-!
## Locally constant coefficients on test rings

`New.Variety.hasPartitions_locConstCoeff`: test rings (`New.Variety.IsTest`) can be cut along
idempotents, and the coefficient `New.Variety.locConstCoeff Λ` of locally constant functions
`Spec A → Λ` turns a product of two rings into a product of groups.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.FilteredLimits
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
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

namespace New.Variety

/-!
## The colimit condition for cohomology along cofiltered systems

* `New.Variety.IsFilteredColimit`: a cocone of abelian groups is a filtered colimit, stated on
  elements; by `New.Variety.isFilteredColimit_iff_bijective` this holds exactly when the map from
  the colimit to the vertex is bijective.
* `New.Variety.ContinuousUpTo` and `New.Variety.ContinuousUpTo.of_cech`: continuity of
  cohomology up to a level, and its descent along covers.
-/

section FilteredColimits

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Function _root_.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Arrow _root_.CategoryTheory.MorphismProperty.Arrow _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

variable {C : Type 1} [Category C] {F : AbFunctor C}
  {J : Type} [SmallCategory.{0} J] [IsFiltered J] {D : Jᵒᵖ ⥤ C ⥤ Type 1} {T : Type*} [Category* T]

/-- A cocone of abelian groups is a filtered colimit elementwise: an element mapping to 0 in the
vertex dies at a later stage, and every element of the vertex comes from some stage. -/
def IsFilteredColimit {X : J ⥤ Ab} (c : Cocone X) : Prop :=
  (∀ (j : J) (x : X.obj j), c.ι j x = 0 → ∃ i : J, ∃ f : j ⟶ i, X.map f x = 0) ∧
  ∀ y : c.pt, ∃ (j : J) (x : X.obj j), c.ι j x = y

attribute [local instance] preservesSmallestFilteredColimits_of_preservesFilteredColimits

/-- A cocone `c` of abelian groups over a filtered diagram `X` is a filtered colimit in the sense of
`New.Variety.IsFilteredColimit` if and only if the canonical map from the colimit of `X` to the
vertex of `c` is bijective. -/
lemma isFilteredColimit_iff_bijective {X : J ⥤ Ab.{2}} {c : Cocone X} :
    IsFilteredColimit c ↔ Bijective (desc X c) := by
  -- Every element of a filtered colimit comes from some stage, and an element of a stage dies in
  -- the colimit exactly when it dies at a later stage.
  have h_surj : Surjective fun a : Σ j : J, X j ↦ ι X a.fst a.snd :=
    Concrete.from_union_surjective_of_isColimit _ (isColimit X)
  have h_zero (j : J) (x : X j) : ι X j x = 0 ↔ ∃ (i : J) (f : j ⟶ i), X.map f x = 0 := by
    simpa using (isColimit X).eq_iff' x 0
  simp only [IsFilteredColimit, Bijective, injective_iff_map_eq_zero]
  refine and_congr ?_ ?_
  · -- injectivity, tested on the representatives `ι X j x`
    simp [h_surj.forall, Sigma.forall, h_zero]
  · -- surjectivity: both sides say that every element of `c.pt` comes from some stage
    simp [Surjective, h_surj.exists, Sigma.exists]

end FilteredColimits

/-!
## Acyclicity of test rings and filtered colimits of test rings

* `New.Variety.isFilteredColimit_locConstSpec`: locally constant functions on the spectrum commute
  with filtered colimits of rings.
* `New.Variety.IsAcyclicOver.of_bijective`: `q : T ⟶ testIncl ⋙ reprBy B` is acyclic over `B` if `B`
  is a test ring and `q` is bijective on points.
* `New.Variety.IsTest.filtered_colimit`: a filtered colimit of test rings is a test ring.
-/

section AcyclicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.colimit _root_.CategoryTheory.Limits.Concrete _root_.Function _root_.CategoryTheory.Abelian.Ext _root_.LocallyConstant _root_.PrimeSpectrum _root_.GRHReadable.New.Variety.Comparison _root_.ULift _root_.CategoryTheory.ULift _root_.CategoryTheory.IsFiltered _root_.CategoryTheory.Limits.IsFiltered

variable {Λ : Ab}
  {J : Type _}
  {B B' : CommRingCat}
  [SmallCategory J]
  [IsFiltered J]
  {L : J ⥤ CommRingCat}

variable {q}

/-- On the spectrum of a domain, the locally constant `Λ`-valued functions are the constants. -/
lemma bijective_const_of_isDomain {Λ : Type*} [IsDomain B] :
    Bijective fun a : Λ ↦ ULift.up.{1} (LocallyConstant.const (PrimeSpectrum B) a) := by
  refine ⟨fun a b hab ↦ ?_, fun ⟨x⟩ ↦ ?_⟩
  · -- evaluate both constants at the generic point `⊥`
    simpa using congrArg (fun y : ULift (LocallyConstant (PrimeSpectrum B) Λ) ↦ y.down ⊥) hab
  · -- the spectrum of a domain is connected, so `x` is constant with value `x ⊥`
    exact ⟨x ⊥, congrArg ULift.up (x.eq_const ⊥).symm⟩

end AcyclicTests

end New.Variety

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

section TestEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.MvPolynomial _root_.Ideal.Quotient

variable (B : Type _) {W V J : Type} [CommRing B] [CommRing W] [CommRing V] (g : W →+* V)

namespace New.Variety.Envelope

/-- x solves equation number o with coefficients a.
* o = 0: x is idempotent, a₀ ∣ xa₁ and a₁ ∣ (1 − x)a₀.
* o = 1: a₀ⁿ ∣ a_{n+1} − x for all n.
* o = n + 2: Σ_{k<n} a_k x^k = 0. -/
def IsSolution (a : ℕ → V) (x : V) : ℕ → Prop
  | 0 => IsIdempotentElem x ∧ a 0 ∣ x * a 1 ∧ a 1 ∣ (1 - x) * a 0
  | 1 => ∀ n : ℕ, a 0 ^ n ∣ a (n + 1) - x
  | n + 2 => ∑ k ∈ Finset.range n, a k * x ^ k = 0

/-- Formal names for solutions over B: a term is an equation number o with a sequence of
coefficients, each a polynomial over B in finitely many earlier terms. -/
inductive SolutionName
  /-- Builds a solution name from an equation number `o` and, for each `k`, a polynomial `P k` over
  `B` in `n k` variables together with the `n k` solution names `t k` substituted into it. -/
  | op (o : ℕ) (n : ℕ → ℕ) (P : ∀ k : ℕ, MvPolynomial (Fin (n k)) B)
      (t : ∀ k : ℕ, Fin (n k) → SolutionName)

/-- g: W → V is injective, and every equation `New.Variety.Envelope.IsSolution` with coefficients in
g(W) that has a solution in V has one in g(W). -/
def IsSolutionClosed : Prop :=
  (⇑g).Injective ∧
  ∀ (o : ℕ) (a : ℕ → W), (∃ x : V, IsSolution (g ∘ a) x o) → ∃ x : W, IsSolution (g ∘ a) (g x) o

variable {B g}

/-- Every ring map φ : B → V extends to a ring map g from the polynomial ring over B in the names
`New.Variety.Envelope.SolutionName`, such that the induced injection of the quotient by ker g into V
satisfies the closure condition `New.Variety.Envelope.IsSolutionClosed`. -/
lemma exists_isSolutionClosed (φ : B →+* V) :
    ∃ g : MvPolynomial (SolutionName B) B →+* V, g.comp C = φ ∧ IsSolutionClosed g.kerLift := by
  -- Send the variable named `op o n P t` to a chosen solution of equation `o` with coefficients the
  -- polynomials `P k` evaluated at the values of the names `t k`.
  let val : SolutionName B → V :=
    SolutionName.rec fun o _ P _ v ↦ Classical.epsilon fun x ↦ IsSolution
    (fun k ↦ (P k).eval₂ φ (v k)) x o
  refine ⟨eval₂Hom φ val, by simp, RingHom.kerLift_injective _, fun o ↦ ?_⟩
  -- lift the coefficients to polynomials `a k`; each is a polynomial `P k` in finitely many names
  refine mk_surjective.comp_left.forall.2 fun a h_sol ↦ ?_
  choose n t _ P hP using fun k ↦ (a k).exists_fin_rename
  use mk _ (X (.op o n P t))
  simpa [val, hP, eval₂_rename, Function.comp_def] using! Classical.epsilon_spec h_sol

/-- If g : W → V is solution-closed (`New.Variety.Envelope.IsSolutionClosed`), then g x divides
g y in V exactly when x divides y in W. -/
lemma IsSolutionClosed.map_dvd_iff (h : IsSolutionClosed g) {x y : W} : g x ∣ g y ↔ x ∣ y := by
  obtain ⟨hg_inj, hg_closed⟩ := h
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, map_dvd g⟩
  -- equation `4` for the coefficients `-y, x` is the linear equation `-y + x * z = 0` in `z`
  obtain ⟨z, hz⟩ := hg_closed 4 (fun k ↦ [-y].getD k x)
    ⟨c, by simp [IsSolution, Finset.sum_range_succ, hc]⟩
  have h_eq : g (-y + x * z) = g 0 := by simpa [IsSolution, Finset.sum_range_succ] using hz
  exact ⟨z, neg_add_eq_zero.mp (hg_inj h_eq)⟩

end New.Variety.Envelope

end TestEnvelope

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

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.CupProduct
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pointwise tensor product of functors, total Ext with Yoneda composition, external products

Products in the cohomology `New.Variety.H N F n = Ext^n(N, F)` of functors from `C` to abelian
groups (`New.Variety.AbFunctor C`).

* `New.Variety.abTensor`, `New.Variety.HasFlatValues`: the pointwise tensor product, exact for flat
  values.
* `New.Variety.TotalH`: the direct sum of all `Ext^n(N, F)`, with the Yoneda product
  `New.Variety.TotalH.comp` and the action `New.Variety.TotalH.map` of exact functors
  (`IsExactFunctor`: sending exact sequences to exact sequences). Pull-back and push-forward become
  products with classes of degree zero, so degrees need no tracking.
* `New.Variety.TotalH.exact_triangle`: the long exact sequence, as an exact triangle.
* `New.Variety.cup`: the external product, natural in the spaces (`New.Variety.cup_map`) and in the
  site (`New.Variety.Comparison.pull_cup`).

`comp x y` is written in diagram order: `x` in `TotalH M N`, `y` in `TotalH N F`.

Notions from other files:
* `New.Variety.H.map`, `New.Variety.H.push`: the maps Ext^n(N,F) → Ext^n(N',F) and
  Ext^n(N,F) → Ext^n(N,F') given by α: N' → N and β: F → F'.
* `New.Variety.Comparison`: a comparison from F on C to F' on C' is a functor φ: C' → C with a
  natural transformation β: F∘φ → F' (the field `coeffHom`).
* `New.Variety.Comparison.pull`: for a comparison (φ,β) and α: N' → N∘φ, the homomorphism
  Ext^n(N,F) → Ext^n(N',F') obtained by restricting along φ, pushing by β and pulling by α.
* `New.Variety.restrictAlong`: for a functor φ: C' → C and a category D, the functor N ↦ N∘φ from
  functors C → D to functors C' → D.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.CategoryTheory.Functor _root_.DirectSum _root_.Function _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {M N N' F F' G G' : AbFunctor C} {a b e n : ℕ}
  {A : Type _} [Category A] (Φ Ψ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] [IsExactFunctor Ψ]
  {f : N ⟶ F} {R : Type*} [Ring R] [CoeffAction R F] {S : ShortComplex (AbFunctor C)}

/-! ### The pointwise tensor product and flat functors -/

/-! ### Total cohomology and the Yoneda product -/

namespace TotalH

variable {Φ Ψ} {x : TotalH M N} (r : R) (y : TotalH N F)

attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.comp_of
attribute [local simp] _root_.GRHReadable.New.Variety.TotalH.map_def
lemma map_homClass : map Φ (homClass f) = homClass (Φ.map f) := by simp [mapExactFunctor_mk₀]

/-- The class of a composite `f ≫ g` is the Yoneda product of the classes. -/
lemma homClass_comp (g : F ⟶ G) : homClass (f ≫ g) = comp (F := G) (homClass f) (homClass g) := by
  simp [comp_of]

/-- Composing a homogeneous class with the class of `f` is the push-forward along `f` in its
degree. -/
lemma of_comp_homClass (x : H M N n) :
    comp (DirectSum.of (H M N) n x) (homClass f) = DirectSum.of (H M F) n (push M f n x) := by
  simp [push]

lemma map_id : map (𝟭 (AbFunctor C)) x = x := by
  ext n
  -- The identity functor is restriction along the identity of `C`, which fixes every class.
  have h_id : (𝟭 (AbFunctor C)).mapExtAddHom M N n (x n) = x n :=
    mapExactFunctor_restrictAlong_id (x n)
  simpa using h_id

/-! ### Reassociated forms -/

/-! ### The exact triangle and representable functors -/

end TotalH

/-! ### External products -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.EtaleCharts
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Functors of points on algebras: open subfunctors, étale charts, atlases, charted schemes

A space over `k` is a functor `X` from commutative `k`-algebras (`New.Variety.CommAlg k`) to types.
`New.Variety.reprBy A` is the functor represented by `A`, and `New.Variety.pointMap y` is the map
`reprBy A ⟶ X` given by a point `y ∈ X(A)`. The file defines open subfunctors and separated
functors. It also defines étale charts `a`, which are algebras `R` with étale coordinates and a
point `y ∈ X(R)` embedding `Spec R` as an open subfunctor `a.locus`. For `k` Noetherian it develops
the calculus of charts and shows that an atlas yields a cover by pieces étale over tori.

## Main definitions and results

* `New.Variety.IsOpenSubfunctor`, `New.Variety.IsSeparatedFunctor`: open subfunctors and separated
  functors, each defined by an ideal attached to one or two points. `New.Variety.IsAffinelyCovered`:
  separated, and covered by one affine after restriction along a functor `ι : C ⥤ CommAlg k`.
* `New.Variety.EtaleChart`, `New.Variety.IsChartCovered`, `New.Variety.HasAtlas`: affine open charts
  with étale coordinates, and covers of the field-valued points by charts.
* `New.Variety.etale_polyEval_iff`: for `k` Noetherian and `R` of finite type, coordinates are étale
  iff maps lift uniquely along square-zero extensions once the values of the coordinates are lifted.
* `New.Variety.HasAtlas.exists_isCharting`: an atlas gives a subfunctor satisfying
  `New.Variety.IsCharting`. It is found as a finite union of charts whose coordinates are units,
  that is, of pieces étale over a torus.
* `New.Variety.Comparison.isClosedClass`: for a comparison of cohomologies on categories over `D`,
  the functors on `D` for which it is bijective form a closed class
  (`New.Variety.IsClosedClass`: contains `0` and, given a short exact sequence whose first term is
  in it, contains the second term iff the third).
* `New.Variety.IsCharted`: a scheme is charted if its functor of points has a subfunctor satisfying
  `New.Variety.IsCharting`.

Notions from other files:
* `New.Variety.IsPointwiseSurjective p`: the map `p : E ⟶ Y` of functors is surjective on `A`-points
  for every object `A`.
* `New.Variety.IsZariskiLocallyTop`: every point maps into the given subfunctor once some element
  outside any given maximal ideal of the algebra is made a unit.
* `CategoryTheory.Subfunctor.whisker`: for a subfunctor `U` of `Y` and `φ : C' ⥤ C`, the subfunctor
  `φ ⋙ U` of `φ ⋙ Y`.
* `New.Variety.restrictAlg k k'`: restriction of scalars, which regards a commutative `k'`-algebra
  as a `k`-algebra.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.ToricTower` for sources.
-/

noncomputable section

/-!
## Open and separated functors, étale charts and atlases

* `New.Variety.fieldLocus`: the subfunctor cut out by a condition on values in fields; examples are
  `New.Variety.offPoints` (avoiding given points) and `New.Variety.offDiagonal` (off the diagonal).
-/

section OpenSubfunctors

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.Set _root_.CategoryTheory.MonoidalCategory _root_.CommAlgCat _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient

namespace New.Variety

section Definitions

variable {C : Type 1} [Category.{0} C] (k : Type) [CommRing k] (d : outParam ℕ)

variable {k} {X Y : CommAlg k ⥤ Type 1} (V : Subfunctor X) {A B : CommAlg k}
  (P : (K : CommAlg k) → X.obj K → Prop)

/-- A point `x` of `X(K)` comes from `s` if it is the image of some `k`-point `z` in `s` under the
structure map `k → K`. -/
def ComesFromPoints (s : Set (X.obj (of k k))) (K : CommAlg k) (x : X K) : Prop :=
  ∃ z ∈ s, x = X.map structureMap z

end Definitions

section Properties

variable {k : Type} [CommRing k] {d : ℕ} {X Y : CommAlg k ⥤ Type 1} {V W : Subfunctor X}
  {A B : CommAlg k} (I : Ideal A)

lemma projSpace.span_eq_top_of_isUnit {v : Fin d → A} (i : Fin d) (hi : IsUnit (v i)) :
    span (Set.range v) = ⊤ :=
  eq_top_of_isUnit_mem _ (subset_span (mem_range_self i)) hi

/-! ### Properties of open subfunctors and of points -/

/-! ### Open subfunctors of separated functors, and covers -/

end Properties

end New.Variety

end OpenSubfunctors

/-!
## Calculus of étale charts and covers by pieces étale over tori

* `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`: two points of a chart are equal iff their
  coordinates agree and a fixed element of `a.coordRing ⊗ a.coordRing` maps to a unit.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.New.Variety.EtaleChart _root_.CommAlgCat _root_.MvPolynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalization.Away _root_.KaehlerDifferential _root_.Set _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.Fin _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Set.Quotient _root_.AlgHom _root_.Algebra.FormallyUnramified

variable {k : Type} [CommRing k] {X Y : CommAlg k ⥤ Type 1} {A B R : CommAlg k} {d n : ℕ}
  (x : Fin d → R) (a : EtaleChart d X) (b : EtaleChart n Y) (u : Y ⟶ X) [Mono u]

/-! ### The lifting criterion for étale coordinates -/

attribute [local instance] EtaleChart.polyAlgebra

variable {x} [IsNoetherianRing k]

/-! ### Shrinking a chart -/

/-! ### Products and intersections of charts -/

/-! ### Differentials, equality of points, preimages of charts -/

section

omit [IsNoetherianRing k]

/-- The Kähler differentials over k of the ring of a chart with d étale
coordinates have a basis of d elements. -/
lemma EtaleChart.nonempty_basis_kaehler (a : EtaleChart d X) :
    Nonempty (Module.Basis (Fin d) a.coordRing Ω[a.coordRing⁄k]) := by
  -- Differentials commute with formally étale base change from the polynomial ring.
  have : FormallyEtale (MvPolynomial (Fin d) k) a.coordRing := a.etale.formallyEtale
  exact ⟨(isBaseChange_of_formallyEtale k (MvPolynomial (Fin d) k) a.coordRing).basis
    (mvPolynomialBasis k (Fin d))⟩

end

/-! ### Covering by pieces étale over tori -/

end New.Variety

/-!
## Closed classes of bijective comparisons and charted schemes

The functors `N` (first arguments of `Extⁿ`) on which a comparison of cohomologies is bijective form
a closed class, as used in the definition of charting subfunctors; a scheme is charted if it has
such a subfunctor. A comparison `c` (`New.Variety.Comparison`) is a functor `φ : C' ⥤ C` with a map
`φ ⋙ F ⟶ F'`. `c.IsBijective α` says that `Extⁿ(N, F) → Extⁿ(N', F')` along `α : N' ⟶ φ ⋙ N` is
bijective for all `n`. Both sides lie over a category `D` through `ψ`, `ψ'` and `η : ψ' ⟶ φ ⋙ ψ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.Site
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge cohomology on algebras with free modules; universal points of charts

This file makes the pairs (A, M) of a k-algebra A and a free module M = A^ι
(`New.Variety.HodgeTest`) into a category and defines Hodge cohomology on it. A morphism is a
k-algebra map a together with an a-semilinear map of the modules. A functor of points N on
k-algebras is evaluated on the square-zero extension A ⊕ M, which sees tangent vectors.

* `New.Variety.HodgeTest.sqZeroExt`, `New.Variety.exteriorAlg`: the functors (A, M) ↦ A ⊕ M
  and (A, M) ↦ ⋀_A M.
* `New.Variety.HodgeH`: Hodge cohomology, Ext^q from N(A ⊕ M) to ⋀_A M in functors on pairs, with
  pull-back `New.Variety.HodgeH.map`, scaling `New.Variety.HodgeH.scale` and base change
  `New.Variety.HodgeH.baseChange`.
* `New.Variety.HodgeTest.existsUnique_lift_away`: maps out of (A[1/g], A[1/g]^ι) are the maps
  out of (A, A^ι) that invert g.
* `New.Variety.EtaleChart.univPoint`, `New.Variety.EtaleChart.exists_univPoint`: for a chart with
  ring R and d étale coordinates, the point through which the pair (R, R^d) represents
  (A, M) ↦ Hom(R, A ⊕ M).

Notions from other files:
* `New.Variety.HodgeTest`: a pair (A, M) as above, given by A and a finite ordered index set ι.
* `New.Variety.moduleCoeff`: a functor F from C to k-modules, regarded as a functor to abelian
  groups, so that it can serve as the coefficients of cohomology.
* `New.Variety.Comparison`: a functor φ : C' ⥤ C with a map φ ⋙ F ⟶ F' of coefficients; its `pull`
  along α : N' ⟶ φ ⋙ N maps Ext^n(N, F) to Ext^n(N', F').
* `New.Variety.EtaleChart`: a chart of X: a k-algebra R with finitely many étale coordinates and a
  point y in X(R) that embeds Spec R as an open subfunctor.
* `New.Variety.pointMap`: the map h_A → Y corresponding to a point y of Y(A) by the Yoneda lemma;
  here h_A = `New.Variety.reprBy A` is the functor of maps out of A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

noncomputable section

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.CategoryTheory.Functor _root_.Function _root_.Module _root_.ExteriorAlgebra _root_.TrivSqZeroExt _root_.CommAlgCat _root_.Pi _root_.CategoryTheory.Pi

namespace New.Variety

set_option backward.isDefEq.respectTransparency false

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ### Semilinear maps on exterior algebras -/

lemma exteriorMap_iotaMulti {d : ℕ} (v : Fin d → M) :
    exteriorMap m (ιMulti T d v) = ιMulti T' d (m ∘ v) := by
  simp [comp_def, ιMulti_apply, map_list_prod]

variable {k : Type} [CommRing k] (ι : Type) [Fintype ι] [LinearOrder ι]

/-! ### Functors on pairs: square-zero extension and exterior algebra -/

/-- For a finite set ι, the functor A ↦ (A, A^ι) from k-algebras to pairs; an algebra map acts
coordinatewise on A^ι. -/
abbrev HodgeTest.withIndex : CommAlg k ⥤ HodgeTest k where
  obj A := ⟨A, ι⟩
  map a := ⟨a, { toFun x := a ∘ x, map_add' := by simp, map_smul' := by aesop }⟩

variable {ι} {A B : CommAlg k} (f : A ⟶ B) (a) (v : ι → M')

open _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization
variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k) {C : Type _} [Category C]
  {P Q : HodgeTest k}

/-- For a test (A, A^ι), the basis of the exterior algebra ⋀_A A^ι over A formed by the wedge
products of standard basis vectors. -/
abbrev HodgeTest.formBasis {c : HodgeTest k} :
    Basis (Finset c.Index) c.baseAlg (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :=
  (basisFun c.baseAlg c.Index).ExteriorAlgebra

/-- Let f : P → Q be a morphism of pairs whose semilinear map f.2 sends the i-th standard basis
vector to the (j i)-th one, for an order embedding j. Then the induced map of exterior algebras
sends the basis form of a set s of indices (the wedge of its basis vectors in increasing order) to
the basis form of j(s). -/
lemma exteriorMap_formBasis (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = single (j i) 1) (s : Finset P.Index) :
    exteriorMap f.2 (P.formBasis s) = Q.formBasis (s.map j.toEmbedding) := by
  -- Both sides are wedges of basis vectors in increasing order; `j` keeps that order, so it turns
  -- the increasing enumeration of `s` into that of `s.map j`.
  have h_card : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have h_enum : (s.orderEmbOfFin rfl).trans j = (s.map j.toEmbedding).orderEmbOfFin h_card :=
    Finset.orderEmbOfFin_unique' h_card (by simp)
  simp [basis_apply_ofCard, h_basis, comp_def, ιMulti_family, Set.powersetCard.ofFinEmbEquiv,
    ιMulti_apply, map_list_prod, ← h_enum]

lemma HodgeTest.withIndex_map_snd_single (i : ι) :
    ((withIndex ι).map f).2 (single i 1) = single i 1 := by
  show f ∘ single i 1 = single i 1
  grind

/-- Let f : A → B be a map of k-algebras and x a form in ⋀_A A^ι. Under the map ⋀_A A^ι → ⋀_B B^ι
induced by f, the coordinate at a set s of indices in the basis of wedge products of standard basis
vectors (`formBasis`) is f applied to the coordinate of x at s. -/
lemma HodgeTest.repr_withIndex_map (x :
    ExteriorAlgebra ((withIndex ι).obj A).baseAlg
      (((withIndex ι).obj A).Index → ((withIndex ι).obj A).baseAlg))
    (s : Finset ((withIndex ι).obj B).Index) :
    formBasis.repr (exteriorMap ((withIndex ι).map f).2 x) s = f (formBasis.repr x s) := by
  -- Expand `x` in the basis; the map is `f`-semilinear and fixes the basis forms
  -- (`exteriorMap_formBasis`).
  have h_form (t : Finset ι) : exteriorMap ((withIndex ι).map f).2 (formBasis t) = formBasis t := by
    simpa using
      exteriorMap_formBasis ((withIndex ι).map f) (.refl _) (withIndex_map_snd_single f) t
  conv_lhs => rw [← formBasis.sum_repr x, _root_.map_sum]
  simp [h_form, Finsupp.single_apply]

/-- For a pair C = (A, M), the k-algebra projection A ⊕ M → A, (a, m) ↦ a, from the square-zero
extension. -/
abbrev HodgeTest.baseProj (C : HodgeTest k) : sqZeroExt C ⟶ C.baseAlg :=
  ofHom (fstHom k C.baseAlg (C.Index → C.baseAlg))

/-- Two morphisms of pairs P → Q are equal if their algebra maps f.1 and g.1 are equal and their
semilinear maps f.2 and g.2 agree on the standard basis vectors of P. -/
lemma HodgeTest.hom_ext {f g : P ⟶ Q} (h_ring : f.1 = g.1)
    (h_basis : ∀ i : P.Index, f.2 (single i 1) = g.2 (single i 1)) :
    f = g := by
  -- Once the algebra maps are identified, the two semilinear maps agree on a basis.
  obtain ⟨a, m⟩ := f
  obtain ⟨a', m'⟩ := g
  obtain rfl : a = a' := h_ring
  obtain rfl : m = m' := (basisFun P.baseAlg P.Index).ext fun i ↦ by simpa using h_basis i
  rfl

lemma HodgeTest.snd_sqZeroExt_map_apply (f : P ⟶ Q) (x : sqZeroExt.obj P) :
    (sqZeroExt.map f x).snd = f.2 x.snd := rfl

lemma HodgeTest.sqZeroExt_map_comp_baseProj (f : P ⟶ Q) :
    sqZeroExt.map f ≫ Q.baseProj = P.baseProj ≫ f.1 := rfl

/-! ### Hodge cohomology, scaling, localisation and base change -/

/-- For t in k and a functor F on pairs, the natural endomorphism of F induced on each pair (A, M)
by the identity of A and multiplication by t on M. -/
def HodgeTest.scaleModule (F : HodgeTest k ⥤ C) : F ⟶ F :=
  whiskerRight
    ({ app _ := ⟨𝟙 _, t • LinearMap.id⟩
       naturality X Y f := by
         refine hom_ext rfl fun i ↦ ?_
         -- `f.2` is semilinear over `f.1`, a map of `k`-algebras, which fixes `t • 1`.
         have h_smul : f.2 ((t • (1 : X.baseAlg)) • single i 1) = f.1 (t • 1) • f.2 (single i 1) :=
           f.2.map_smulₛₗ (t • 1) (single i 1)
         simpa [comp_snd_apply] using h_smul.symm } :
      𝟭 (HodgeTest k) ⟶ 𝟭 (HodgeTest k))
    F

/-- For t ∈ k, the endomorphism of the degree-q Hodge cohomology of N induced by (a, m) ↦ (a, tm) on
A ⊕ M. -/
abbrev HodgeH.scale : HodgeH N q →+ HodgeH N q :=
  H.map hodgeCoeff (HodgeTest.scaleModule t (HodgeTest.sqZeroExt ⋙ N)) q

/-- Objects of `HodgeTest k` are pairs (A, A^ι): a commutative k-algebra A with the free module on a
finite index set ι, and `withIndex ι` sends A to (A, A^ι). Let f : A → B be a map of k-algebras that
is a localisation at the powers of g. Then any morphism of pairs φ : (A, A^ι) → Z whose algebra map
φ.1 sends g to a unit factors uniquely through the morphism (A, A^ι) → (B, B^ι) induced by f. -/
lemma HodgeTest.existsUnique_lift_away (g : A) (h_loc : (Submonoid.powers g).IsLocalizationMap f)
    (Z : HodgeTest k) (φ : (withIndex ι).obj A ⟶ Z) (hg : IsUnit (φ.1 g)) :
    ∃! y : (withIndex ι).obj B ⟶ Z, (withIndex ι).map f ≫ y = φ := by
  -- A morphism out of `(B, B^ι)` is an algebra map with the images of the basis vectors. The
  -- algebra map is fixed by the universal property of the localisation, and `f` preserves the
  -- basis (`withIndex_map_snd_single`).
  let : Algebra A B := f.hom.toAlgebra
  have : Away g B := ⟨h_loc⟩
  -- The lift: the algebra map `B → Z` given by the localisation, and on the basis
  -- `single i 1 ↦ φ.2 (single i 1)`.
  let lift : (withIndex ι).obj B ⟶ Z :=
    ⟨ofHom (Away.liftAlgHom g hg), semilinearOfBasis _ fun i ↦ φ.2 (single i 1)⟩
  have h_lift : (withIndex ι).map f ≫ lift = φ :=
    hom_ext (Hom.ext (AlgHom.ext fun x ↦ Away.lift_eq g hg x)) fun i ↦ by
      rw [comp_snd_apply, withIndex_map_snd_single f i]
      exact semilinearOfBasis_single _ _ i
  have h_injective : Injective fun y : (withIndex ι).obj B ⟶ Z ↦ (withIndex ι).map f ≫ y := by
    intro y y' h_eq
    refine hom_ext ?_ fun i ↦ ?_
    · -- The algebra maps agree after the localisation map `f`, hence everywhere.
      have h_fst : f ≫ y.1 = f ≫ y'.1 := congrArg Sigma.fst h_eq
      exact Hom.ext (algHom_ext (.powers g) (congrArg Hom.hom h_fst))
    · -- On the basis vectors, which `f` sends to basis vectors.
      have h_snd : ((withIndex ι).map f ≫ y).2 (single i 1) =
          ((withIndex ι).map f ≫ y').2 (single i 1) :=
        congrArg (fun h : (withIndex ι).obj A ⟶ Z ↦ h.2 (single i 1)) h_eq
      rwa [comp_snd_apply, comp_snd_apply, withIndex_map_snd_single f i] at h_snd
  exact h_injective.existsUnique_of_mem_range ⟨lift, h_lift⟩

/-! ### The universal point of a chart -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.PlaceSpace
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The space of places of residue fields and its properness over the base

Spaces are functors from rings to sets (`New.Variety.PointFunctor`). For `s : Z ⟶ reprBy D` and a
point `x ∈ Z(C)`, the ring map under `x` is `baseRingMap s x : D ⟶ C`. The space of places is a form
of the Riemann–Zariski space. It is used to cover a proper functor `Z` over `D`.

A place of a `D`-algebra `P` is a prime `q` of `P` together with a valuation ring of `κ(q)` over
`D`. For `α : D ⟶ P`, the ring `T = prodValuationRing α` is the product of these valuation rings.
Each `t ∈ P` is a ratio `a t / b t` in it, with `a = numerator` and `b = denominator`. The space of
places `W` of a valuative lift `z`, with `z.point ∈ Z(T)`, has as points over `C` the classes of
maps `f : T → C`. Two maps are identified if they give the same point `Z.map f z.point` of `Z(C)`
and the same ratios `(f (a t) : f (b t))`.

* `New.Variety.IsProperOver`: properness, as a closed diagonal and a valuative criterion.
* `New.Variety.ResiduePlace.placeSpace`: the space of places `W`.
* `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a point of `W` in a local ring comes
  from one place.
* `New.Variety.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `D`.

Notions from other files:
* `New.Variety.reprBy D`: the functor `Hom(D, −)` represented by `D`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

noncomputable section

open _root_.Pi _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing.ResidueField _root_.Ideal.ResidueField _root_.Set _root_.algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

/-- For `α : D → P`, a place is a prime `q` of `P` together with a valuation ring `O` of the residue
field `κ(q)` that contains the image of `D`. -/
structure ResiduePlace where
  /-- A prime ideal of `P`. -/
  prime : PrimeSpectrum P
  /-- A valuation ring of the residue field of that prime. -/
  valuationSubring : ValuationSubring prime.asIdeal.ResidueField
  /-- The valuation ring contains the image of `D`. -/
  base_mem (d : D) : ↑(α d) ∈ valuationSubring

namespace ResiduePlace

/-- For α: D → P, the product of the valuation rings O over all places (q, O) of
`New.Variety.ResiduePlace`. -/
abbrev prodValuationRing : CommRingCat := of (∀ j : ResiduePlace α, j.valuationSubring)

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

/-- For a place j, the projection ring homomorphism from the product of all the valuation rings
to the valuation ring of j. -/
abbrev projHom : prodValuationRing α ⟶ of j.valuationSubring :=
  ofHom (evalRingHom (fun j ↦ j.valuationSubring) j)

/-- For a place j=(q,O), the residue field κ(q) of the prime q of P. -/
abbrev PlaceField : Type := j.prime.asIdeal.ResidueField

/-- The componentwise inclusion ∏ O → ∏ κ(q), both products over all places (q, O). -/
abbrev toFieldProd : prodValuationRing α ⟶ ⟨∀ j : ResiduePlace α, j.PlaceField⟩ :=
  ofHom (algebraMap ..)

lemma ne_zero_of_notMem_valuationSubring (h_notMem : ↑t ∉ j.valuationSubring) :
    ↑t ≠ (0 : j.PlaceField) :=
  fun h_zero ↦ by simp [h_zero] at h_notMem

open scoped _root_.Classical in
/-- For t∈P and a place (q,O), the element of O equal to 1 if the image of t in κ(q) lies in O,
and its inverse otherwise. -/
def denominator : j.valuationSubring :=
  if h : ↑t ∈ j.valuationSubring then 1 else
    ⟨t⁻¹, (j.valuationSubring.mem_or_inv_mem' t).resolve_left h⟩

/-- For t∈P and a place (q,O), the element of O given by the image of t in κ(q) times the
denominator. -/
def numerator : j.valuationSubring :=
  ⟨t * j.denominator t, by
    -- the product is `t` if `t ∈ j.valuationSubring`, and `t * t⁻¹ = 1` otherwise
    by_cases h_mem : ↑t ∈ j.valuationSubring
    · simp [denominator, h_mem]
    · simp [denominator, h_mem, mul_inv_cancel₀ (ne_zero_of_notMem_valuationSubring t j h_mem)]⟩

/-- For `f : prodValuationRing α ⟶ C` and `t ∈ P`, `f (denominator t)` and `f (numerator t)` are
coprime. -/
lemma isCoprime_denominator_numerator : IsCoprime (f (denominator t)) (f (numerator t)) := by
  -- At each place `denominator t = 1` or `numerator t = 1`, so
  -- `(1 - numerator t) * denominator t + numerator t = 1`.
  refine IsCoprime.map ⟨1 - numerator t, 1, ?_⟩ f.hom
  ext j
  by_cases h_mem : ↑t ∈ j.valuationSubring
  · simp [numerator, denominator, h_mem]
  · simp [numerator, denominator, h_mem, mul_inv_cancel₀
    (ne_zero_of_notMem_valuationSubring t j h_mem)]

/-- For `f : ∏ O → C`, the subring of pairs `(t, c)` in `P × C` with the following property: there
are `r`, `r'` in the product of the valuation rings such that `f r` is a unit, `r · t = r'` in
`∏ κ(q)`, and `f r · c = f r'`. -/
def fractionGraph : Subring (P × C) :=
  letI : Algebra (prodValuationRing α) C := f.hom.toAlgebra
  ((⊥ : Subalgebra (prodValuationRing α) _).saturation
    (_ ⊓ (IsUnit.submonoid C).comap (snd ((j : ResiduePlace α) → j.PlaceField) C))
      inf_le_left).toSubring.comap
    ((algebraMap P (∀ j : ResiduePlace α, j.PlaceField)).prodMap (RingHom.id C))

variable {f t s}
  {ξ : Z P}

/-- A pair `(t, c)` lies in the graph of `f` iff `f (numerator t) = f (denominator t) * c`. -/
lemma mem_fractionGraph {c : C} :
    (t, c) ∈ fractionGraph f ↔ f (numerator t) = f (denominator t) * c := by
  constructor
  · -- a witness: `r`, `r'` with `f r` a unit, `r' = r t` in the residue fields, `f r' = f r * c`
    rintro ⟨_, ⟨⟨r, rfl⟩, h_unit : IsUnit (f r)⟩, r', h⟩
    have h_snd : f r' = f r * c := congrArg Prod.snd h
    have h_fst (j : ResiduePlace α) : (r' j : PlaceField j) = r j * algebraMap P _ t :=
      congrFun (congrArg Prod.fst h) j
    -- at each place `numerator t = t * denominator t` and `r' = r * t`
    have h_key : r * numerator t = denominator t * r' := by
      ext j
      change (r j : j.PlaceField) * (algebraMap P _ t * denominator t j) = denominator t j * r' j
      rw [h_fst, ← mul_assoc, mul_comm]
    refine h_unit.mul_left_cancel ?_
    calc f r * f (numerator t) = f (denominator t) * f r' := by rw [← map_mul, h_key, map_mul]
      _ = f r * (f (denominator t) * c) := by rw [h_snd, mul_left_comm]
  · -- `f (denominator t)` divides `f (numerator t)` and is coprime to it, so it is a unit: the
    -- witness is `denominator t`, `numerator t`
    intro h
    have h_unit : IsUnit (f (denominator t)) :=
      (isCoprime_denominator_numerator f t).isUnit_of_dvd ⟨c, h⟩
    refine ⟨_, ⟨⟨denominator t, rfl⟩, h_unit⟩, numerator t, Prod.ext ?_ h⟩
    -- at each place `numerator t = t * denominator t`
    ext j
    exact mul_comm (algebraMap P j.PlaceField t) (denominator t j)

/-! ### The space of places and its loci -/

variable {z}
  {R : Type}
  [CommRing R]
  [IsLocalRing R]
  {q : Ideal P}
  [M : q.IsMaximal]

/-- A ring map `g : P ⟶ F` to a field factors through the residue field of some prime `q` of
`P`. -/
lemma exists_algebraMap_residueField_comp_eq (g : P ⟶ of F) :
    ∃ᵉ (q : PrimeSpectrum P) (l : of q.asIdeal.ResidueField ⟶ of F),
      ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l = g := by
  -- Take `q = ker g`: elements outside it go to units of the field `F`.
  have := ker_isPrime g.hom
  have h_unit : (ker g.hom).primeCompl ≤ (IsUnit.submonoid F).comap g.hom := fun p hp ↦ .mk0 _ hp
  exact ⟨⟨ker g.hom, inferInstance⟩, ofHom (lift _ g.hom le_rfl h_unit),
    hom_ext (RingHom.ext (lift_algebraMap _ g.hom le_rfl h_unit))⟩

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

variable {z J B x}

/-- Through the place `j`, an element `t` with residue in the valuation ring of `j` has as value the
image of that residue. -/
lemma mem_fractionGraph_projHom {φ : of j.valuationSubring ⟶ C} (t : P)
    (h_mem : ↑t ∈ j.valuationSubring) :
    (t, φ ⟨t, h_mem⟩) ∈ fractionGraph (j.projHom ≫ φ) := by
  simp [mem_fractionGraph, numerator, denominator, h_mem]

/-! ### Points in local rings, and properness -/

end ResiduePlace

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Voronoi
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: the generalised Bernoulli numbers of all characters mod N, corrected where they vanish for
reasons of parity, are the eigenvalues of one integer matrix. Its determinant is nonzero
(`New.OddPart.sum_mul_bernoulli_ne_zero`), is divisible by each eigenvalue, and is bounded by
the Fourier series of the Bernoulli polynomial. Voronoi's congruence
(`New.OddPart.voronoi_congruence_bernoulli`) links the Bernoulli numbers to the Stickelberger sums;
it rests on a congruence for power sums along an arithmetic progression
(`New.OddPart.exists_sq_dvd_factorial_mul_sum_pow_sub`).

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024.
-/

open _root_.GRHReadable.Finset _root_.Finset _root_.DirichletCharacter _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Polynomial _root_.Complex _root_.NeZero _root_.ZMod _root_.Real

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-- The twisted Bernoulli sums of the right parity are nonzero. Let `χ` be a complex Dirichlet
character mod `N` with `χ(-1) = -(-1) ^ e`, let `e ≥ 1`, and let `β a` be the integer
`(e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then `∑ χ(a) β a ≠ 0`, the sum over `0 ≤ a < N`. -/
theorem sum_mul_bernoulli_ne_zero (χ : DirichletCharacter ℂ N) (he : e ≠ 0)
    (hχ : χ (-1) = -(-1) ^ e) (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    ∑ a : ZMod N, χ a * β a.val ≠ 0 := by
  have h_LFunction_ne : χ.LFunction (-e) ≠ 0 := by
    rw [Ne, LFunction_neg_nat_eq_zero_iff N e χ he, hχ, neg_eq_self]
    simp
  simp [sum_mul_bernoulli_eq_neg_mul_LFunction N e χ he β hβ, h_LFunction_ne, factorial_ne_zero,
    cast_add_one_ne_zero, ne N]

omit [NeZero N] in
/-- Voronoi's congruence, twisted by a Dirichlet character χ mod N. For f = N m and c ≡ 1 mod N
prime to m, (c ^ (e + 1) - 1) ∑ χ(t) t ^ (e + 1) ≡ (e + 1) c ^ e f ∑ ⌊c t / f⌋ t ^ e χ(t) modulo f²,
both sums over 0 ≤ t < f. -/
lemma voronoi_congruence {O : Type*} [CommRing O] (χ : DirichletCharacter O N) {f m c : ℕ}
    [NeZero f] (hf : f = N * m) (hcm : m.Coprime c) (hcN : c ≡ 1 [MOD N]) :
    (f : O) ^ 2 ∣
      (c ^ (e + 1) - 1) * ∑ t : ZMod f, χ t.val * t.val ^ (e + 1) -
        (e + 1) * c ^ e * f * ∑ t : ZMod f, ↑(c * t.val / f) * (χ t.val * t.val ^ e) := by
  -- Substitute `t ↦ c t` in the copy of the sum `∑ χ(t) t^(e+1)` without the factor `c^(e+1)`,
  -- and compare term by term.
  have h_c_coprime : c.Coprime f := by simpa [hf] using hcN.coprime_of_modEq_one.mul_right hcm.symm
  have h_c_eq_one : (c : ZMod N) = 1 := mod_cast (natCast_eq_natCast_iff c 1 N).mpr hcN
  rw [sub_one_mul, mul_sum, sub_sub, dvd_sub_comm,
    ← Equiv.sum_comp (unitOfCoprime c h_c_coprime).mulLeft, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine dvd_sum fun t _ ↦ ?_
  -- The representative of `c t` is `c t - f k`, with `k = ⌊c t / f⌋`. Expand its power to first
  -- order in `f k`.
  set k : ℕ := c * t.val / f with hk
  have h_binomial : ((f : O) * -k) ^ 2 ∣ (c * t.val + f * -k) ^ (e + 1) -
      (c * t.val) ^ e * (f * -k) * (e + 1) - (c * t.val) ^ (e + 1) := by
    simpa using sq_dvd_add_pow_sub_sub ((f : O) * -k) (c * t.val) (e + 1)
  refine .trans ⟨(k : O) ^ 2, by ring⟩ (h_binomial.trans ⟨χ t.val, ?_⟩)
  -- `χ` has the same value at `c t - f k` and at `t`, as `N ∣ f` and `c ≡ 1`; the rest is `ring`.
  simp [val_mul, (c * _).mod_def, mul_div_le, k, hf, h_c_eq_one, natCast_self]
  ring

/-- Voronoi's congruence for the Stickelberger sums. Let `χ` be a character mod `N` with values in
a commutative ring without additive torsion, let `c ≡ 1 mod N` be prime to `m ≥ 1`, and let
`β a = (e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then
`(e + 2)! (e + 1) N c ^ e ∑ ⌊c a / (N m)⌋ a ^ e χ(a) ≡ (c ^ (e + 1) - 1) ∑ χ(a) β a` modulo `m`,
the first sum over `0 ≤ a < N m` and the second over `0 ≤ a < N`. -/
theorem voronoi_congruence_bernoulli {O : Type*} [CommRing O] [HasUniqueDiv O]
    (χ : DirichletCharacter O N) {m c : ℕ} [NeZero m] (hcm : m.Coprime c) (hcN : c ≡ 1 [MOD N])
    (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    (m : O) ∣
      (e + 2)! * (e + 1) * N * c ^ e * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * χ a) -
        (c ^ (e + 1) - 1) * ∑ a : ZMod N, χ a * β a.val := by
  -- Multiply the congruence for power sums modulo `(N m)²` by `(e + 2)!`, replace
  -- `(e + 2)! ∑ χ(t) t ^ (e + 1)` by `m ∑ χ(a) β a` modulo `m²`, and divide by `m`.
  have h_range : ∀ (f : ℕ) [NeZero f] (F : ℕ → O), (range f).sum F = ∑ a : ZMod f, F a.val
    | _ + 1, _ => sum_range
  have h_class (a : ℕ) : (m : O) ^ 2 ∣
      χ a * ((e + 2)! * ∑ i ∈ range m, ((a : O) + i * N) ^ (e + 1) - β a * m) := by
    obtain ⟨β', hβ', h_dvd⟩ := exists_sq_dvd_factorial_mul_sum_pow_sub N e a
    obtain rfl : β' = β a := Int.cast_injective (hβ'.trans (hβ a).symm)
    exact .mul_left (by simpa using map_dvd (Int.castRingHom O) (h_dvd m)) _
  have h_split : (e + 2)! * ∑ t ∈ range (N * m), χ t * (t : O) ^ (e + 1) -
      m * ∑ a ∈ range N, χ a * β a =
      ∑ a ∈ range N, χ a * ((e + 2)! * ∑ i ∈ range m, ((a : O) + i * N) ^ (e + 1) - β a * m) := by
    rw [sum_range_mul_eq_sum_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_mul, natCast_self, mul_zero, add_zero, ← mul_sum]
    ring
  obtain ⟨w, hw⟩ : (m : O) ^ 2 ∣ (e + 2)! * ∑ t ∈ range (N * m), χ t * (t : O) ^ (e + 1) -
      m * ∑ a ∈ range N, χ a * β a := by
    simpa only [h_split] using dvd_sum fun a _ ↦ h_class a
  obtain ⟨v, hv⟩ : ((N * m : ℕ) : O) ^ 2 ∣
      (c ^ (e + 1) - 1) * ∑ t : ZMod (N * m), χ t.val * t.val ^ (e + 1) -
        (e + 1) * c ^ e * (N * m : ℕ) *
          ∑ t : ZMod (N * m), ↑(c * t.val / (N * m)) * (χ t.val * t.val ^ e) :=
    voronoi_congruence N e χ (f := N * m) rfl hcm hcN
  refine ⟨(c ^ (e + 1) - 1) * w - (e + 2)! * N ^ 2 * v, nsmul_right_injective (ne m) ?_⟩
  simp only [h_range, natCast_zmod_val, nsmul_eq_mul, Nat.cast_mul, mul_comm _ (χ _)] at hw hv ⊢
  linear_combination (c ^ (e + 1) - 1) * hw - (e + 2)! * hv

/-- Such a matrix has nonzero determinant if no complex eigenvalue `∑ χ t * g t` is zero. -/
lemma det_ne_zero_of_forall_sum_mul_ne_zero (g : ZMod N → ℤ)
    (hg : ∀ χ : DirichletCharacter ℂ N, ∑ t : ZMod N, χ t * g t ≠ 0) :
    (of fun s t : (ZMod N)ˣ ↦ g (t / s).val).det ≠ 0 := by
  -- A vector in the left kernel is orthogonal to all characters, so it is zero.
  have h_eigen := mulVec_mulChar_eq_sum_smul N g ℂ
  set T : Matrix (ZMod N)ˣ (ZMod N)ˣ ℤ := of fun s t ↦ g (t / s).val
  intro h_det
  obtain ⟨w, hw_ne, hw⟩ :
      ∃ w ≠ (0 : (ZMod N)ˣ → ℂ), w ᵥ* (T.map (↑) : Matrix (ZMod N)ˣ (ZMod N)ˣ ℂ) = 0 :=
    exists_vecMul_eq_zero_iff.mpr ((Int.cast_det T).symm.trans (by simp [h_det]))
  have h_orth (χ : DirichletCharacter ℂ N) : w ⬝ᵥ (fun t : (ZMod N)ˣ ↦ χ t.val) = 0 := by
    simpa [dotProduct_mulVec, hw, hg] using congr_arg (dotProduct w) (h_eigen χ)
  refine hw_ne (funext fun a ↦ ?_)
  -- Sum the orthogonality relations against `χ a⁻¹`; by orthogonality of characters this is
  -- `φ N * w a`.
  have h_sum : ∑ χ : DirichletCharacter ℂ N, (w ⬝ᵥ fun t : (ZMod N)ˣ ↦ χ t.val) * χ a⁻¹ = 0 := by
    simp [h_orth]
  simpa [dotProduct, sum_mul, sum_comm, ← mul_sum, mul_assoc, ← map_mul, NeZero.ne N,
    sum_characters_eq, -map_units_inv, Units.val_inj] using h_sum

/-- For `N, e ≥ 1` there is an integer `1 ≤ X ≤ 2^{(N+e+3)^6}` with the Stickelberger property
`New.OddPart.IsStickelbergerBound N e X`, namely a divisibility condition for each prime together
with a congruence for the Stickelberger sums. It comes from one integer matrix over the units mod
`N` whose eigenvalues are built from the twisted Bernoulli sums; Voronoi's congruence links these
sums to the Stickelberger sums.

This is a finite-level analogue of the interpolation property of Kubota–Leopoldt ℓ-adic L-functions
at negative integers; no ℓ-adic L-function appears, and the interpolation formula itself is not
asserted. -/
lemma exists_isStickelbergerBound (he : e ≠ 0) :
    ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X := by
  -- Let `b t = (e + 2)! N ^ (e + 1) B_{e+1}(t / N)`, an integer. `X` is the product of the two
  -- possible factors of the first clause and of `|det T|`, where the integer matrix `T` has one
  -- eigenvalue `∑ ψ t * g t = 2 ∑ ψ t * b t + (-1) ^ e + ψ (-1)` for each character `ψ` mod `N`.
  have hN : N ≠ 0 := ne N
  obtain ⟨b, hb_rat⟩ : ∃ b : ℕ → ℤ, ∀ t : ℕ,
      (b t : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((t : ℚ) / N) := by
    choose b hb _ using exists_sq_dvd_factorial_mul_sum_pow_sub N e
    exact ⟨b, hb⟩
  -- `17 M` will bound `|b t|` for `0 ≤ t ≤ N`.
  let M : ℕ := (e + 2)! * N ^ (e + 1) * (e + 1)!
  have hb (K : Type) [RCLike K] (t : ℕ) :
      b t = (e + 2)! * N ^ (e + 1) * aeval (t / N : K) (bernoulli (e + 1)) := by
    have h_cast := congr_arg (algebraMap ℚ K) (hb_rat t)
    rw [map_mul, ← aeval_algebraMap_apply_eq_algebraMap_eval] at h_cast
    simpa using h_cast
  let g (t : ZMod N) : ℤ :=
    2 * b t.val + (if t = 1 then (-1) ^ e else 0) + if t = -1 then 1 else 0
  let T : Matrix (ZMod N)ˣ (ZMod N)ˣ ℤ := of fun s t ↦ g (t / s).val
  -- No complex eigenvalue is zero: the sum `∑ χ t * b t`, a nonzero multiple of `L(χ, -e)`,
  -- vanishes exactly when `χ (-1) = (-1) ^ e`, that is, when `(-1) ^ e + χ (-1)` is `±2`, not `0`.
  have h_eigen_ne (χ : DirichletCharacter ℂ N) : ∑ t, χ t * g t ≠ 0 := by
    have h_value : ∑ t, χ t * g t = 2 * ∑ t : ZMod N, χ t * b t.val + ((-1) ^ e + χ (-1)) := by
      simp [g, mul_add, sum_add_distrib, mul_sum, mul_left_comm, add_assoc]
    obtain hχ | hχ : χ (-1) = -(-1) ^ e ∨ χ (-1) = (-1) ^ e := by
      grind [even_or_odd χ, neg_one_pow_eq_ite, Even.eval_neg, Odd.eval_neg]
    · simpa [h_value, hχ] using sum_mul_bernoulli_ne_zero N e χ he hχ b hb_rat
    · have h_zero : χ.LFunction (-e) = 0 := (LFunction_neg_nat_eq_zero_iff N e χ he).mpr hχ
      simp [h_value, sum_mul_bernoulli_eq_neg_mul_LFunction N e χ he b hb_rat, h_zero, hχ,
        ← two_mul]
  let X : ℕ := ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
    (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * T.det.natAbs)
  refine ⟨X, ?_, ?_, fun {l} hl ↦ ?_, fun {c} hc_mod O _ _ _ χ hχ ↦ ?_⟩
  · simpa [X, tsub_eq_zero_iff_le, add_assoc, hN, he] using det_ne_zero_of_forall_sum_mul_ne_zero N
      g h_eigen_ne
  · have hb_lt (t : ℕ) (ht : t ≤ N) : |b t| < M * 17 := by
      have h_bound : |bernoulliFun (e + 1) (t / N)| < (e + 1)! * 17 :=
        abs_bernoulliFun_lt e he ⟨by positivity, div_le_one_of_le₀ (mod_cast ht) (by positivity)⟩
      simpa [← Int.cast_lt (R := ℝ), M, hb ℝ, abs_mul, mul_assoc, bernoulliFun] using
        mul_lt_mul_of_pos_left h_bound (by positivity : (0 : ℝ) < (e + 2)! * N ^ (e + 1))
    -- The entries of `T` are at most `34 M + 2 ≤ 64 M`.
    have h_entry (s t : (ZMod N)ˣ) : |T s t| ≤ M * 2 ^ 6 := by
      simp only [T, of_apply]
      grind [val_le, neg_one_pow_eq_ite]
    refine mul_sub_one_mul_le_two_pow_of_le N e ?_
    simpa [← Int.ofNat_le, M] using T.det_le (abv := .abs) h_entry
  · exact exists_modEq_one_coprime_dvd_of_prime N e hl T.det.natAbs
  -- The eigenvalue divides `det T` (apply the adjugate), hence `X`.
  have h_eigen : T.map (↑) *ᵥ (fun t ↦ χ t.val) = (∑ t, χ t * g t) • fun t ↦ χ t.val :=
    mulVec_mulChar_eq_sum_smul N g O χ
  have h_adj := congr_arg (adjugate (T.map (↑)) *ᵥ ·) h_eigen
  have h_dvd : ∑ t, χ t * g t ∣ (T.det : O) := ⟨_, by
    simpa [adjugate_mul, mulVec_smul, ← Int.cast_det, smul_mulVec] using congr_fun h_adj 1⟩
  obtain ⟨u, hu⟩ : ∑ t, χ t * g t ∣ (X : O) :=
    h_dvd.trans (by simp [X, ← mul_assoc, ← sign_mul_self])
  -- By the parity `hχ` the eigenvalue is `2 ∑ χ t * b t`; apply Voronoi's congruence.
  have h_parity : ∑ t, χ t * g t = 2 * ∑ t : ZMod N, χ t * b t.val := by
    simp [g, mul_add, sum_add_distrib, hχ, mul_sum, mul_left_comm]
  refine ⟨u * ((e + 2)! * (e + 1) * N * c ^ e), fun m _ hm ↦ ?_⟩
  obtain ⟨v, hv⟩ : (m : O) ∣
      (e + 2)! * (e + 1) * N * c ^ e * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * χ a) -
        (c ^ (e + 1) - 1) * ∑ a : ZMod N, χ a * b a.val :=
    voronoi_congruence_bernoulli N e χ hm hc_mod b hb_rat
  refine ⟨-2 * u * v, ?_⟩
  rw [hu, h_parity]
  linear_combination -2 * u * hv

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.MultivariatePolynomials
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Multivariate polynomials: cost of vanishing, homogenization, Nullstellensatz, Hensel

This file collects lemmas on polynomials in several variables and on algebras of finite type. They
cover commuting partial derivatives, generation by products of polynomials in two sets of variables,
the cost of monomials of polynomials that vanish to high order, and homogenization along a linear
form.

## Main definitions and results

* `New.exists_le_weight_of_mem_vanishingIdeal_pow`: a nonzero polynomial that vanishes to order `d`
  at enough suitable points has a monomial of cost at least `d`.
* `New.exists_isHomogeneous_sub_one_dvd_sub` replaces a polynomial `P` of total degree at most `N`
  by a form `G`, homogeneous of degree `N`, congruent to `P` modulo `F - 1` for a given linear form
  `F`. So `G` and `P` have the same value at every point where `F` equals `1`
  (`New.exists_homogenization`); points are `R`-algebra maps `φ` out of the polynomial ring, with
  values in algebras in `Type`.
* `New.nullstellensatz_exists_le_ker`: the weak Nullstellensatz for an algebra of finite type, with
  points written as `k`-algebra homomorphisms `A → k`.
* `New.exists_mem_colon_of_tangent`: a criterion for an ideal to cut out a section of an affine
  scheme of finite type near a point. Tangent vectors at a `k`-valued point `o` along the fibre are
  the `V`-algebra maps to the dual numbers `k[ε]` that reduce to `o`.
* `New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel` is a several-variable Hensel lemma
  for systems `x i = p i (x)` whose coefficients lie in the maximal ideal. Over a local domain in
  which every monic polynomial of positive degree has a root
  (`New.Variety.IsAbsIntegrallyClosedLocal`), it follows from the local structure of étale algebras:
  a standard étale algebra is given by a monic polynomial, whose residual root lifts.

## Relation to the literature

All results are known. `New.exists_le_weight_of_mem_vanishingIdeal_pow` is a form of the
Combinatorial Nullstellensatz with multiplicity, over any field. Each variable u has a positive
integer κ(u) and the weight 1/κ(u). In place of a grid it uses a set of at least ∏κ(u) points at
which each u^κ(u) agrees with a polynomial of lower weighted degree. A nonzero polynomial vanishing
to order d at all these points then has a monomial of weighted degree at least d. Source: Alon,
Combinatorial Nullstellensatz (1999); Ball–Serra, Punctured combinatorial Nullstellensätze (2009).
-/

/-! ## Partial derivatives of multivariate polynomials commute -/

/-! ## Polynomials in two covering sets of variables -/

/-!
## Vanishing to order d and the cost of monomials

Each variable `u` has the cost `1/κ_u`, and a monomial costs the sum of the costs of its variables.
-/

/-! ## Homogenization with respect to a linear form -/

section Homogenization

open _root_.MvPolynomial

/-- Homogenization by a linear form `F`: a polynomial `P` of total degree at most `N` is congruent
modulo `F - 1` to a homogeneous polynomial `G` of degree `N`. -/
lemma New.exists_isHomogeneous_sub_one_dvd_sub {ι R : Type*} {N : ℕ} [CommRing R]
    {F : MvPolynomial ι R} (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R)
    (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧ F - 1 ∣ G - P := by
  -- Multiply the homogeneous component of degree `n` of `P` by `F ^ (N - n)` and add up.
  let G : MvPolynomial ι R :=
    ∑ n ∈ .range (P.totalDegree + 1), F ^ (N - n) * homogeneousComponent n P
  refine ⟨G, IsHomogeneous.sum _ _ N fun n hn ↦ ?_, ?_⟩
  · have h_le : n ≤ N := (Finset.mem_range_succ_iff.1 hn).trans hP
    simpa [h_le] using (hF.pow (N - n)).mul (P.homogeneousComponent_isHomogeneous n)
  · have h_sub : G - P =
        ∑ n ∈ .range (P.totalDegree + 1), (F ^ (N - n) - 1) * homogeneousComponent n P := by
      simp only [G, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
    rw [h_sub]
    exact Finset.dvd_sum fun n _ ↦ (sub_one_dvd_pow_sub_one F (N - n)).mul_right _

/-- Homogenization by a linear form `F`: for a polynomial `P` over `R` of total degree at most `N`
there is a homogeneous `G` of degree `N` with `φ G = φ P` for every `R`-algebra map `φ` to an
algebra in `Type` (universe zero) with `φ F = 1`. -/
lemma New.exists_homogenization {ι R : Type*} {N : ℕ} [CommRing R] {F : MvPolynomial ι R}
    (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R) (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] (φ : MvPolynomial ι R →ₐ[R] A),
        φ F = 1 → φ G = φ P := by
  obtain ⟨G, hG, h_dvd⟩ := New.exists_isHomogeneous_sub_one_dvd_sub hF P hP
  exact ⟨G, hG, fun φ hφ ↦ by simpa [hφ, sub_eq_zero] using map_dvd φ h_dvd⟩

end Homogenization

/-! ## The weak Nullstellensatz for finite type algebras -/

/-! ## Nakayama's lemma in tangent form -/

section TangentNakayama

open _root_.DualNumber _root_.Module _root_.RingHom _root_.Algebra _root_.FinitePresentation _root_.Module.FinitePresentation _root_.RingHom.FinitePresentation _root_.Algebra.FinitePresentation _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Module.Quotient _root_.Ideal.Quotient _root_.TrivSqZeroExt

/-- Nakayama's lemma in tangent form. Let `x : S → V` be a section of a finite type `V`-algebra,
`o : S → k` the field-valued point on it given by `V → k`, and `I ⊆ ker x` an ideal. If every
lift `w` of `o` to the dual numbers `k[ε]` that kills `I` has zero `ε`-part (no nonzero tangent
vector along the fibre kills `I`), then `I` generates `ker x` near `o`: some `b` with `o b ≠ 0`
has `b * ker x ⊆ I`. -/
lemma New.exists_mem_colon_of_tangent {V S k : Type*} [CommRing V] [CommRing S] [Algebra V S]
    [FiniteType V S] [Field k] [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}
    (ho : (ofId V k).comp x = o) {I : Ideal S} (hI : I ≤ ker x)
    (h_tan : ∀ w : S →ₐ[V] k[ε], (∀ s : S, (w s).fst = o s) → I ≤ ker w → ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (ker x), o b ≠ 0 := by
  -- Otherwise the point `P` under `o` is in the support of the finite module `M = ker x / I`, so
  -- `M` has a non-zero functional `l` with values in the residue field of `P`. Composed with the
  -- projection `a ↦ a - x a` onto `ker x`, it is a tangent vector at `o` that kills `I`; by
  -- `h_tan` it vanishes, so `l = 0`.
  algebraize [x.toRingHom]
  let P : PrimeSpectrum S := PrimeSpectrum.comap o.toRingHom ⊥
  let M : Submodule S (S ⧸ I) := Submodule.map I.mkQ (ker x)
  -- `V` is finitely presented over `S` via `x`, so `ker x` is finitely generated
  have : Algebra.FinitePresentation S V := of_restrict_scalars_finitePresentation V S V
  have : Module.Finite S (ker x) :=
    .of_fg (ker_fG_of_surjective (ofId S V) fun v ↦ ⟨algebraMap V S v, x.commutes v⟩)
  by_contra! h_colon
  have h_le : I.colon (ker x) ≤ P.asIdeal := h_colon
  have hP : P ∈ support S M :=
    mem_support_iff_of_finite.2 (I.annihilator_map_mkQ_eq_colon.trans_le h_le)
  obtain ⟨l, hl⟩ : ∃ l : M →ₗ[S] P.asIdeal.ResidueField, l ≠ 0 := by
    -- the fibre `κ(P) ⊗ M` is a non-zero vector space, so its dual is non-zero
    have h_fibre := (mem_support_iff_nontrivial_residueField_tensorProduct P).1 hP
    have : Nontrivial (M →ₗ[S] P.asIdeal.ResidueField) :=
      (LinearMap.liftBaseChangeEquiv _).nontrivial_congr.2 ((nontrivial_dual_iff _).2 h_fibre)
    exact exists_ne 0
  -- `ϖ a` is the class in `M` of the projection `a - x a` of `a` onto `ker x`
  let ϖ (a : S) : M := ⟨I.mkQ (a - ofId V S (x a)), Submodule.mem_map_of_mem (by simp)⟩
  have ϖ_add (s t : S) : ϖ (s + t) = ϖ s + ϖ t := by simp [ϖ, sub_add_sub_comm]
  have ϖ_const (r : V) : ϖ (algebraMap V S r) = 0 := by simp [ϖ, ← ZeroMemClass.zero_def]
  have ϖ_mul (s t : S) : ϖ (s * t) = s • ϖ t + algebraMap V S (x t) • ϖ s := by
    have h_leibniz : s * t - algebraMap V S (x (s * t)) =
        s * (t - algebraMap V S (x t)) + algebraMap V S (x t) * (s - algebraMap V S (x s)) := by
      simp only [map_mul]
      ring
    ext
    simp only [ϖ, h_leibniz, Submodule.coe_add, Submodule.coe_smul, ← map_smul, ← map_add,
      smul_eq_mul, ofId_apply]
  let κ : P.asIdeal.ResidueField →+* k :=
    ResidueField.lift P.asIdeal o.toRingHom le_rfl fun s ↦ .mk0 (o s)
  let D (s : S) : k := κ (l (ϖ s))
  have D_mul (s t : S) : D (s * t) = o s * D t + o t * D s := by
    have κ_smul (a : S) (c : P.asIdeal.ResidueField) : κ (a • c) = o a * κ c := by
      simp [smul_def, κ]
    have o_proj : o (algebraMap V S (x t)) = o t := by simp [← ho]
    simp only [D, ϖ_mul, map_add, map_smul, κ_smul, o_proj]
  -- the tangent vector `s ↦ o s + D s ε`; it is multiplicative by the Leibniz rule `D_mul`
  let w : S →ₐ[V] k[ε] :=
    { toFun s := inl (o s) + inr (D s)
      map_one' := by simp [D, ϖ, ← ZeroMemClass.zero_def]
      map_mul' s t := by simp [D_mul, TrivSqZeroExt.ext_iff, mul_comm (o t)]
      map_zero' := by simp [D, ϖ, ← ZeroMemClass.zero_def]
      map_add' s t := by simp [D, ϖ_add, TrivSqZeroExt.ext_iff]
      commutes' r := by simp [D, ϖ_const, algebraMap_eq_inl'] }
  have w_ker : I ≤ ker w := fun s hs ↦ by
    simp [w, D, ϖ, ← ho, mem_ker.1 (hI hs), eq_zero_iff_mem.2 hs, ← ZeroMemClass.zero_def]
  have D_zero (s : S) : D s = 0 := by simpa [w] using h_tan w (by simp [w]) w_ker s
  -- on `ker x` the map `ϖ` is the projection onto `M`, and `κ` is injective
  refine hl (LinearMap.ext ?_)
  rintro ⟨_, q, hq, rfl⟩
  simpa [D, ϖ, mem_ker.1 hq] using D_zero q

end TangentNakayama

/-! ## Hensel's lemma in several variables -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.LineBundles
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LineBundle.picClass_pi _root_.GRHReadable.New.LineBundle.picClass_pow _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LandsIn end GRHReadable.New.LandsIn
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.LineBundle.IsIsomorphic end GRHReadable.New.LineBundle.IsIsomorphic
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Line bundles on schemes via ring-valued points: descent and the Picard group

Line bundles on a scheme `X` are described through ring-valued points `t : Spec A ⟶ X`, so that
restriction maps disappear. A function `f : New.PointFn X` gives an element of `A` for every such
point. `New.LandsIn t U` says that `t` lands in the open `U`, and `f` is regular on `U` when it is
natural in `A` on the points of `U`. The file shows that regular functions come from sections and
that functions, sections and frames descend along flat, surjective, quasi-compact morphisms, and it
defines the Picard group with its pull-back.

## Main definitions and results

* `New.LineBundle`: a line bundle as an open cover with a cocycle of regular functions, with the
  operations `New.LineBundle.pull`, `New.LineBundle.one`, `New.LineBundle.inv`,
  `New.LineBundle.mul`.
* `New.LineBundle.IsSection`, `New.LineBundle.IsFrame`, `New.LineBundle.IsIsomorphic`,
  `New.LineBundle.H0`: sections, nowhere vanishing sections, isomorphism, and the module of
  sections.
* `New.PointFn.exists_ofSection_glue`: descent of functions along a flat, surjective, quasi-compact
  morphism.
* `New.LineBundle.exists_isSection_eq_mul`, `New.LineBundle.exists_isFrame_of_fpqc`: descent of
  sections and of frames along a flat, surjective, quasi-compact morphism.
* `New.Pic`, `New.LineBundle.picClass`, `New.Pic.pull`: the Picard group, written additively, the
  class of a line bundle, and the pull-back along a morphism.
* `New.Pic.eq_zero_of_isLocalRing`: the Picard group of the spectrum of a local ring is trivial.

## Relation to the literature

These are standard facts on line bundles and faithfully flat descent, in the language of ring-valued
points.
-/

noncomputable section

/-! ## Functions on points, line bundles as cocycles, sections and frames -/

namespace New

/-!
## Gluing of morphisms, evaluation of sections and fpqc descent

* `New.PointFn.IsRegularOn.ext_of_dominant_of_isOpenCover`: regular functions are determined by
  their pull-backs along a quasi-compact, scheme-theoretically dominant morphism.
-/

section PointFunctions

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace.Opens _root_.AlgebraicGeometry.Scheme _root_.TopCat.Presheaf _root_.CategoryTheory.Hom _root_.AlgebraicGeometry.Scheme.Hom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.EffectiveEpi _root_.CategoryTheory.Category _root_.IsLocalRing _root_.AlgebraicGeometry.IsOpenImmersion
open _root_.TopologicalSpace (IsOpenCover)

variable {X Y : Scheme} {κ : Type}
  {U : X.Opens} {A B : CommRingCat} {f g : PointFn X} {t : Spec A ⟶ X} (p : Y ⟶ X) (s : Γ(X, U))

/-! ### Points that land in an open -/

/-- A point lands in the image of an open immersion `c : Spec R ⟶ X` exactly when it factors
through `c`. -/
lemma landsIn_opensRange {R : CommRingCat} {c : Spec R ⟶ X} [IsOpenImmersion c] :
    LandsIn t c.opensRange ↔ ∃ φ : R ⟶ A, Spec.map φ ≫ c = t := by
  refine ⟨fun ht ↦ ?_, fun ⟨φ, hφ⟩ ↦ by simp [← hφ, LandsIn]⟩
  have h_range : Set.range t ⊆ Set.range c := Set.range_subset_iff.2 fun y ↦ ht (mem_top y)
  exact ⟨preimage (IsOpenImmersion.lift c t h_range), by simp⟩

/-! ### Testing and gluing on a cover -/

/-- Two morphisms from `Y` are equal if they agree on every ring-valued point that lands in a
trivialising open of a line bundle `M` on `Y`. -/
lemma hom_ext_of_cover (M : LineBundle Y κ) {f g : Y ⟶ X}
    (h : ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ Y), LandsIn t (M.opens i) → t ≫ f = t ≫ g) :
    f = g :=
  hom_ext_of_isOpenCover M.isOpenCover h

/-! ### Effective epimorphisms -/

namespace PointFn

/-! ### Evaluation of sections -/

/-- Two `A`-valued points of an affine open `U` are equal if all sections over `U` have the same
value at them. -/
lemma point_eq_of_ofSection_eq {x t : Spec A ⟶ X} (hU : IsAffineOpen U) (ht : LandsIn t U)
    (hx : LandsIn x U) (h_val : ∀ s : Γ(X, U), ofSection s A t = ofSection s A x) : t = x := by
  have h_eval : evalSection t ht = evalSection x hx :=
    ConcreteCategory.hom_ext _ _ fun s ↦ by rw [← ofSection_eq ht, ← ofSection_eq hx, h_val]
  rw [← map_evalSection_fromSpec hU ht, h_eval, map_evalSection_fromSpec hU hx]

end PointFn

end PointFunctions

/-!
## Descent of sections and frames, the Picard group and its pull-back

* `New.LineBundle.IsIsomorphic.exists_isFrame`, `New.LineBundle.IsIsomorphic.mul`: having a frame
  is invariant under isomorphism, and isomorphism is compatible with tensor products.
-/

section PicardGroup

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.PointFn _root_.Ring _root_.GRHReadable.New.LandsIn _root_.GRHReadable.New.LineBundle

variable {X Y Z : Scheme} {ι κ : Type}
  {A : CommRingCat} {L : LineBundle X ι} {M : LineBundle X κ} {u s : ι → PointFn X}
  (K : LineBundle X ι) (p : Y ⟶ X) (q : Z ⟶ Y)

namespace LineBundle

/-- Let `π : Y ⟶ X` be flat, surjective and quasi-compact, and let `u` be a section of the
pullback of `M ⊗ L⁻¹` along `π` whose value at a point of `Y` depends only on its image in `X`.
Then the product of `u` with a section `s` of `L` descends to a section `r` of `M`, with `r i`
zero off `M.opens i`, which is a frame if `u` and `s` are frames. -/
lemma exists_section_mul (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : κ × ι → PointFn Y} (hu : ((M.mul L.inv).pull π).IsSection u) (hs : L.IsSection s)
    (h_fibre : ∀ (i : κ × ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t = u i B t') :
    ∃ r : κ → PointFn X,
      (M.IsSection r ∧ ∀ (i : κ) (A : CommRingCat) (t : Spec A ⟶ X),
        ¬LandsIn t (M.opens i) → r i A t = 0) ∧
      (∀ (i : κ) (a : ι) (A : CommRingCat) (t : Spec A ⟶ Y),
        LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) →
          r i A (t ≫ π) = u (i, a) A t * s a A (t ≫ π)) ∧
      (((M.mul L.inv).pull π).IsFrame u → L.IsFrame s → M.IsFrame r) := by
  obtain ⟨r, r_sec, r_zero, r_eq⟩ := exists_isSection_eq_mul π hu hs h_fibre
  exact ⟨r, ⟨r_sec, r_zero⟩, r_eq,
    fun u_frame s_frame ↦ r_sec.isFrame_of_eq_mul π u_frame s_frame r_eq⟩

/-- fpqc descent: a line bundle L on X has a nowhere vanishing global section if its pull-back
along a flat, surjective, quasi-compact π: Y → X has one whose values at ring-valued points
depend only on their images under π. -/
lemma exists_isFrame_of_fpqc (π : Y ⟶ X) [Flat π] [Surjective π] [QuasiCompact π]
    {u : ι → PointFn Y} (hu : (L.pull π).IsFrame u)
    (h_fibre : ∀ (i : ι) (B : CommRingCat) (t t' : Spec B ⟶ Y), t ≫ π = t' ≫ π →
      LandsIn (t ≫ π) (L.opens i) → u i B t = u i B t') :
    ∃ s : ι → PointFn X, L.IsFrame s := by
  -- Read `u` as a frame of the pull-back of `L ⊗ one⁻¹` and multiply it by the frame `1` of
  -- `one`.
  have u_frame : ((L.mul one.inv).pull π).IsFrame fun a ↦ u a.1 := by
    aesop (add simp [IsFrame, IsSection, IsRegularOn])
  have one_frame : (one : LineBundle X Unit).IsFrame 1 := by simp [IsFrame, IsSection, IsRegularOn]
  obtain ⟨s, s_sec, -, s_eq⟩ := exists_isSection_eq_mul π u_frame.1 one_frame.1
    fun a B t t' h_image ha ↦ h_fibre a.1 B t t' h_image (landsIn_inf.1 ha).1
  exact ⟨s, s_sec.isFrame_of_eq_mul π u_frame one_frame s_eq⟩

/-- If `u` is a frame of `L`, every section `s` of `L` is `c * u` at the points of the cover, for a
global function `c` on `X`. -/
lemma IsFrame.exists_eq_mul (hu : L.IsFrame u) (hs : L.IsSection s) :
    ∃ c : Γ(X, ⊤), ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      s i A t = (ofSection c * u i) A t := by
  -- the quotients `s i / u i` agree on overlaps, so they glue to a global function `c`
  obtain ⟨⟨inv_regular, inv_eq⟩, -⟩ := hu.inv
  obtain ⟨s_regular, s_eq⟩ := hs
  have h_agree (a b : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ha : LandsIn t (L.opens a))
      (hb : LandsIn t (L.opens b)) :
      inverse (u a A t) * s a A t = inverse (u b A t) * s b A t := by
    have h_inv : inverse (u a A t) = L.transition b a A t * inverse (u b A t) :=
      inv_eq a b A t ha hb
    rw [h_inv, s_eq a b A t ha hb]
    linear_combination (inverse (u b A t) * s b A t) * transition_mul_transition L hb ha
  obtain ⟨c, hc⟩ : ∃ c : Γ(X, ⊤), ∀ (a : ι) (A : CommRingCat) (t : Spec A ⟶ X),
      LandsIn t (L.opens a) → ofSection c A t = inverse (u a A t) * s a A t := by
    simpa using exists_ofSection_glue (𝟙 X) (U := ⊤) L.isOpenCover
      (fun a A t ↦ inverse (u a A t) * s a A t)
      (fun a ↦ ((inv_regular a).mul (s_regular a)).mono (by simp)) (by simpa using h_agree)
  refine ⟨c, fun i A t hi ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hc i A t hi, mul_right_comm,
    inverse_mul_cancel _ (hu.2 i A t hi), one_mul]

end LineBundle

open _root_.Equiv _root_.GRHReadable.New.LineBundle.IsIsomorphic _root_.Quotient _root_.CategoryTheory.Quotient

/-! ### The Picard group -/

/-- A line bundle with zero class in the Picard group has a nowhere vanishing section. -/
lemma LineBundle.exists_isFrame_of_picClass_eq_zero (h_zero : L.picClass = 0) :
    ∃ s : ι → PointFn X, L.IsFrame s :=
  (picClass_eq_iff.1 (h_zero.trans picClass_one.symm)).exists_isFrame
    ⟨1, by simp [IsFrame, IsSection, IsRegularOn]⟩

end PicardGroup

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space, linear systems and projective embeddings, with Segre and Veronese

This file treats projective space `New.ProjSpace ι = Proj ℤ[X i]` and maps to it through ring-valued
points. A linear system (`New.LineBundle.IsLinearSystem`) is a line bundle given by a cover `U i`
and functions `g i j`. Each `g i j` is regular on all of `U i` and plays the part of `s j / s i`. A
projective embedding is a linear system `L` on `X` with a proper morphism `s : X ⟶ S`. In it, two
points of one chart with the same coordinates and the same image in `S` are equal. The file shows
that such embeddings determine morphisms and pass to closed subschemes and composites.

## Main definitions and results

* `New.ProjSpace.hyperplaneBundle`, `New.ProjSpace.isLinearSystem_hyperplaneBundle`: the standard
  charts with `g i j = X j / X i` form a linear system.
* `New.LineBundle.IsHomogeneousCoords`: homogeneous coordinates of a point. Under a projective
  embedding, a point that lies in some chart is determined by its coordinates and its image in the
  base (`New.LineBundle.IsProjEmbedding.eq_of_isHomogeneousCoords`). A vector with a unit entry is a
  vector of coordinates of some point of projective space
  (`New.ProjSpace.exists_isHomogeneousCoords`).
* `New.LineBundle.IsProjEmbedding`, `New.isProjEmbedding_projSpace`: projective embeddings, by
  linear systems that separate points. Projective space over a base, with a finite index set, is
  one.
* `New.LineBundle.exists_picClass_eq_pull_hyperplane`,
  `New.LineBundle.IsLinearSystem.exists_hom_projSpace`: finite families of sections without common
  zero, and finite linear systems, come from maps to projective space.
* `New.LineBundle.IsProjEmbedding.exists_isClosedImmersion`: for finite `ι`, an embedding is a
  closed immersion into ℙ^ι × S.
* `New.LineBundle.isProjEmbedding_pi` (Segre), `New.LineBundle.IsProjEmbedding.pow` (Veronese): a
  proper scheme with finitely many jointly separating maps to embedded schemes embeds, and the
  `m`-th tensor power of a projective embedding is one for `m ≠ 0`.

Notions from other files:
* `New.PointFn`: a function on ring-valued points of X attaches an element of A to every point Spec
  A → X, for every ring A, with no compatibility required. It is regular on an open U if its value
  at Spec φ ≫ t is φ of its value at t, for every t landing in U and every ring map φ.
* `New.LineBundle.IsSection`: the family (s_i) is a global section of L: each s_i is regular on U_i,
  and s_i = g_ij s_j at points landing in U_i and U_j.
* `New.LandsIn`: the morphism t : Y → X lands in the open U, that is, t⁻¹U is all of Y.
* `New.PointFn.ofSection`: a section s over U as a function on ring-valued points: its value at t :
  Spec A → X is t*s in A if t lands in U, and 0 otherwise.
-/

noncomputable section

namespace New

/-! ## Projective space, homogeneous coordinates and linear systems -/

section ProjectiveSpace

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.GRHReadable.New.PointFn _root_.GRHReadable.Finset _root_.Finset _root_.AlgebraicGeometry.Proj _root_.Int _root_.Finset.Int _root_.Algebra _root_.CategoryTheory.Algebra _root_.CommRingCat _root_.IsLocalization _root_.MvPolynomial _root_.HomogeneousLocalization _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod _root_.Ring

variable {X Y S : Scheme} {ι κ : Type} {A : CommRingCat} {i j k l : ι} {L M : LineBundle X ι}
  {N : LineBundle X κ} {t : Spec A ⟶ X} {v : ι → A} {p : Y ⟶ X} {s : X ⟶ S}

attribute [local instance] gradedAlgebra

/-! ### Projective space and its charts -/

open _root_.GRHReadable.New.ProjSpace

/-- The line bundle O(1) on projective space, with the standard cover D₊(X_i) and transition
functions X_j/X_i. -/
def ProjSpace.hyperplaneBundle (ι : Type) : LineBundle (ProjSpace ι) ι where
  opens i := basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)
  transition := coordRatio
  cover := by
    -- The `X i` are homogeneous and generate the ring over its degree zero part, already over `ℤ`.
    refine iSup_basicOpen_eq_top' _ _ (⟨1, X_mem_homogeneousSubmodule ·⟩) ?_
    rw [← adjoin_adjoin_of_tower ℤ]
    simp
  regular := by simp [(isRegularOn_ofSection _).mono]
  transition_self i := by
    have h_one : coordFraction i i = 1 := by aesop
    simp +contextual [ofSection_eq, h_one]

/-- The standard chart D₊(X_i) of projective space is affine. -/
lemma ProjSpace.isAffineOpen_chart (i : ι) : IsAffineOpen ((hyperplaneBundle ι).opens i) :=
  isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule i) one_pos

/-- A point `t` of the chart D₊(X_i) lands in the chart D₊(X_j) exactly when the value of X_j/X_i at
`t` is a unit. -/
lemma ProjSpace.landsIn_chart_iff_isUnit {t : Spec A ⟶ ProjSpace ι}
    (ht : LandsIn t ((hyperplaneBundle ι).opens i)) :
    LandsIn t ((hyperplaneBundle ι).opens j) ↔
      IsUnit ((hyperplaneBundle ι).transition i j A t) := by
  refine ⟨(hyperplaneBundle ι).isUnit_transition ht, fun h_unit x hx ↦ ?_⟩
  let y : (hyperplaneBundle ι).opens i := ⟨t x, ht hx⟩
  -- The prime ideal of `y` in the ring of sections over the chart does not contain `X j / X i`.
  have h_prime : y ∈ Scheme.Opens.toSpecΓ _ ⁻¹ᵁ PrimeSpectrum.basicOpen (coordSection i j) :=
    (Scheme.Opens.toSpecΓ_preimage_basicOpen _ _).ge
      ((landsIn_basicOpen ht (coordSection i j)).2 h_unit hx)
  -- A fraction lies in that prime exactly when its numerator lies in the homogeneous prime `y`.
  change .X j ∉ (t x).asHomogeneousIdeal
  rw [← pow_one (MvPolynomial.X j)]
  exact fun h_num ↦ h_prime ((ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply _ y _).2 h_num)

namespace LineBundle

/-- A point lands in the chart (i, k) of the tensor product of L and N exactly when it lands in the
chart i of L and in the chart k of N. -/
lemma landsIn_mul_opens_iff {a : ι × κ} :
    LandsIn t ((L.mul N).opens a) ↔ LandsIn t (L.opens a.1) ∧ LandsIn t (N.opens a.2) := landsIn_inf

/-- The standard charts D₊(X_i) with the functions X_j/X_i form a linear system on projective
space. -/
lemma _root_.GRHReadable.New.ProjSpace.isLinearSystem_hyperplaneBundle :
    (hyperplaneBundle ι).IsLinearSystem where
  isRegularOn_transition i j := isRegularOn_ofSection (coordSection i j)
  transition_eq_zero j t ht := dif_neg ht
  isHomogeneousCoords_transition {A i t} ht := by
    refine .intro (fun j ↦ landsIn_chart_iff_isUnit ht) fun j k h_unit ↦ ?_
    -- On both charts, `transition j k = transition i k / transition i j` is the cocycle condition.
    rw [eq_mul_inverse_iff_mul_eq _ _ _ h_unit, mul_comm]
    exact coordRatio_mul i j k t (le_inf ht ((landsIn_chart_iff_isUnit ht).2 h_unit))

/-- Two linear systems L, M on X with one index set are equal if g^M_jk = g^M_ji · g^L_ik for all k
at every point landing in U_i of L and in U_j of M. -/
lemma IsLinearSystem.ext_of_transition_eq_mul (hL : L.IsLinearSystem) (hM : M.IsLinearSystem)
    (h_mul : ∀ (i j k : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      LandsIn t (M.opens j) → M.transition j k A t = M.transition j i A t * L.transition i k A t) :
    M = L := by
  -- At a point of the i-th chart of L and the j-th chart of M, h_mul with k = j exhibits both
  -- M.transition j i and L.transition i j as units, so the covers agree.
  have h_one (i j : ι) {A : CommRingCat} {t : Spec A ⟶ X} (hLt : LandsIn t (L.opens i))
      (hMt : LandsIn t (M.opens j)) : M.transition j i A t * L.transition i j A t = 1 := by
    rw [← h_mul i j j A t hLt hMt, M.transition_self j A t hMt]
  have hU : M.opens = L.opens := by
    refine le_antisymm (fun i ↦ le_of_cover L.isOpenCover fun j A t hLt hMt ↦ ?_)
      fun i ↦ le_of_cover M.isOpenCover fun j A t hMt hLt ↦ ?_
    · exact ((hL.isHomogeneousCoords_transition hLt).landsIn_iff_isUnit i).2
        (.of_mul_eq_one_right _ (h_one j i hLt hMt))
    · exact ((hM.isHomogeneousCoords_transition hMt).landsIn_iff_isUnit i).2
        (.of_mul_eq_one _ (h_one i j hLt hMt))
  refine LineBundle.ext hU ?_
  funext i k A t
  by_cases hMt : LandsIn t (M.opens i)
  · rw [h_mul i i k A t (by rwa [← hU]) hMt, M.transition_self i A t hMt, one_mul]
  · rw [hM.transition_eq_zero k hMt, hL.transition_eq_zero k (by rwa [← hU])]

/-- The products v_i w_k of homogeneous coordinates v and w of a point t for L and for N are
homogeneous coordinates of t for the tensor product of L and N. -/
lemma isHomogeneousCoords_mul_prod (hv : L.IsHomogeneousCoords t v) {w : κ → A}
    (hw : N.IsHomogeneousCoords t w) :
    (L.mul N).IsHomogeneousCoords t fun i : ι × κ ↦ v i.1 * w i.2 := by
  refine .intro (fun a ↦ ?_) fun a k h_unit ↦ ?_
  · rw [landsIn_mul_opens_iff, hv.landsIn_iff_isUnit, hw.landsIn_iff_isUnit, IsUnit.mul_iff]
  · obtain ⟨ha, hb⟩ : IsUnit (v a.1) ∧ IsUnit (w a.2) := IsUnit.mul_iff.1 h_unit
    simp [hv.transition_eq_mul_inverse ha, hw.transition_eq_mul_inverse hb, mul_inverse_rev,
      mul_mul_mul_comm, mul_comm]

/-- The tensor product of two linear systems is a linear system. -/
lemma IsLinearSystem.mul (hL : L.IsLinearSystem) (hN : N.IsLinearSystem) :
    (L.mul N).IsLinearSystem where
  isRegularOn_transition i j :=
    (hL.isRegularOn_transition i.1 j.1).mul (hN.isRegularOn_transition i.2 j.2)
  transition_eq_zero {A i} j t ht := by
    obtain hLt | hNt := not_and_or.1 (landsIn_mul_opens_iff.not.1 ht)
    · simp [hL.transition_eq_zero j.1 hLt]
    · simp [hN.transition_eq_zero j.2 hNt]
  isHomogeneousCoords_transition {A i t} ht := by
    obtain ⟨hLt, hNt⟩ := landsIn_mul_opens_iff.1 ht
    exact isHomogeneousCoords_mul_prod (hL.isHomogeneousCoords_transition hLt)
      (hN.isHomogeneousCoords_transition hNt)

namespace IsHomogeneousCoords

/-- A vector v gives homogeneous coordinates of t for the pull-back of L along p exactly when it
gives homogeneous coordinates of t ≫ p for L. -/
lemma pull_iff {t : Spec A ⟶ Y} :
    (L.pull p).IsHomogeneousCoords t v ↔ L.IsHomogeneousCoords (t ≫ p) v := .rfl

/-- Let v be homogeneous coordinates of the point t for a linear system L, with a unit entry v_i.
For a ring map φ from A to R, the vector φ(v) gives homogeneous coordinates of the induced
R-valued point. -/
lemma map (hv : L.IsHomogeneousCoords t v) {R : CommRingCat} (hL : L.IsLinearSystem)
    (hi : IsUnit (v i)) (φ : A ⟶ R) :
    L.IsHomogeneousCoords (Spec.map (R := A) (S := R) φ ≫ t) (φ ∘ v) := by
  -- In the chart i the vector v is v i times the coordinates g_ij, which are regular there.
  have h_chart : LandsIn t (L.opens i) := (hv.landsIn_iff_isUnit i).2 hi
  have h_scale (j : ι) : v j = v i * L.transition i j A t := by
    simp [hv.transition_eq_mul_inverse hi, mul_left_comm (v i), Ring.mul_inverse_cancel _ hi]
  have h_eq : φ ∘ v = φ (v i) • fun j : ι ↦ L.transition i j R (Spec.map φ ≫ t) :=
    funext fun j ↦ by simp [hL.isRegularOn_transition i j φ t h_chart, h_scale j]
  rw [h_eq]
  exact (hL.isHomogeneousCoords_transition (h_chart.comp _)).smul (hi.map φ.hom)

/-- The products of homogeneous coordinates of a point for L and for N are homogeneous coordinates
of it for the tensor product of L and N. -/
lemma mul (hv : L.IsHomogeneousCoords t v) {w : κ → A} (hw : N.IsHomogeneousCoords t w) :
    (L.mul N).IsHomogeneousCoords t fun i : ι × κ ↦ v i.1 * w i.2 :=
      isHomogeneousCoords_mul_prod hv hw

lemma ne_zero [IsLocalRing A] (hv : L.IsHomogeneousCoords t v) : v ≠ 0 :=
  Function.ne_iff.2 hv.exists_ne_zero

end IsHomogeneousCoords

/-- For a vector `v` in `A ^ ι` with a unit entry `v i` there is a ring map `φ` from the sections
over the chart D₊(X_i) to `A` that sends X_j/X_i to `v j / v i`. -/
lemma _root_.GRHReadable.New.ProjSpace.exists_hom_mul_coordSection_eq (hi : IsUnit (v i)) :
    ∃ φ : Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) ⟶ A,
      ∀ j : ι, v i * φ (coordSection i j) = v j := by
  -- Substituting `v` makes `X i` a unit, so it extends to the localization at `X i`; restrict it
  -- to the degree-zero part, which is the ring of sections of the chart.
  let ev : MvPolynomial ι ℤ →+* A := eval₂Hom (castRingHom A) v
  have h_inv : ev (X i) * (v i)⁻¹ʳ = 1 := by simp [ev, Ring.mul_inverse_cancel _ hi]
  let ψ : HomogeneousLocalization.Away (homogeneousSubmodule ι ℤ) (X i) →+* A :=
    (awayLift ev (X i) (.of_mul_eq_one _ h_inv)).comp (algebraMap _ (Localization.Away (X i)))
  let e := basicOpenIsoAway _ _ (X_mem_homogeneousSubmodule i) one_pos
  refine ⟨e.inv ≫ ofHom ψ, fun j ↦ ?_⟩
  have h_value : ψ (coordFraction i j) = ev (X j ^ 1) * (v i)⁻¹ʳ ^ 1 :=
    awayLift_mk ev (X i) (X j ^ 1) _ h_inv 1
  change v i * ψ (e.inv (e.hom (coordFraction i j))) = v j
  simp [h_value, ev, mul_left_comm (v i), Ring.mul_inverse_cancel _ hi]

/-- A vector `v` in `A ^ ι` with a unit entry `v i` is a vector of homogeneous coordinates of an
`A`-valued point of projective space over `S` lying over any given point `b` of `S`. -/
lemma _root_.GRHReadable.New.ProjSpace.exists_isHomogeneousCoords (b : Spec A ⟶ S) (hi : IsUnit (v i)) :
    ∃ s : Spec A ⟶ ProjSpace ι ⨯ S, s ≫ snd = b ∧
      ((hyperplaneBundle ι).pull fst).IsHomogeneousCoords s v := by
  obtain ⟨φ, hφ⟩ := exists_hom_mul_coordSection_eq hi
  let x : Spec A ⟶ ProjSpace ι := Spec.map φ ≫ (isAffineOpen_chart i).fromSpec
  have hx : LandsIn x ((hyperplaneBundle ι).opens i) := landsIn_fromSpec (isAffineOpen_chart i) _
  have h_coord (j : ι) : (hyperplaneBundle ι).transition i j A x = φ (coordSection i j) :=
    ofSection_map_fromSpec (isAffineOpen_chart i) (coordSection i j) φ
  -- The `transition i j` are coordinates of `x`; scale them by `v i`.
  have h_v : v = v i • fun j : ι ↦ (hyperplaneBundle ι).transition i j A x :=
    funext fun j ↦ by rw [Pi.smul_apply, smul_eq_mul, h_coord, hφ]
  refine ⟨lift x b, lift_snd x b, ?_⟩
  rw [IsHomogeneousCoords.pull_iff, lift_fst, h_v]
  exact (isLinearSystem_hyperplaneBundle.isHomogeneousCoords_transition hx).smul hi

/-- Under a projective embedding, two points a and t with the same homogeneous coordinates v and the
same image in the base are equal, provided a lands in some chart (as it does when A is a local
ring). -/
lemma IsProjEmbedding.eq_of_isHomogeneousCoords {a : Spec A ⟶ X} (hL : L.IsProjEmbedding s)
    (h_base : a ≫ s = t ≫ s) (ha : L.IsHomogeneousCoords a v) (ht : L.IsHomogeneousCoords t v)
    (h_chart : ∃ i : ι, LandsIn a (L.opens i)) : a = t := by
  obtain ⟨i, ha_chart⟩ := h_chart
  -- `v i` is a unit, so `t` lands in the same chart and both have affine coordinates `v j / v i`.
  have h_unit : IsUnit (v i) := (ha.landsIn_iff_isUnit i).1 ha_chart
  refine hL.eq_of_transition_eq ha_chart ((ht.landsIn_iff_isUnit i).2 h_unit) (fun j ↦ ?_) h_base
  rw [ha.transition_eq_mul_inverse h_unit, ht.transition_eq_mul_inverse h_unit]

/-- Base change: if L embeds X over S and Y is the fibre product of s : X ⟶ S and
b : T ⟶ S, with projections p : Y ⟶ X and t : Y ⟶ T, then the pull-back of L along p
embeds Y over T. -/
protected lemma IsProjEmbedding.of_isPullback {T : Scheme} {p : Y ⟶ X} {t : Y ⟶ T} {b : T ⟶ S}
    (hL : L.IsProjEmbedding s) (h_sq : IsPullback p t s b) : (L.pull p).IsProjEmbedding t where
  isLinearSystem := hL.isLinearSystem.pull p
  isProper := of_isPullback h_sq hL.isProper
  eq_of_transition_eq {i A x y} hx hy h_coord h_base := by
    -- Two points of the fibre product agree if they agree in X and in T.
    have h_over : (x ≫ p) ≫ s = (y ≫ p) ≫ s := by simp [h_sq.w, reassoc_of% h_base]
    exact h_sq.hom_ext (hL.eq_of_transition_eq hx hy h_coord h_over) h_base

/-- The degree-zero localization of `ℤ[X]` at `X i` is generated as a ring by the fractions
`X j / X i` (`coordFraction i j`). -/
lemma _root_.GRHReadable.New.ProjSpace.surjective_eval₂Hom_coordFraction (i : ι) :
    Function.Surjective (eval₂Hom
      (castRingHom (HomogeneousLocalization.Away (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)))
      fun j : ι ↦ coordFraction i j) := by
  -- An element is `a / X i ^ n` with `a` homogeneous of degree `n`; it is the image of `a`.
  intro x
  obtain ⟨n, a, ha, rfl⟩ := x.mk_surjective _ (X_mem_homogeneousSubmodule i)
  -- Compare in the full localization and clear the denominator: by homogeneity,
  -- `X i ^ n * a (X j / X i) = a (X j)`.
  let φ : MvPolynomial ι ℤ →+* Localization.Away (X i : MvPolynomial ι ℤ) := algebraMap _ _
  have h_frac (j : ι) : φ (X i) * (coordFraction i j).val = φ (X j) := by simp [φ, mk_eq_mk']
  have h_clear (f : ℤ →+* Localization.Away (X i : MvPolynomial ι ℤ)) :
      φ (X i) ^ n * eval₂ f (fun j : ι ↦ (coordFraction i j).val) a = φ a := by
    simp only [← eval₂_mul_of_isHomogeneous (a := a) (n := n) (by simpa using ha), h_frac]
    exact eval₂Hom_X f φ a
  refine ⟨a, val_injective _ ?_⟩
  rw [← HomogeneousLocalization.algebraMap_apply, map_eval₂Hom]
  simpa [φ, mk_eq_mk', eq_mk'_iff_mul_eq, mul_comm] using h_clear _

/-- Two ring maps from the sections over the chart D₊(X_i) that agree on all X_j/X_i are equal. -/
lemma _root_.GRHReadable.New.ProjSpace.hom_ext_of_coordSection_eq
    {f g : Γ(ProjSpace ι, basicOpen (homogeneousSubmodule ι ℤ) (MvPolynomial.X i)) ⟶ A}
    (h_coord : ∀ j : ι, f (coordSection i j) = g (coordSection i j)) : f = g := by
  -- The ring of sections is the degree-zero localization at `X i`, generated by the `X j / X i`.
  rw [← cancel_epi (basicOpenIsoAway _ _ (X_mem_homogeneousSubmodule i) one_pos).hom,
    CommRingCat.hom_ext_iff, ← RingHom.cancel_right (surjective_eval₂Hom_coordFraction i)]
  ext j
  · simp
  · simpa [basicOpenIsoAway_hom] using h_coord j

/-- Projective space with a finite index set is proper over `Spec ℤ`. -/
lemma _root_.GRHReadable.New.ProjSpace.isProper_specZIsTerminal_from [Finite κ] :
    IsProper (specZIsTerminal.from (ProjSpace κ)) := by
  -- `Proj` is proper over the spectrum of the degree zero part, which is finite over `ℤ`.
  let c : of ℤ ⟶ of (homogeneousSubmodule κ ℤ 0) := ofHom (algebraMap ℤ _)
  have h_finite : IsFinite (Spec.map c) := (IsFinite.SpecMap_iff c).2
    (RingHom.finite_algebraMap.2 (.of_fg (homogeneousSubmodule_fg κ ℤ 0)))
  have : FiniteType (homogeneousSubmodule κ ℤ 0) (MvPolynomial κ ℤ) :=
    .of_restrictScalars_finiteType ℤ _ _
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (toSpecZero _ ≫ Spec.map c)]
  infer_instance

/-- For a finite index set κ and a scheme S, the pull-back of O(1) to ℙ^κ × S is a projective
embedding over S for the second projection. -/
lemma _root_.GRHReadable.New.isProjEmbedding_projSpace {κ : Type} [Finite κ] {S : Scheme} :
    IsProjEmbedding (S := S) ((hyperplaneBundle κ).pull fst) snd := by
  -- It is the base change of projective space over `Spec ℤ`, the terminal scheme.
  suffices h : (hyperplaneBundle κ).IsProjEmbedding (specZIsTerminal.from (ProjSpace κ)) from
    h.of_isPullback (.of_is_product' (prodIsProd (ProjSpace κ) S) specZIsTerminal)
  refine ⟨isLinearSystem_hyperplaneBundle, isProper_specZIsTerminal_from, ?_⟩
  rintro i A a b ha hb h_coord -
  -- The chart is affine, so `a` and `b` are determined by their evaluation maps on its sections,
  -- and the values of these maps at the `X j / X i` are the affine coordinates.
  have h_eval : evalSection a ha = evalSection b hb :=
    hom_ext_of_coordSection_eq fun j ↦
      calc _ = (hyperplaneBundle κ).transition i j A a := (ofSection_eq ha _).symm
        _ = (hyperplaneBundle κ).transition i j A b := h_coord j
        _ = evalSection b hb (coordSection i j) := ofSection_eq hb _
  rw [← map_evalSection_fromSpec (isAffineOpen_chart i) ha, h_eval, map_evalSection_fromSpec]

/-! ### Maps to projective space -/

/-- Gluing of points with given coordinates. Let `s j` (`j : κ`, with `κ` finite) be sections of
the line bundle `L`, where `s j i` is the function of `s j` on `L.opens i`. Let `C` be a line bundle
indexed by pairs, used only for its cover, such that `C.opens (i, j)` lies in `L.opens i` and
`s j i` is a unit on it. Then there is a map `f` from `X` to projective space such that, at each
point `t` of `C.opens (i, j)`, the values `s k i (t)` are homogeneous coordinates of `t ≫ f`. -/
lemma exists_hom_isHomogeneousCoords_of_cover [Finite κ] {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j)) (C : LineBundle X (ι × κ))
    (hC_le : ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) → LandsIn t (L.opens a.1))
    (hC_unit : ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) → IsUnit (s a.2 a.1 A t)) :
    ∃ f : X ⟶ ProjSpace κ, ∀ (a : ι × κ) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (C.opens a) →
      (hyperplaneBundle κ).IsHomogeneousCoords (t ≫ f) fun k : κ ↦ s k a.1 A t := by
  obtain ⟨h_reg, h_trans⟩ := forall_and.1 hs
  let H : LineBundle (ProjSpace κ ⨯ X) κ := (hyperplaneBundle κ).pull fst
  have hH : H.IsProjEmbedding snd := isProjEmbedding_projSpace
  have h_local (a : ι × κ) (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t (C.opens a)) :
      ∃ x : Spec A ⟶ ProjSpace κ ⨯ X, x ≫ snd = t ∧ H.IsHomogeneousCoords x fun k ↦ s k a.1 A t :=
    exists_isHomogeneousCoords (i := a.2) t (hC_unit ht)
  choose F hF_snd hF using h_local
  -- On overlaps the coordinate vectors differ by the unit `L.transition`, so the points agree.
  have h_compat (a b : ι × κ) (A B : CommRingCat) (φ : A ⟶ B) (t : Spec A ⟶ X)
      (ha : LandsIn t (C.opens a)) (hb : LandsIn (Spec.map φ ≫ t) (C.opens b)) :
      F b B (Spec.map φ ≫ t) hb = Spec.map φ ≫ F a A t ha := by
    have haL : LandsIn (Spec.map φ ≫ t) (L.opens a.1) := (hC_le ha).comp _
    have h_scale : (fun k ↦ s k b.1 B (Spec.map φ ≫ t)) =
        L.transition b.1 a.1 B (Spec.map φ ≫ t) • (φ ∘ fun k ↦ s k a.1 A t) :=
      funext fun k ↦ by simp [h_trans k b.1 a.1 B _ (hC_le hb) haL, h_reg k a.1 φ t (hC_le ha)]
    refine hH.eq_of_isHomogeneousCoords (by simp [hF_snd]) (hF b B _ hb) ?_
      ⟨b.2, ((hF b B _ hb).landsIn_iff_isUnit b.2).2 (hC_unit hb)⟩
    simpa only [h_scale] using ((hF a A t ha).map hH.isLinearSystem (hC_unit ha) φ).smul
      (L.isUnit_transition (hC_le hb) haL)
  obtain ⟨f, hf⟩ := exists_hom_of_cover C.isOpenCover F h_compat
  refine ⟨f ≫ fst, fun a A t ht ↦ ?_⟩
  simpa only [← Category.assoc, hf a A t ht] using IsHomogeneousCoords.pull_iff.1 (hF a A t ht)

/-- Let `s j` (`j : κ`) be sections of the line bundle `L` on `X`, where `s j i` is the function of
`s j` on the chart `L.opens i`. Suppose that they have no common zero at the field-valued points
that factor through a surjective `p : Y ⟶ X`. Then the opens of the `L.opens i` where `s j i` is a
unit cover `X`; the cover is given as that of a line bundle `C` indexed by the pairs `(i, j)`. -/
lemma exists_landsIn_opens_iff_isUnit (p : Y ⟶ X) [hp : Surjective p] {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j))
    (h_nz : ∀ (i : ι) (K : Type) [Field K] (t : Spec (of K) ⟶ Y),
      LandsIn (t ≫ p) (L.opens i) → ∃ j : κ, s j i (of K) (t ≫ p) ≠ 0) :
    ∃ C : LineBundle X (ι × κ), ∀ {a : ι × κ} {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t (C.opens a) ↔ LandsIn t (L.opens a.1) ∧ IsUnit (s a.2 a.1 A t) := by
  have h_open (i : ι) (j : κ) : ∃ W : X.Opens, ∀ {A : CommRingCat} {t : Spec A ⟶ X},
      LandsIn t W ↔ LandsIn t (L.opens i) ∧ IsUnit (s j i A t) := by
    obtain ⟨σ, hσ⟩ := ((hs j).1 i).exists_ofSection
    -- On `L.opens i` the function `s j i` is that of the section `σ`; take its basic open.
    refine ⟨X.basicOpen σ, fun {A t} ↦ ?_⟩
    rw [← and_iff_right_of_imp fun ht : LandsIn t _ ↦ ht.mono (X.basicOpen_le σ)]
    exact and_congr_right fun ht ↦ by rw [landsIn_basicOpen ht, hσ A t ht]
  choose W hW using h_open
  -- At the residue field of a point `y` of `Y` some `s j i` is nonzero, so a unit.
  have h_mem (y : Y) : ∃ (i : ι) (j : κ), p y ∈ W i j := by
    obtain ⟨i, hi⟩ := L.exists_landsIn (Y.fromSpecResidueField y ≫ p)
    obtain ⟨j, hj⟩ := h_nz i _ _ hi
    have h_in : ⊤ ≤ (Y.fromSpecResidueField y ≫ p) ⁻¹ᵁ W i j := (hW i j).2 ⟨hi, hj.isUnit⟩
    exact ⟨i, j, by simpa using h_in (x := default) trivial⟩
  have h_top : ⨆ a : ι × κ, W a.1 a.2 = ⊤ := by simpa [SetLike.ext_iff, hp.surj.forall] using h_mem
  -- The trivial line bundle carries this cover.
  exact ⟨{ opens := fun a ↦ W a.1 a.2, transition := 1, cover := h_top }, hW _ _⟩

/-- Let `s j` (`j : κ`) be sections of the line bundle `L` on `X` such that, at each point `t` of
`L.opens i`, the values `s j i (t)` are homogeneous coordinates of `t` for the line bundle `N`. Then
`L` and `N` have the same class in the Picard group. -/
lemma picClass_eq_of_isHomogeneousCoords {N : LineBundle X κ} {s : κ → ι → PointFn X}
    (hs : ∀ j : κ, L.IsSection (s j))
    (h_coords : ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
      N.IsHomogeneousCoords t fun j : κ ↦ s j i A t) :
    L.picClass = N.picClass := by
  obtain ⟨h_reg, h_trans⟩ := forall_and.1 hs
  -- The `s j i` form a nowhere vanishing section of `L ⊗ N⁻¹`, which is thus trivial.
  have h_unit (a : ι × κ) (A : CommRingCat) (t : Spec A ⟶ X)
      (ht : LandsIn t (L.opens a.1 ⊓ N.opens a.2)) : IsUnit (s a.2 a.1 A t) :=
    ((h_coords a.1 A t (ht.mono inf_le_left)).landsIn_iff_isUnit a.2).1 (ht.mono inf_le_right)
  refine picClass_eq_iff.2 ⟨fun a ↦ s a.2 a.1,
    ⟨fun a ↦ (h_reg a.2 a.1).mono inf_le_left, fun a b A t ha hb ↦ ?_⟩, h_unit⟩
  -- `s a.2 a.1 = L.transition a.1 b.1 * s a.2 b.1`, and `s a.2 b.1 / s b.2 b.1` is
  -- `N.transition b.2 a.2`.
  change s a.2 a.1 A t = L.transition a.1 b.1 A t * N.transition b.2 a.2 A t * s b.2 b.1 A t
  have hbL : LandsIn t (L.opens b.1) := hb.mono inf_le_left
  rw [(h_coords b.1 A t hbL).transition_eq_mul_inverse (h_unit b A t hb), mul_assoc,
    inverse_mul_cancel_right _ _ (h_unit b A t hb), h_trans a.2 _ _ A t (ha.mono inf_le_left) hbL]

/-- Let `s j` (`j : κ`, with `κ` finite) be sections of the line bundle `L` on `X`, where `s j i` is
the function of `s j` on the chart `L.opens i`. Suppose that they have no common zero at the
field-valued points that factor through a surjective `p : Y ⟶ X`. Then there is a map `f` from `X`
to projective space such that (a) `L` has the same class in the Picard group as the pull-back of
O(1) = `New.ProjSpace.hyperplaneBundle κ` along `f` and (b) at each point `t` of `L.opens i` the
values `s j i (t)` are homogeneous coordinates of `t` for that pull-back. -/
lemma exists_picClass_eq_pull_hyperplane (p : Y ⟶ X) [Finite κ] [hp : Surjective p]
    {s : κ → ι → PointFn X} (hs : ∀ j : κ, L.IsSection (s j))
    (h_nz : ∀ (i : ι) (K : Type) [Field K] (t : Spec (of K) ⟶ Y),
      LandsIn (t ≫ p) (L.opens i) → ∃ j : κ, s j i (of K) (t ≫ p) ≠ 0) :
    ∃ f : X ⟶ ProjSpace κ,
      L.picClass = ((hyperplaneBundle κ).pull f).picClass ∧
      ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t (L.opens i) →
        ((hyperplaneBundle κ).pull f).IsHomogeneousCoords t fun j : κ ↦ s j i A t := by
  -- The opens `C.opens (i, j)` of `L.opens i` where `s j i` is a unit cover `X`. On them the
  -- vectors `(s · i)` give points of projective space, which glue to a map `f`.
  obtain ⟨C, hC⟩ := exists_landsIn_opens_iff_isUnit p hs h_nz
  obtain ⟨f, hf⟩ :=
    exists_hom_isHomogeneousCoords_of_cover hs C (fun ht ↦ (hC.1 ht).1) fun ht ↦ (hC.1 ht).2
  let H : LineBundle X κ := (hyperplaneBundle κ).pull f
  -- The points of `L.opens i` that `f` sends to the `j`-th chart lie in `C.opens (i, j)`, as one
  -- checks on the cover.
  have h_le (i : ι) (j : κ) : L.opens i ⊓ H.opens j ≤ C.opens (i, j) := by
    refine le_of_cover C.isOpenCover fun b A t hb ht ↦ ?_
    obtain ⟨hi, hj⟩ := landsIn_inf.1 ht
    -- `s j i = L.transition i b.1 * s j b.1` is a product of two units.
    have h_unit : IsUnit (s j b.1 A t) := ((hf b A t hb).landsIn_iff_isUnit j).1 hj
    grind [IsSection, isUnit_transition, IsUnit.mul]
  have h_coords (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t (L.opens i)) :
      H.IsHomogeneousCoords t fun j : κ ↦ s j i A t := by
    -- Where `s j i` is a unit the point lies in `C.opens (i, j)`, so `hf` applies.
    have h_of_unit {j : κ} (h : IsUnit (s j i A t)) :
        H.IsHomogeneousCoords t fun k : κ ↦ s k i A t := hf (i, j) A t (hC.2 ⟨ht, h⟩)
    refine .intro (fun j ↦ ⟨fun hj ↦ ?_, fun h ↦ ((h_of_unit h).landsIn_iff_isUnit j).2 h⟩)
      fun j k h ↦ (h_of_unit h).transition_eq_mul_inverse h k
    exact (hC.1 ((landsIn_inf.2 ⟨ht, hj⟩).mono (h_le i j))).2
  exact ⟨f, picClass_eq_of_isHomogeneousCoords hs h_coords, h_coords⟩

/-- Let `N` be a linear system on `X` indexed by a finite set `κ`, and let `s : X ⟶ S` be any
morphism. Then `N` is the pull-back of O(1), cover and transition functions included, along some
morphism `j` from `X` to `ProjSpace κ ⨯ S` over `S`. -/
lemma IsLinearSystem.exists_hom_projSpace [Finite κ] (hN : N.IsLinearSystem) (s : X ⟶ S) :
    ∃ j : X ⟶ ProjSpace κ ⨯ S, j ≫ snd = s ∧ ((hyperplaneBundle κ).pull fst).pull j = N := by
  -- The sections `N.transition · j` have no common zero, since `N.transition i i = 1` on the
  -- `i`-th chart; the map they define pulls `hyperplaneBundle κ` back to `N`.
  obtain ⟨f, -, hf⟩ := exists_picClass_eq_pull_hyperplane (𝟙 X) hN.isSection
    fun i K _ t ht ↦ ⟨i, (N.transition_self i _ _ ht).trans_ne one_ne_zero⟩
  have h_pull : (hyperplaneBundle κ).pull f = N := by
    refine hN.ext_of_transition_eq_mul (isLinearSystem_hyperplaneBundle.pull f)
      fun i j k A t hi hj ↦ ?_
    -- Both transition functions of the pull-back are ratios of the coordinates given by `hf`.
    have h_unit : IsUnit (N.transition i j A t) := ((hf i A t hi).landsIn_iff_isUnit j).1 hj
    grind [(hf i A t hi).transition_eq_mul_inverse h_unit, N.transition_self i A t hi]
  exact ⟨lift f s, lift_snd f s, by rw [← pull_comp, lift_fst, h_pull]⟩

end LineBundle

end ProjectiveSpace

/-!
## Properties of projective embeddings

`New.LineBundle.IsProjEmbedding L s` says three things. The line bundle `L` on `X` is a linear
system, so that `L.transition i j` is the affine coordinate `x_j / x_i` on the chart `L.opens i`.
The morphism `s : X ⟶ S` is proper. Two ring-valued points of one chart with the same coordinates
and the same image in `S` are equal.

* `New.LineBundle.IsProjEmbedding.exists_affine_chart`: over an affine base the charts are affine,
  with coordinate rings generated by the coordinates.
-/

section Embeddings

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.CommRingCat _root_.CategoryTheory.Limits _root_.CommRingCat.Limits _root_.CategoryTheory.prod _root_.CategoryTheory.Limits.prod _root_.GRHReadable.New.PointFn _root_.MvPolynomial _root_.GRHReadable.New.ProjSpace _root_.Function _root_.CategoryTheory.MorphismProperty

variable {X Y S : Scheme} {ι κ : Type} {L : LineBundle X ι} {s : X ⟶ S}

namespace LineBundle.IsProjEmbedding

/-- If `L` embeds `X` over `S`, two morphisms `a b : Y ⟶ X` that agree over `S` and pull `L` back
to the same cover and transition functions are equal. -/
lemma ext (h : L.IsProjEmbedding s) {a b : Y ⟶ X} (h_pull : L.pull a = L.pull b)
    (h_base : a ≫ s = b ≫ s) : a = b := by
  -- Test on ring-valued points `t` of a chart: `t ≫ a` and `t ≫ b` have the same coordinates.
  refine hom_ext_of_isOpenCover (L.pull a).isOpenCover fun i A t ha ↦ ?_
  refine h.eq_of_transition_eq ha (by rwa [h_pull] at ha) (fun j ↦ ?_) (by simp [h_base])
  exact congrArg (fun M : LineBundle Y ι ↦ M.transition i j A t) h_pull

/-- If `L` embeds `X` projectively over `S` along `s` and `p : Y ⟶ X` is a closed immersion, then
the pull-back of `L` along `p` embeds `Y` projectively over `S` along `p ≫ s`. -/
lemma comp (h : L.IsProjEmbedding s) (p : Y ⟶ X) [IsClosedImmersion p] :
    (L.pull p).IsProjEmbedding (p ≫ s) :=
  ⟨h.isLinearSystem.pull p, comp_mem _ p s inferInstance h.isProper, fun ha hb h_coord h_base ↦
    (cancel_mono p).1 (h.eq_of_transition_eq ha hb h_coord (by simpa using h_base))⟩

/-- Segre embedding of a tower: if `L` embeds `X` over `S` along `s`, and `N` embeds `S` over `Y`
along `b`, then the tensor product of `L` with the pull-back of `N` along `s` embeds `X` over `Y`
along `s ≫ b`. -/
lemma mul {N : LineBundle S κ} {b : S ⟶ Y} (hL : L.IsProjEmbedding s) (hN : N.IsProjEmbedding b) :
    (L.mul (N.pull s)).IsProjEmbedding (s ≫ b) := by
  refine ⟨hL.isLinearSystem.mul (hN.isLinearSystem.pull s),
    comp_mem _ s b hL.isProper hN.isProper, ?_⟩
  rintro ⟨i, k⟩ A x y hx hy h_coord h_over
  obtain ⟨hxL, hxN⟩ : LandsIn x (L.opens i) ∧ LandsIn (x ≫ s) (N.opens k) := by simpa using hx
  obtain ⟨hyL, hyN⟩ : LandsIn y (L.opens i) ∧ LandsIn (y ≫ s) (N.opens k) := by simpa using hy
  -- A Segre coordinate with one index on the diagonal is a coordinate of the other factor.
  have hN_coord (j : κ) : N.transition k j A (x ≫ s) = N.transition k j A (y ≫ s) := by
    simpa [transition_self, hxL, hyL] using h_coord (i, j)
  have hL_coord (j : ι) : L.transition i j A x = L.transition i j A y := by
    simpa [transition_self, hxN, hyN] using h_coord (j, k)
  exact hL.eq_of_transition_eq hxL hyL hL_coord (hN.eq_of_transition_eq hxN hyN hN_coord (by simpa))

variable [Finite ι]

/-- If `L`, with a finite set `ι` of coordinates, is a projective embedding for `s : X ⟶ S`, then
`L` is the pull-back of O(1), cover and transition functions included, along a closed immersion `j`
of `X` into `ProjSpace ι ⨯ S` over `S`. -/
lemma exists_isClosedImmersion (h : L.IsProjEmbedding s) :
    ∃ j : X ⟶ ProjSpace ι ⨯ S,
      IsClosedImmersion j ∧ j ≫ snd = s ∧ ((hyperplaneBundle ι).pull fst).pull j = L := by
  obtain ⟨j, hj_snd, hj_pull⟩ := h.isLinearSystem.exists_hom_projSpace s
  -- `j ≫ snd = s` is proper and `snd` is proper, so separated.
  have h_comp : IsProper (j ≫ snd) := by simpa only [hj_snd] using h.isProper
  have h_snd : IsProper (snd : ProjSpace ι ⨯ S ⟶ S) := isProjEmbedding_projSpace.isProper
  -- If `a ≫ j = b ≫ j`, then `a` and `b` pull `L` back alike and agree over `S`.
  have h_mono : Mono j := ⟨fun a b hab ↦
    h.ext (by simp only [← hj_pull, ← pull_comp _ j, hab]) (by rw [← hj_snd, reassoc_of% hab])⟩
  exact ⟨j, (IsClosedImmersion.iff_isProper_and_mono j).2 ⟨.of_comp j snd, h_mono⟩, hj_snd, hj_pull⟩

/-- Let `L`, with finitely many coordinates, embed `X` projectively over `Spec R`. Then each chart
`L.opens i` is affine and there is a ring map `φ` from `R[X_j]` to the sections over it that (a)
is surjective, (b) induces the structure map of the chart on constants (`specMap` is `Spec` of a
ring map), and (c) sends `P` to a section whose value at each ring-valued point `t` of the chart is
`P` evaluated at the coordinates `X_j = L.transition i j (t)`, the coefficients of `P` being mapped
by the ring map `preimage (t ≫ s)` that induces `t ≫ s`. -/
lemma exists_affine_chart {R : CommRingCat} {s : X ⟶ Spec R} (h : L.IsProjEmbedding s) (i : ι) :
    ∃ (hU : IsAffineOpen (L.opens i)) (φ : MvPolynomial ι R →+* Γ(X, L.opens i)),
      Function.Surjective φ ∧
      specMap (φ.comp C) = hU.fromSpec ≫ s ∧
      ∀ {A : CommRingCat} {t : Spec A ⟶ X}, LandsIn t (L.opens i) → ∀ P : MvPolynomial ι R,
        ofSection (φ P) A t =
          eval₂Hom (preimage (t ≫ s)).hom (fun j : ι ↦ L.transition i j A t) P := by
  classical
  -- By `exists_isClosedImmersion`, `X` is closed in `ℙ × Spec R` and `L.opens i` is the preimage of
  -- the standard chart `N.opens i`, which is affine.
  let N : LineBundle (ProjSpace ι ⨯ Spec R) ι := (hyperplaneBundle ι).pull fst
  have hN : N.IsProjEmbedding snd := isProjEmbedding_projSpace
  have h_fst : IsAffineHom (fst : ProjSpace ι ⨯ Spec R ⟶ ProjSpace ι) :=
    of_isPullback (.flip (.of_hasBinaryProduct' (ProjSpace ι) (Spec R))) inferInstance
  have hW : IsAffineOpen (N.opens i) := (isAffineOpen_chart i).preimage fst
  obtain ⟨f, hf_closed, hf_snd, rfl⟩ := h.exists_isClosedImmersion
  set L : LineBundle X ι := N.pull f
  have hU : IsAffineOpen (L.opens i) := hW.preimage f
  have hU_in : LandsIn hU.fromSpec (L.opens i) := by simpa using landsIn_fromSpec hU (𝟙 _)
  -- `φ` sends `X j` to the coordinate `L.transition i j` of the tautological point `hU.fromSpec`.
  let φ : of (MvPolynomial ι R) ⟶ Γ(X, L.opens i) :=
    ofHom (eval₂Hom (preimage (hU.fromSpec ≫ s)).hom fun j ↦ L.transition i j _ hU.fromSpec)
  refine ⟨hU, φ.hom, ?_, by simp [φ, specMap], fun {A t} ht P ↦ ?_⟩
  · -- Let `t` be the point of `N.opens i` over `R[X]` with coordinates `X j` (and `1` at `i`).
    obtain ⟨t, ht_snd, ht⟩ : ∃ t : Spec (of (MvPolynomial ι R)) ⟶ ProjSpace ι ⨯ Spec R,
        t ≫ snd = specMap C ∧ N.IsHomogeneousCoords t (update .X i 1) :=
      exists_isHomogeneousCoords (i := i) _ (by simp)
    have ht_in : LandsIn t (N.opens i) := (ht.landsIn_iff_isUnit i).2 (by simp)
    -- Its image under `φ` is the tautological point of `L.opens i`, followed by `f`: both points
    -- have the affine coordinates `φ (update X i 1 k)` in the chart `N.opens i`.
    have h_eq (k : ι) : N.transition i k _ (Spec.map φ ≫ t) = L.transition i k _ hU.fromSpec := by
      rw [hN.isLinearSystem.isRegularOn_transition i k φ t ht_in,
        ht.transition_eq_mul_inverse (by simp) k]
      obtain rfl | hk := eq_or_ne k i
      · simp [L.transition_self k _ _ hU_in]
      · simp [φ, hk]
    have h_image : Spec.map φ ≫ t = hU.fromSpec ≫ f := hN.eq_of_transition_eq (ht_in.comp _) hU_in
      h_eq (by simp [φ, ht_snd, hf_snd, ← map_comp, ← ofHom_comp])
    -- Sections over `L.opens i` lift to sections `r` over `N.opens i`, and `φ (r t)` is the
    -- pull-back of `r`.
    refine (f.app_surjective _ hW).forall.2 fun r ↦ ⟨ofSection r _ t, ?_⟩
    change φ (ofSection r _ t) = f.app (N.opens i) r
    rw [← isRegularOn_ofSection r φ t ht_in, h_image, ← Category.id_comp hU.fromSpec, ← Spec.map_id]
    exact ofSection_map_fromSpec hU (f.app (N.opens i) r) (𝟙 _)
  · -- A point of `L.opens i` factors through `hU.fromSpec`, and the coordinates are regular.
    rw [← map_evalSection_fromSpec hU ht]
    simp [φ, hom_eval₂,
      fun j ↦ h.isLinearSystem.isRegularOn_transition i j (evalSection t ht) _ hU_in]

end LineBundle.IsProjEmbedding

end Embeddings

end New

/-!
## Tensor products and powers of line bundles

`New.LineBundle` is a line bundle given by a cover with a cocycle. `New.LineBundle.picClass` is its
class in the Picard group, written additively.

* `New.LineBundle.pi`, `New.LineBundle.pow`: the product of a family, and the `m`-th power, indexed
  by tuples.
-/

namespace New.LineBundle

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.PointFn _root_.GRHReadable.Finset _root_.Finset _root_.CategoryTheory.Over _root_.Function _root_.TopologicalSpace

variable {X Y S : Scheme} {ι Λ : Type} [Fintype Λ] {ν : Λ → Type}
  (N : ∀ l : Λ, LineBundle X (ν l)) (L : LineBundle X ι) (m : ℕ) (p : Y ⟶ X)

variable {N L}

/-- Segre embedding: let `W` be proper over `S`, with finitely many `S`-maps `π l : W ⟶ Z l` that
jointly separate morphisms into `W` over `S`. If each `N l` is a projective embedding of `Z l` over
`S`, then the product of the pull-backs of the `N l` along the `π l` is a projective embedding of
`W` over `S`. -/
lemma isProjEmbedding_pi {W : Over S} [IsProper W.hom] {Z : Λ → Over S} (π : ∀ l : Λ, W ⟶ Z l)
    {N : (l : Λ) → LineBundle (Z l).left (ν l)} (hN : ∀ l : Λ, (N l).IsProjEmbedding (Z l).hom)
    (h_sep : ∀ {T : Over S} {x y : T ⟶ W}, (∀ l : Λ, x ≫ π l = y ≫ π l) → x = y) :
    (pi fun l : Λ ↦ (N l).pull (π l).left).IsProjEmbedding W.hom := by
  classical
  refine ⟨.pi fun l ↦ (hN l).isLinearSystem.pull (π l).left, inferInstance, ?_⟩
  intro c A a b ha hb h_coord h_base
  have ha_in (l : Λ) : LandsIn (a ≫ (π l).left) ((N l).opens (c l)) := (landsIn_iInf a).1 ha l
  have hb_in (l : Λ) : LandsIn (b ≫ (π l).left) ((N l).opens (c l)) := (landsIn_iInf b).1 hb l
  -- The coordinate `j` of the factor `l` is the Segre coordinate `update c l j`, as the other
  -- factors of the product are `1`.
  have h_factor (l : Λ) (j : ν l) : (N l).transition (c l) j A (a ≫ (π l).left) =
      (N l).transition (c l) j A (b ≫ (π l).left) := by
    simpa +contextual [prod_eq_single l, transition_self, ha_in, hb_in] using h_coord (update c l j)
  -- So `a` and `b` have the same image in each `Z l`. View them over `S` and apply `h_sep`.
  have h_over : homMk (U := .mk (b ≫ W.hom)) a h_base = homMk b :=
    h_sep fun l ↦ OverMorphism.ext <|
      (hN l).eq_of_transition_eq (ha_in l) (hb_in l) (h_factor l) (by simpa using h_base)
  exact congrArg CommaMorphism.left h_over

/-- Veronese embedding: if `L` is a projective embedding of `X` over `S`, so is its `m`-th tensor
power for `m ≠ 0`. -/
lemma IsProjEmbedding.pow {s : X ⟶ S} (h : L.IsProjEmbedding s) {m : ℕ} (hm : m ≠ 0) :
    (L.pow m).IsProjEmbedding s := by
  -- The case of `isProjEmbedding_pi` where all the maps are the identity of `X`.
  have h_proper : IsProper (Over.mk s).hom := h.isProper
  exact isProjEmbedding_pi (W := .mk s) (fun _ : Fin m ↦ 𝟙 _) (fun _ ↦ h)
    fun hxy ↦ by simpa using hxy ⟨0, hm.pos⟩

end New.LineBundle

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.DenseComplexPoints
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Dense families of complex points: reduced closures, separation of maps, and arcs

Identities between functions or morphisms on a reduced scheme can be checked on a dense family of
complex points. `New.IsDenseFamily ξ` says that the points `ξ z : Spec ℂ ⟶ X` have dense image, and
`New.IsSeparatingFamily ξ` says that moreover `X` is reduced. Every family of complex points factors
through its reduced closure, on which it is separating.

## Main definitions and results

* `New.exists_reduced_closure`: any family of complex points of `X` factors through a closed
  subscheme in which it is `New.IsSeparatingFamily`, namely the reduced closure.
* `New.IsSeparatingFamily.pointFn_ext`, `New.IsSeparatingFamily.hom_ext`: regular functions, and
  morphisms over `S` to a scheme separated over `S`, that agree at the points are equal.
* `New.IsSeparatingFamily.exists_map_of_coords`: if a linear system on `X` gives the points `e z`
  the same coordinates as a projective embedding of `G` gives points `p z`, then it comes from a
  morphism `X ⟶ G` that sends `e z` to `p z`.
* `New.exists_valuative_arc_of_isDenseFamily` joins any point of a locally noetherian scheme with
  finitely many dense complex points to one of them by an arc `Spec V → S`, with `V` the ring of a
  valuation of `ℂ` in `ℝ≥0`.

Notions from other files:
* `New.PointFn X`: rules that attach an element of `A` to every ring-valued point `Spec A ⟶ X`.
  It is regular on `U` (`IsRegularOn`) if, at points landing in `U`, it commutes with ring maps.
* `New.LineBundle X ι`: an open cover `U_i` of `X` with transition functions `g_ij`.
* `New.LineBundle.IsHomogeneousCoords`: `v` is a vector of homogeneous coordinates of the point `t`,
  that is, `t` lands in `U_j` exactly when `v_j` is a unit, and then `g_jk(t) = v_k / v_j`.
* `New.LineBundle.IsLinearSystem`: the data of a map to projective space, the model being
  `g_ij = s_j / s_i` on `U_i = {s_i ≠ 0}` for sections `s_i` without common zero.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper `X ⟶ S` for which points in one
  chart with the same affine coordinates and the same image in `S` are equal.
-/

/-! ## Reduced closures of families of complex points -/

section ReducedClosure

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData _root_.IsLocalRing

/-- Reduced closure: complex points `ξ z : Spec ℂ ⟶ X` factor as `ξ z = i ∘ e z` through a closed
immersion `i : Y ⟶ X`, with `Y` reduced and the points `e z` dense in `Y`
(`IsSeparatingFamily e`). -/
lemma New.exists_reduced_closure {Z : Type} {X : Scheme}
    (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)) :
    ∃ (Y : Scheme) (i : Y ⟶ X) (e : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)),
      IsClosedImmersion i ∧ (∀ z : Z, e z ≫ i = ξ z) ∧ IsSeparatingFamily e := by
  -- Take the reduced closed subscheme on the closure of the points.
  let I : IdealSheafData X := vanishingIdeal (.closure (.range fun z ↦ ξ z (closedPoint ℂ)))
  -- Each point `ξ z` lands in the support, so it factors through the subscheme.
  have h_lift (z : Z) : ∃ g : Spec (CommRingCat.of ℂ) ⟶ I.subscheme, g ≫ I.subschemeι = ξ z :=
    exists_lift_of_dense_preimage I.subschemeι (ξ z)
      (dense_indiscrete ⟨_, ⟨ξ z (closedPoint ℂ), subset_closure ⟨z, rfl⟩⟩, rfl⟩)
  choose e he using h_lift
  -- On each affine chart the ideal is a vanishing ideal, hence radical.
  have (U : I.subschemeCover.cover.I₀) : IsReduced (I.subschemeCover.cover.X U) :=
    (affine_isReduced_iff _).2
      ((Ideal.isRadical_iff_quotient_reduced _).1 (PrimeSpectrum.isRadical_vanishingIdeal _))
  have h_red : IsReduced I.subscheme := IsReduced.of_openCover _ I.subschemeCover.cover
  -- The image of a point of the subscheme lies in the closure of the images of the `e z`.
  have h_dense : IsDenseFamily e := by
    have h_pt (z : Z) (x : Spec (CommRingCat.of ℂ)) : I.subschemeι (e z x) = ξ z x := by
      rw [← he z, Scheme.Hom.comp_apply]
    refine I.subschemeι.isEmbedding.dense_iff.2 fun y ↦ closure_mono ?_ y.property
    exact Set.range_subset_iff.2 fun z ↦ ⟨e z (closedPoint ℂ), ⟨z, rfl⟩, h_pt z _⟩
  exact ⟨I.subscheme, I.subschemeι, e, inferInstance, he, h_red, h_dense⟩

end ReducedClosure

/-! ## Functions and morphisms on reduced schemes determined by dense points -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.Set _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn

/-- A universally closed morphism `f : Y ⟶ X` is surjective if every point `ξ z` of a dense family
of complex points of `X` lifts to a complex point `y z` of `Y`. -/
lemma IsDenseFamily.surjective {Z : Type} {X Y : Scheme}
    {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)} (hξ : IsDenseFamily ξ) (f : Y ⟶ X) [UniversallyClosed f]
    (y : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)) (h_lift : ∀ z : Z, y z ≫ f = ξ z) :
    Surjective f := by
  -- The range of `f` is closed and contains the dense set of the points `ξ z`.
  have h_mem (z : Z) (x : Spec (CommRingCat.of ℂ)) : ξ z x ∈ range f :=
    ⟨y z x, by rw [← h_lift z, Scheme.Hom.comp_apply]⟩
  exact ⟨fun x ↦ hξ.induction_on x f.isClosedMap.isClosed_range fun z ↦ h_mem z _⟩

namespace IsSeparatingFamily

/-- Let `e z` be complex points of the `S`-scheme `X` over the points `η z` of `S`, with `X` reduced
and the `e z` dense. Two morphisms over `S` from `X` to a separated `G` that agree at every `e z`
are equal. -/
lemma hom_ext {Z : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)} {X G : Over S}
    {e : ∀ z : Z, Over.mk (η z) ⟶ X} (he : IsSeparatingFamily fun z : Z ↦ (e z).left)
    [IsSeparated G.hom] {f g : X ⟶ G} (h_agree : ∀ z : Z, e z ≫ f = e z ≫ g) :
    f = g := by
  obtain ⟨h_red, h_dense⟩ := he
  -- The equalizer `i` of `f` and `g` is a closed subscheme through which every `e z` factors, so it
  -- is surjective onto `X`; a reduced source and a separated target then give `f = g`.
  let i : (equalizer f g).left ⟶ X.left := (equalizer.ι f g).left
  have : Surjective i := h_dense.surjective i (fun z ↦ (equalizer.lift (e z) (h_agree z)).left)
    fun z ↦ by rw [← Over.comp_left, equalizer.lift_ι]
  exact OverMorphism.ext (ext_of_isDominant_of_isSeparated G.hom (by simp) i
    (by rw [← Over.comp_left, ← Over.comp_left, equalizer.condition]))

/-- Let `e z`, `p z` be complex points of the `S`-schemes `X`, `G` over the same point `η z`, with
`X` reduced and the `e z` dense. If a linear system `W` on `X` and a projective embedding `M` of
`G`, both with the finite index set `ι`, give `e z` and `p z` the same homogeneous coordinates
`v z`, then some morphism `d : X ⟶ G` over `S` sends each `e z` to `p z` and pulls the charts and
transition functions of `M` back to those of `W`. -/
lemma exists_map_of_coords {Z ι : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)}
    [Finite ι] {v : Z → ι → ℂ} {X G : Over S} {e : ∀ z : Z, Over.mk (η z) ⟶ X}
    (he : IsSeparatingFamily fun z : Z ↦ (e z).left) {p : ∀ z : Z, Over.mk (η z) ⟶ G}
    {W : LineBundle X.left ι} {M : LineBundle G.left ι}
    (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom)
    (he_coords : ∀ z : Z, W.IsHomogeneousCoords (e z).left (v z))
    (hp_coords : ∀ z : Z, M.IsHomogeneousCoords (p z).left (v z)) :
    ∃ d : X ⟶ G, (∀ z : Z, e z ≫ d = p z) ∧ M.pull d.left = W := by
  -- `W` is the pull-back of the hyperplane bundle `H` along a map `f : X ⟶ ℙ × S` over `S`, and
  -- `M` along a closed immersion `j : G ⟶ ℙ × S` over `S`.
  let H : LineBundle (ProjSpace ι ⨯ S) ι := (ProjSpace.hyperplaneBundle ι).pull prod.fst
  obtain ⟨f, hf_over, rfl⟩ : ∃ f : X.left ⟶ ProjSpace ι ⨯ S,
      f ≫ prod.snd = X.hom ∧ H.pull f = W := hW.exists_hom_projSpace X.hom
  obtain ⟨j, hj_closed, hj_over, rfl⟩ : ∃ j : G.left ⟶ ProjSpace ι ⨯ S,
      IsClosedImmersion j ∧ j ≫ prod.snd = G.hom ∧ H.pull j = M := hM.exists_isClosedImmersion
  obtain ⟨h_red, h_dense⟩ := he
  -- Equal homogeneous coordinates give equal points of projective space.
  have h_pt (z : Z) : (p z).left ≫ j = (e z).left ≫ f :=
    isProjEmbedding_projSpace.eq_of_isHomogeneousCoords (by simp [hf_over, hj_over]) (hp_coords z)
      (he_coords z) (LineBundle.exists_landsIn _ _)
  -- So `f` sends a dense set into the image of `j`, and factors through `j`.
  have h_mem (z : Z) (x : (Over.mk (η z)).left) : f ((e z).left x) ∈ range j :=
    ⟨(p z).left x, by rw [← Scheme.Hom.comp_apply, h_pt z, Scheme.Hom.comp_apply]⟩
  have h_dense_pre : Dense (f ⁻¹' range j) :=
    h_dense.mono (range_subset_iff.2 fun z ↦ h_mem z _)
  obtain ⟨d, rfl⟩ := exists_lift_of_dense_preimage j f h_dense_pre
  exact ⟨homMk d (by rw [← hf_over, ← hj_over, Category.assoc]),
    fun z ↦ OverMorphism.ext (by simp [← cancel_mono j, h_pt z]), by simp [pull_comp]⟩

end IsSeparatingFamily

end New

/-! ## Arcs from dense complex points to arbitrary points -/

section ArcExistence

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.IsLocalRing _root_.MvPolynomial _root_.IsLocalization.AtPrime _root_.CommRingCat _root_.ValuativeRel _root_.Valuation _root_.IsIntegrallyClosed _root_.LocalSubring

/-- Let `S` be a locally noetherian scheme with finitely many complex points `η i` whose images are
dense. For every point `s` of `S` there are an index `i`, a valuation `v` of `ℂ` with values in
`ℝ≥0` and a morphism `a` from the spectrum of its valuation ring `V` to `S` that restricts to `η i`
along `Spec ℂ ⟶ Spec V` (the map `specMap` of the inclusion) and sends the closed point to `s`. -/
lemma New.exists_valuative_arc_of_isDenseFamily {S : Scheme} {ι : Type} [IsLocallyNoetherian S]
    [Finite ι] (η : ι → (Spec (of ℂ) ⟶ S)) (hη : IsDenseFamily η) (s : S) :
    ∃ (i : ι) (v : Valuation ℂ NNReal) (a : Spec (of v.valuationSubring) ⟶ S),
      specMap v.valuationSubring.subtype ≫ a = η i ∧
      a (closedPoint (of v.valuationSubring)) = s := by
  -- Some `η i` specialises to `s`, which gives a map `θ` from the local ring `O` at `s` to `ℂ`.
  -- By blowing up at `s`, find a noetherian subring `A` of `ℂ` containing the image of `O`, with a
  -- prime `p` over `s` minimal over one element; take a real valuation `v` centred above `p`.
  obtain ⟨i, h_spec⟩ : ∃ i : ι, η i (closedPoint ℂ) ⤳ s := by
    simpa [← iUnion_singleton_eq_range, ← specializes_iff_mem_closure] using hη s
  let O : CommRingCat := S.presheaf.stalk s
  let θ : O ⟶ of ℂ := S.presheaf.stalkSpecializes h_spec ≫ stalkClosedPointTo (η i)
  obtain ⟨W, hW, hW_local⟩ : ∃ (W : ValuationSubring ℂ) (hW : ∀ a : O, θ.hom a ∈ W.toSubring),
      IsLocalHom (θ.hom.codRestrict W.toSubring hW) := exists_factor_valuationRing θ.hom
  let : Algebra O W := (θ.hom.codRestrict W hW).toAlgebra
  have : IsLocalHom (algebraMap O W) := hW_local
  obtain ⟨A, x, p, hA, hp, h_max_le⟩ : ∃ (A : Subalgebra O W) (x : A) (p : Ideal A),
      IsNoetherianRing A ∧ p ∈ (span {x} : Ideal A).minimalPrimes ∧
        maximalIdeal O ≤ p.comap (algebraMap O A) :=
    exists_subalgebra_minimalPrimes_span_singleton O W
  obtain ⟨v, ψ, hψ, hp_le⟩ : ∃ (v : Valuation ℂ NNReal) (ψ : A →+* v.valuationSubring),
      (∀ a : A, (ψ a : ℂ) = algebraMap A ℂ a) ∧ p ≤ (maximalIdeal v.valuationSubring).comap ψ :=
    exists_nnreal_valuation_le_comap_maximalIdeal ℂ hp
  -- The arc is `Spec V → Spec O → S`, with `V` the ring of `v`.
  let φ : O →+* v.valuationSubring := ψ.comp (algebraMap O A)
  have hφ : ofHom φ ≫ ofHom v.valuationSubring.subtype = θ :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ hψ (algebraMap O A a))
  refine ⟨i, v, Spec.map (ofHom φ) ≫ S.fromSpecStalk s, ?_, ?_⟩
  · simp [← map_comp_assoc, hφ, θ, Spec_stalkClosedPointTo_fromSpecStalk _]
  · -- `φ` is local, so the closed point goes to the closed point.
    have h_local : maximalIdeal O ≤ (maximalIdeal v.valuationSubring).comap φ :=
      fun y hy ↦ hp_le (h_max_le hy)
    have h_closed : Spec.map (ofHom φ) (closedPoint (of v.valuationSubring)) = closedPoint O :=
      PrimeSpectrum.ext ((maximalIdeal.isMaximal O).eq_of_le (IsPrime.ne_top') h_local).symm
    exact (congrArg (S.fromSpecStalk s) h_closed).trans fromSpecStalk_closedPoint

end ArcExistence
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.Basic
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Abelian schemes: base change, finite kernels and constant functions

This file sets up abelian schemes over a base `S` in terms of `T`-points `T ⟶ A` in `Over S`,
written additively. It shows how points, sections and `O`-linear homomorphisms pass to a base
change. It proves that the kernel of a finite homomorphism into a separated commutative group scheme
over `Spec R` is `Spec S` for a finite `R`-algebra `S` (`New.Variety.exists_finite_kernel_ring`). It
also proves that global functions on the base change of an integral abelian scheme over a field to
an affine base are constant on the fibres (`New.Variety.hasConstFunctions_of_isPullback`).

## Main definitions and results

* `New.AddObj`, `New.ModuleObj O`: commutative group objects, and actions of a ring `O` on points.
* `New.IsGroupBaseChange`: base change, compatible with the group structure and the `O`-action;
  Mathlib's pullback carries both structures.
* `New.IsAbelianScheme`: smooth and proper, with surjective multiplication by every `m ≠ 0`.
  Divisibility is asked for where one usually asks for connected fibres.
* `New.Pic.atPoint`, `New.Pic.pairing`, `New.Pic.ParallelogramLaw`: for a class `c` in the Picard
  group `New.Pic` (written additively), its pull-back along a point, the pairing of two points, and
  the parallelogram law.

Notions from other files:
* `New.Pic.pull`: For p: Y → X, the homomorphism Pic X → Pic Y sending the class of a line bundle to
  the class of its pull-back.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

noncomputable section

/-! ## Abelian schemes, group base change and the Picard pairing -/

section AbelianScheme

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor

namespace New

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

/-! ### Group objects, ring actions, base change, abelian schemes -/

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

attribute [instance] ModuleObj.homModule

variable {A B T X Y : Over S} [AddObj A] [AddObj B]
  {R : outParam Type} [CommRing R] [ModuleObj R A] [ModuleObj R B] (c : R) (f : A ⟶ B)

/-! ### Homomorphisms -/

/-- The morphism f : A → B of commutative group objects is a homomorphism: composing with f is
additive on U-points for every U. -/
abbrev IsAdditive : Prop := IsAddMonHom f

/-- An isogeny is a homomorphism f : A → B that is finite, flat and surjective as a morphism of
schemes. -/
class abbrev IsIsogeny :=
  IsAddMonHom f, IsFinite f.left, Flat f.left, Surjective f.left

variable {f}

/-- A morphism `f : A ⟶ B` of commutative group objects is a homomorphism if it is additive on the
universal pair of points, the two projections `fst A A` and `snd A A` of `A ⊗ A`. -/
lemma isAdditive_of_universal (h_univ : (fst A A + snd A A) ≫ f = fst A A ≫ f + snd A A ≫ f) :
    IsAdditive f := by
  constructor
  · -- At the point `(0, 0)` of `A ⊗ A`, `h_univ` reads `f 0 = f 0 + f 0`, so `f 0 = 0`.
    have h_at_zero : (0 : 𝟙_ (Over S) ⟶ A) ≫ f = 0 ≫ f + 0 ≫ f := by
      simpa [comp_add_assoc, comp_add] using (0 : 𝟙_ (Over S) ⟶ A ⊗ A) ≫= h_univ
    simpa [Hom.zero_def] using h_at_zero
  · -- The addition of `A` is `fst A A + snd A A`, so this is `h_univ`.
    simpa [add_eq_add, comp_add] using h_univ

omit [ModuleObj R A] in
/-- A multiple `c • f` of a homomorphism `f` of commutative group objects is a homomorphism. -/
instance instIsAdditiveHSMulHomOverScheme [IsAdditive f] : IsAdditive (c • f) := by
  apply isAdditive_of_universal
  simp [add_comp]

/-! ### Structures on the pullback, and properties of morphisms over the base -/

/-! ### Translations -/

end New

end AbelianScheme

/-!
## Points, sections and homomorphisms under base change

Throughout, `h : New.IsGroupBaseChange b p` says that `p` presents the group object `A'` over `S'`
as the base change of `A` along `b : S' ⟶ S`.
-/

namespace New.IsGroupBaseChange

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Over _root_.CategoryTheory.CartesianMonoidalCategory

variable {S S' : AlgebraicGeometry.Scheme} {b : S' ⟶ S} {O : Type} [CommRing O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange (A := A) (B := A') b p)

/-- For a base change p : A' → A, a line bundle N on A and a T-point x of A', the pull-back of
the class of p*N along x equals the pull-back of the class of N along the point p∘x of A. -/
lemma atPoint_picClass_pull {T : Over S'} {ι : Type} {N : LineBundle A.left ι} (x : T ⟶ A') :
    Pic.atPoint (A := A') (T := T) (N.pull p.left).picClass x =
      (LineBundle.picClass (ι := ι) N).atPoint (h.pointEquiv x) :=
  -- by definition, both sides are the pull-back of the class of `N` along `x.left ≫ p.left`
  rfl

/-- `p` carries translation by the pulled-back section `New.IsGroupBaseChange.pullSection` of `z` to
translation by `z`. -/
lemma translation_comp (h : IsGroupBaseChange (A := A) (B := A') b p) (z : 𝟙_ (Over S) ⟶ A) :
    (translation (h.pullSection z)).left ≫ p.left = p.left ≫ (translation z).left := by
  -- `translation` adds a constant section to `𝟙`, and the map `u ↦ (map b).map u ≫ p` is additive
  have h_comm : (map b).map (New.translation (h.pullSection z)) ≫ p = p ≫ New.translation z :=
    calc (map b).map (New.translation (h.pullSection z)) ≫ p
        = (map b).map (𝟙 A') ≫ p + (map b).map (toUnit A' ≫ h.pullSection z) ≫ p :=
          h.linear.map_add (𝟙 A') (toUnit A' ≫ h.pullSection z)
      _ = p ≫ New.translation z := by simp [← h.pointEquiv_apply, pullSection, comp_add]
  exact Over.left_comp_left_eq_of_map_comp_eq h_comm

/-- Let `A'` be a base change of `A` along `b` and `B'` one of `B` along `c`, with `b c : S' ⟶ S`,
and let `F : map c ⟶ map b` be a natural map. An `O`-linear homomorphism `χ : A ⟶ B` induces
`ψ : A' ⟶ B'` such that (a) read through `pointEquiv`, the `T`-point `u ≫ ψ` is `F`, then `u`,
then `χ`; (b) `ψ` is additive and `O`-linear; (c) `ψ` sends the pull-back of a section `z` to the
pull-back of `z ≫ χ`. -/
lemma exists_hom_baseChange (h : IsGroupBaseChange (A := A) (B := A') b p) {c : S' ⟶ S}
    {B' : Over S'} {B : Over S} [AddObj B'] [AddObj B] [ModuleObj O B'] [ModuleObj O B]
    {q : (Over.map c).obj B' ⟶ B} (hB : IsGroupBaseChange c q)
    (F : Over.map c ⟶ Over.map b) (χ : A ⟶ B) [IsLinear χ] :
    ∃ ψ : A' ⟶ B',
      (∀ {T : Over S'} (u : T ⟶ A'), hB.pointEquiv (u ≫ ψ) = F.app T ≫ h.pointEquiv u ≫ χ) ∧
      IsLinear ψ ∧
      ∀ z : 𝟙_ (Over S) ⟶ A, h.pullSection z ≫ ψ = hB.pullSection (z ≫ χ) := by
  -- `ψ` is the point of `B'` that corresponds to `F.app A' ≫ p ≫ χ`. Each property is checked after
  -- applying the injective linear map `hB.pointEquiv`, where `hψ` reduces it to a property of `χ`.
  obtain ⟨ψ, h_def⟩ := hB.pointEquiv.surjective (F.app A' ≫ p ≫ χ)
  -- (a), by naturality of `F`
  have hψ {T : Over S'} (u : T ⟶ A') :
      hB.pointEquiv (u ≫ ψ) = F.app T ≫ h.pointEquiv u ≫ χ :=
    calc hB.pointEquiv (u ≫ ψ) = (map c).map u ≫ hB.pointEquiv ψ := by simp [pointEquiv_apply]
      _ = (map c).map u ≫ F.app A' ≫ p ≫ χ := by rw [h_def]
      _ = F.app T ≫ h.pointEquiv u ≫ χ := by
          rw [NatTrans.naturality_assoc, pointEquiv_apply, Category.assoc]
  have h_universal : (fst A' A' + snd A' A') ≫ ψ = fst A' A' ≫ ψ + snd A' A' ≫ ψ := by
    simp [← hB.pointEquiv.apply_eq_iff_eq, hψ, add_comp, comp_add]
  have h_add : IsAdditive ψ := isAdditive_of_universal h_universal
  refine ⟨ψ, hψ, { h_add with smul_id_comp := fun m ↦ ?_ }, fun z ↦ ?_⟩
  · -- (b): `O`-linearity of `ψ`, from that of `h.pointEquiv` and of `χ`
    apply hB.pointEquiv.injective
    calc hB.pointEquiv ((m • 𝟙 A') ≫ ψ) = F.app A' ≫ h.pointEquiv (m • 𝟙 A') ≫ χ := hψ (m • 𝟙 A')
      _ = m • (F.app A' ≫ h.pointEquiv (𝟙 A') ≫ χ) := by simp
      _ = m • hB.pointEquiv (𝟙 A' ≫ ψ) := by rw [hψ]
      _ = hB.pointEquiv (m • ψ) := by rw [Category.id_comp, LinearEquiv.map_smul]
  · -- (c): after `hB.pointEquiv`, both sides are the constant point `z ≫ χ`
    apply hB.pointEquiv.injective
    simp [pullSection, hψ]

end New.IsGroupBaseChange

/-!
## Kernels of finite homomorphisms

`New.AddObj B` makes `B` a commutative group object with zero section `ζ[B]`, and `New.specOver R S`
is `Spec S` as a scheme over `Spec R`.
-/

section KernelRing

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.AddMonObj

namespace New.Variety

variable {R : Type} [CommRing R] {A B : Over (Spec ⟨R⟩)} [AddObj B] {f : A ⟶ B}

omit [AddObj B] in
/-- If `A` is locally of finite presentation over `Spec R` and `B` is locally of finite type over
`Spec R`, then every morphism `f : A ⟶ B` over `Spec R` is locally of finite presentation. -/
lemma locallyOfFinitePresentation_left [hB : LocallyOfFiniteType B.hom]
    [h : LocallyOfFinitePresentation A.hom] :
    LocallyOfFinitePresentation f.left := by
  -- On affine opens `V ≤ f ⁻¹ U`: `Γ(V)` is finitely presented and `Γ(U)` of finite type over `R`,
  -- so `Γ(V)` is finitely presented over `Γ(U)`.
  rw [← f.w] at h
  refine ⟨fun {U} hU {V} hV hVU ↦ ?_⟩
  have hV_pres : ((f.left ≫ B.hom).appLE ⊤ V le_top).hom.FinitePresentation :=
    LocallyOfFinitePresentation.finitePresentation_appLE (f.left ≫ B.hom) (isAffineOpen_top _) hV
      le_top
  have hU_type : (B.hom.appLE ⊤ U le_top).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE B.hom (isAffineOpen_top _) hU le_top
  rw [← f.left.appLE_comp_appLE B.hom ⊤ U V le_top hVU] at hV_pres
  exact hV_pres.of_comp_finiteType _ hU_type

open _root_.CategoryTheory.MonoidalCategory in
/-- A morphism `f : A ⟶ B` over `Spec R` is zero exactly when, as a morphism of schemes, it factors
through the zero section `ζ[B]` of `B`. -/
lemma eq_zero_iff_factors_zero_section :
    f = 0 ↔ ∃ l : A.left ⟶ (𝟙_ (Over (Spec (CommRingCat.of R)))).left, l ≫ ζ[B].left = f.left := by
  constructor
  · -- `0 : A ⟶ B` is the structure morphism of `A` followed by the zero section
    intro hf
    refine ⟨A.hom, ?_⟩
    simp [hf, Hom.zero_def]
  · -- `l` is the structure morphism of `A`, since `ζ[B]` is a section of `B`
    rintro ⟨l, hl⟩
    apply OverMorphism.ext
    simp [Hom.zero_def, ← f.w, ← hl]

/-- `ι : Spec S ⟶ A` is the kernel of `f : A ⟶ B` over `Spec R`, and `S` is finite over `R`: `ι` is
a closed immersion killed by `f`, through which every point of `A` killed by `f` factors; `S` is
flat over `R` if `f` is flat. -/
structure IsFiniteKernelRing (f : A ⟶ B) (S : CommAlgCat R) (ι : specOver R S ⟶ A) : Prop where
  /-- `S` is a finite `R`-module. -/
  finite : Module.Finite R S
  /-- `S` is flat over `R` if `f` is flat. -/
  flat : ∀ [Flat f.left], Module.Flat R S
  /-- `ι` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion ι.left
  /-- `ι` is killed by `f`. -/
  comp_eq_zero : ι ≫ f = 0
  /-- Every point of `A` killed by `f` factors through `ι`. -/
  exists_comp_eq : ∀ ⦃T : Over (Spec (CommRingCat.of R))⦄ (y : T ⟶ A),
    y ≫ f = 0 → ∃ z : T ⟶ specOver R S, z ≫ ι = y

variable [IsSeparated B.hom]

/-- The zero section of a separated commutative group scheme is a closed immersion. -/
instance instIsClosedImmersionLeftSchemeZeroOverSpecOf_solutions : IsClosedImmersion ζ[B].left := by
  -- The zero section is a section of the separated morphism `B.hom`.
  have h_id : IsClosedImmersion (ζ[B].left ≫ B.hom) := by
    simpa using (inferInstance : IsClosedImmersion (𝟙 (Spec (CommRingCat.of R))))
  -- `MorphismProperty.of_postcomp` takes the property `@IsClosedImmersion` as its first argument
  exact of_postcomp @IsClosedImmersion ζ[B].left B.hom (inferInstance : IsSeparated B.hom) h_id

/-- Let `B` be a separated commutative group scheme over `R` and `f : A ⟶ B` a finite morphism over
`R`. The fibre of `f` over the zero section is affine: it is `Spec S` for a finite `R`-algebra `S`,
flat over `R` if `f` is flat (`New.Variety.IsFiniteKernelRing`). -/
lemma exists_finite_kernel_ring (hf : IsFinite f.left) :
    ∃ (S : CommAlgCat R) (ι : specOver R S ⟶ A), IsFiniteKernelRing f S ι := by
  -- The kernel is the pull-back `Spec P` of the zero section along the affine morphism `f`;
  -- finiteness, flatness and being a closed immersion are stable under base change.
  obtain ⟨P, φ, i, h_pb⟩ := exists_isPullback_SpecMap f.left ζ[B].left
  let : Algebra R P := φ.hom.toAlgebra
  -- finiteness and flatness
  have h_finite : Module.Finite R P := (IsFinite.SpecMap_iff φ).mp (of_isPullback h_pb hf)
  have h_flat : ∀ [Flat f.left], Module.Flat R P :=
    fun [Flat f.left] ↦ Flat.SpecMap_iff.mp (of_isPullback h_pb inferInstance)
  -- the closed immersion `ι`, killed by `f`
  have h_over : i ≫ A.hom = Spec.map φ :=
    calc i ≫ A.hom = i ≫ f.left ≫ B.hom := by rw [Over.w f]
      _ = Spec.map φ ≫ ζ[B].left ≫ B.hom := h_pb.w_assoc B.hom
      _ = Spec.map φ := by simp
  let ι : specOver R P ⟶ A := homMk i h_over
  have h_closed : IsClosedImmersion ι.left := of_isPullback h_pb.flip inferInstance
  have h_zero : ι ≫ f = 0 := eq_zero_iff_factors_zero_section.mpr ⟨Spec.map φ, h_pb.w.symm⟩
  refine ⟨.of R P, ι, h_finite, h_flat, h_closed, h_zero, fun T y hy ↦ ?_⟩
  -- a point `y` killed by `f` and the structure morphism of `T` map to the pull-back square
  have hy_left : y.left ≫ f.left = T.hom ≫ ζ[B].left := by
    simpa [Hom.zero_def] using congrArg CommaMorphism.left hy
  exact ⟨homMk (h_pb.lift y.left T.hom hy_left) (h_pb.lift_snd y.left T.hom hy_left),
    OverMorphism.ext (h_pb.lift_fst y.left T.hom hy_left)⟩

end New.Variety

end KernelRing

/-!
## Global functions on a base change of an abelian variety

`New.HasConstFunctions s` says that global sections of `X`, viewed as functions on ring-valued
points (`New.PointFn.ofSection`), are constant on the fibres of `s`.
-/

section ConstantFunctions

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.PointFn _root_.AlgebraicGeometry.Scheme.Hom _root_.CategoryTheory.AddMonObj

/-- For s : X → S, every function regular on all of X takes equal values at two ring-valued
points of X with the same image under s. -/
def New.HasConstFunctions {X S : Scheme} (s : X ⟶ S) : Prop :=
  ∀ (c : Γ(X, ⊤)) (B : CommRingCat) (x y : Spec B ⟶ X),
    x ≫ s = y ≫ s → ofSection c B x = ofSection c B y

/-- Let A be an integral abelian scheme over a field k and X = A ×_k Spec C. A function regular on
all of X takes equal values at any two ring-valued points with the same image in Spec C. -/
lemma New.Variety.hasConstFunctions_of_isPullback {k : Type} [Field k]
    {A : Over (Spec (CommRingCat.of k))}
    [IsAbelianScheme A] [IsIntegral A.left] {X : Scheme} {C : CommRingCat} {p : X ⟶ A.left}
    {s : X ⟶ Spec C} {q : Spec C ⟶ Spec (CommRingCat.of k)}
    (h_pullback : IsPullback (P := X) (Y := Spec C) p s A.hom q) :
    HasConstFunctions s := by
  -- Flat base change gives `Γ(X) = Γ(A) ⊗[k] C`, and `k → Γ(A)` is onto; so `C → Γ(X)` is an
  -- epimorphism, and evaluation at a point of `X` is determined by its image in `Spec C`.
  intro f B x y hxy
  have h_top : (⊤ : X.Opens) = p ⁻¹ᵁ ⊤ ⊓ s ⁻¹ᵁ ⊤ := by simp
  have h_pushout : IsPushout (A.hom.appLE ⊤ ⊤ le_top) (q.appLE ⊤ ⊤ le_top) (p.appLE ⊤ ⊤ le_top)
      (s.appLE ⊤ ⊤ le_top) :=
    (isIso_pushoutSection_iff h_pullback le_top le_top h_top).mp <|
      isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h_pullback le_top le_top h_top
        (isAffineOpen_top _) (isAffineOpen_top _) (isCompact_preimage A.hom (U := ⊤) (by simp))
        (isQuasiSeparated_preimage A.hom (U := ⊤) isQuasiSeparated_univ)
  -- `Γ(A)` is a field, so evaluation at the zero section is injective; it is a retraction of
  -- `k → Γ(A)`, which is therefore surjective.
  let _ : Field Γ(A.left, ⊤) := (isField_of_universallyClosed _ A.hom).toField
  have h_inj : Function.Injective ζ[A].left.appTop :=
    RingHom.injective (S := Γ(Spec (.of k), ⊤)) ζ[A].left.appTop.hom
  have h_surj : Function.Surjective A.hom.appTop := fun a ↦ by
    refine ⟨ζ[A].left.appTop a, h_inj ?_⟩
    -- `ζ[A]` is a section of `A.hom`, so `ζ[A].left.appTop` undoes `A.hom.appTop`
    show ζ[A].left.appTop (A.hom.appTop (ζ[A].left.appTop a)) = ζ[A].left.appTop a
    have h_sec : ζ[A].left ≫ A.hom = 𝟙 _ := by simp
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h_sec]
    simp
  have h_appLE : A.hom.appLE ⊤ ⊤ le_top = A.hom.appTop := appLE_eq_app A.hom
  have h_epi : Epi (s.appLE ⊤ ⊤ le_top) :=
    h_pushout.epi_inr_of_epi (ConcreteCategory.epi_of_surjective _ (by rwa [h_appLE]))
  -- Both evaluations agree on the sections that come from `Spec C`, since `x ≫ s = y ≫ s` (`hxy`).
  have h_agree : s.appLE ⊤ ⊤ le_top ≫ evalSection x landsIn_top =
      s.appLE ⊤ ⊤ le_top ≫ evalSection y landsIn_top := by
    grind [evalSection, appLE_comp_appLE]
  rw [ofSection_eq landsIn_top, ofSection_eq landsIn_top, h_epi.left_cancellation _ _ h_agree]

end ConstantFunctions

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Geometric points, specialisation, separating products and integral abelian varieties

Let `k` be an algebraically closed field. For schemes and morphisms locally of finite type, points
with values in `k` detect nonempty locally closed sets and images of morphisms, and this is used to
spread properties over commutative group schemes.
Smooth morphisms are shown to be geometrically reduced, and abelian schemes over `k` are shown to be
integral. The file also records that flat morphisms are injective on stalks. Finally it gives
criteria for families of complex points to be separating over a stalk of the base and on a product
of flat schemes.

## Main definitions and results

* `New.exists_section_mem`, `New.exists_point_mem`: a nonempty locally closed set in a scheme
  locally of finite type over `k` contains a `k`-point.
* `New.IsDenseFamily.of_fibres`: if the complex points `η i` are dense in `S` and `A` is smooth over
  `S`, a family containing every complex point of `A` over the `η i` is dense in `A`.
* `New.AddObj.property_of_isOpenImmersion`: take a commutative group scheme (`New.AddObj`) locally
  of finite type over `k`. A property induced by a property of ring maps spreads from a nonempty
  open part to the whole scheme, by translation.
* `New.AddObj.smoothOfRelativeDimension_of_fibres`: the relative dimension of an abelian scheme can
  be read off the fibres through a dense family of points.
* `New.isSeparatingFamily_stalk`: for `A` and `S` reduced and dense points of `A` with finitely many
  images in `S`, the lifts of those that factor through a stalk of `S` separate the base change of
  `A` to that stalk.
* `New.IsSeparatingFamily.prod`: separating points of `B`, paired with dense points of the fibres of
  `A` over their images in `S`, separate `A ×_S B`, for `A`, `B` flat and locally of finite type,
  `A` reduced, and `S` reduced, locally noetherian, with finitely many dense complex points.

Notions from other files:
* `New.IsDenseFamily`: the images of a family of complex points are dense.
* `New.IsSeparatingFamily`: the family is dense and the scheme is reduced.
* `New.IsAbelianScheme`: a smooth proper commutative group scheme on which multiplication by every
  `m ≠ 0` is surjective.
* `New.translation`: translation x ↦ x + z by a section z of a commutative group scheme.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Points over algebraically closed fields -/

/-!
## Geometric reducedness of smooth morphisms and integral abelian varieties

Two instances. A smooth morphism of schemes is geometrically reduced (locally it is étale over a
polynomial ring, `New.Variety.isReduced_of_algebra_etale`). An abelian scheme over an algebraically
closed field is integral. Here `New.IsAbelianScheme` asks a commutative group scheme to be smooth,
proper and divisible (multiplication by each `m ≠ 0` is onto); divisibility takes the place of the
usual connectedness of the fibres, and the second instance recovers it.
-/

/-!
## Specialisation to geometric points and flat morphisms on stalks

`New.Variety.AllSpecializeTo S Q` says that every point of `S` specialises to a geometric point with
the property `Q`.
-/

/-!
## Separating families of points over a stalk and on products of flat schemes

A family of complex points of a scheme is separating (`New.IsSeparatingFamily`) if the scheme is
reduced and the points are dense (`New.IsDenseFamily`); regular functions are then determined by
their values there.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.pullback _root_.Set _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn _root_.Filter

/-- The points of a finite set `C` that lie near `s` specialise to `s`. -/
lemma eventually_specializes_of_finite {T : Type*} [TopologicalSpace T] {C : Set T}
    (hC : C.Finite) (s : T) : ∀ᶠ t in nhds s, t ∈ C → t ⤳ s := by
  suffices h : ∀ᶠ t in nhds s, ∀ c ∈ C, t = c → c ⤳ s from h.mono fun t ht htC ↦ ht t htC rfl
  refine hC.eventually_all.2 fun c _ ↦ eventually_imp_distrib_right.2 fun h_freq ↦ ?_
  exact specializes_iff_mem_closure.2 h_freq.mem_closure

open _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant _root_.AlgebraicGeometry.LocallyOfFiniteType _root_.CategoryTheory.CartesianMonoidalCategory

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.AppellHumbertData
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: Appell–Humbert data and factors of automorphy

This file defines theta functions on a finite-dimensional complex vector space `V` for a subgroup
`L` and a form `B`. The form has type `ThetaTori.LatticeForm L`, which is `RealComplexForm V`
tagged with `L` and imposes no condition. `B` is real linear in the first argument and complex
linear in the second, and is not assumed hermitian. The file also defines the Riemann form
`E = New.RealComplexForm.riemannForm B`, Appell–Humbert data, twisted translations and the dual
lattice, and proves their first properties. Under the assumption that `L` is a full lattice, it
treats factors of automorphy, positive Riemann forms and theta functions without zeros. Below,
`𝐞 t` is `exp (2πi t)` (`New.coe_fourierChar_eq_exp`).

## Main definitions and results

* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`. Products and powers of theta
  functions are theta functions (`New.thetaSpace.mul`, `New.thetaSpace.pow`).
* `New.IsAppellHumbert`: Appell–Humbert data; then `riemannForm B` is integral on `L`
  (`New.IsAppellHumbert.le_dualLattice`).
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`. Two
  of these commute, for Appell–Humbert data, up to `𝐞 (E u v)`
  (`New.IsAppellHumbert.thetaShift_comm`). Those by vectors of the dual lattice
  `New.RealComplexForm.dualLattice` preserve, for such data, the theta functions
  (`New.IsAppellHumbert.thetaShift_mem_of_mem_dualLattice`).

## Relation to the literature

Known; see `Lib.Shimura.ComplexTheta.DimensionFormula` for sources.
-/

noncomputable section

/-!
## Theta functions, Riemann forms and Appell–Humbert data

The definitions (theta functions, the Riemann form, Appell–Humbert data, twisted translations and
the dual lattice) and their first properties.
-/

section ThetaSpace

namespace New

open _root_.Complex _root_.LinearMap _root_.Submodule _root_.FourierTransform
open scoped _root_.Real

/-! ### Definitions -/

export RealComplexForm (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply
  thetaSpace)

/-! ### Consequences of the Appell–Humbert conditions -/

/-! ### Translates, products and powers of a theta function -/

end New

end ThetaSpace

/-!
## Factors of automorphy, positive Riemann forms and theta functions without zeros

`L` is a full lattice in a finite-dimensional complex space `V`, and the form `B` is real-linear in
the first variable and complex-linear in the second.

* `New.exists_factor_of_automorphy`: if `f` has no zero and each quotient `w ↦ f (l + w) / f w` has
  constant logarithmic derivative, then for some `B` with symmetric real part
  `f (z + l) = f z * exp (B l z) * f l / f 0`.
* `New.IsPosRiemann.isDualFamily`: for a positive Riemann form `E` the characters
  `x ↦ exp (2πi E(x, a))`, `a` in the dual lattice, separate the points of `V ⧸ L`.
* `New.IsAppellHumbert.eq_exp_of_ne_zero`: a theta function without zeros is
  `f 0 * exp (B z z / 2)`.
-/

namespace New

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

/-- Let f : V → ℂ have no zero, and for each l in the lattice L let the quotient w ↦ f(l + w)/f(w)
have as logarithmic derivative a constant complex-linear form. Then there is a form B, real-linear
in the first variable and complex-linear in the second, such that (a) f(z + l) =
f(z)·exp(B(l, z))·f(l)/f(0) for l in L and z in V, and (b) the real part of B is symmetric. -/
lemma exists_factor_of_automorphy (hf_ne : ∀ z : V, f z ≠ 0)
    (h_logDeriv : ∀ l : L, ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w ↦ f (l + w) / f w) ((f (l + z) / f z) • a) z) :
    ∃ B : RealComplexForm V,
      -- (a)
      (∀ l ∈ L, ∀ z : V, f (z + l) = f z * exp (B l z) * f l / f 0) ∧
      -- (b)
      ∀ u v : V, (B u v).re = (B v u).re := by
  -- The logarithmic derivatives `a l` are additive in `l`, so they extend to a real-linear `B`.
  -- Integrating gives the factor of automorphy; computing `f (l + m)` in both orders gives the
  -- symmetry of `Re B` on `L`, which spans `V` over `ℝ`.
  choose a ha using h_logDeriv
  have a_add (l m : L) : a (l + m) = a l + a m := by
    -- The quotient for `l + m` is that for `m` times the translate by `m` of that for `l`.
    have h_quot : (fun w : V ↦ f (↑(l + m) + w) / f w) =
        fun w : V ↦ f (↑m + w) / f w * (f (↑l + (↑m + w)) / f (↑m + w)) := by
      ext w
      simp [add_assoc, field, hf_ne]
    have h_prod : HasFDerivAt (fun w : V ↦ f (↑(l + m) + w) / f w)
        ((f (↑m + 0) / f 0) • (f (↑l + (↑m + 0)) / f (↑m + 0)) • a l +
          (f (↑l + (↑m + 0)) / f (↑m + 0)) • (f (↑m + 0) / f 0) • a m) 0 := by
      rw [h_quot]
      exact (ha m 0).mul ((hasFDerivAt_comp_add_left (m : V)).mpr (ha l ((m : V) + 0)))
    refine (smul_right_inj (div_ne_zero (hf_ne _) (hf_ne 0))).mp
      ((ha (l + m) 0).unique (h_prod.congr_fderiv ?_))
    -- Both coefficients are `f (l + m) / f 0`.
    match_scalars <;> simp [field, hf_ne]
  -- Extend `a` from a `ℤ`-basis of `L`, which is an `ℝ`-basis of `V`.
  obtain ⟨B, rfl⟩ : ∃ B : V →L[ℝ] V →L[ℂ] ℂ, (fun l : L ↦ B l) = a := by
    let F : L →+ V →L[ℂ] ℂ := AddMonoidHom.mk' a a_add
    refine ⟨((finBasis ℤ L).ofZLatticeBasis ℝ L).constrL (F ∘ finBasis ℤ L), ?_⟩
    -- The extension agrees with `F`, that is with `a`, on the basis and hence on `L`.
    have h_F : ∀ l : L, F l = a l := fun _ ↦ rfl
    simpa [Int.cast_smul_eq_zsmul, ← map_sum, ← map_zsmul, funext_iff] using h_F
  have factor (l : V) (hl : l ∈ L) (z : V) : f (z + l) = f z * (B l z).exp * f l / f 0 := by
    -- `w ↦ f (l + w) / f w * exp (-B l w)` has derivative zero, so it is constant.
    have h_deriv (w : V) : HasFDerivAt (fun w : V ↦ f (l + w) / f w * exp (-B l w)) 0 w :=
      ((ha ⟨l, hl⟩ w).mul (-B l).hasFDerivAt.cexp).congr_fderiv (by module)
    have const : f (l + z) / f z * exp (-B l z) = f (l + 0) / f 0 * exp (-B l 0) :=
      is_const_of_fderiv_eq_zero (fun w ↦ (h_deriv w).differentiableAt)
        (fun w ↦ (h_deriv w).fderiv) z 0
    simpa [exp_neg, add_comm, field, hf_ne] using const
  have re_symm (l : V) (hl : l ∈ L) (m : V) (hm : m ∈ L) : (B l m).re = (B m l).re := by
    -- Compute `f (m + l)` by translating `m` by `l` and by translating `l` by `m`.
    have h_two : f m * exp (B l m) * f l / f 0 = f l * exp (B m l) * f m / f 0 := by
      rw [← factor l hl m, ← factor m hm l, add_comm]
    have exp_eq : exp (B l m) = exp (B m l) := by
      simpa [mul_comm, mul_left_comm, field, hf_ne] using h_two
    simpa [norm_exp] using congrArg (‖·‖) exp_eq
  refine ⟨B, factor, fun u v ↦ ?_⟩
  -- Both sides are real-bilinear in `(u, v)`, and `L` spans `V` over `ℝ`.
  have span_top : ∀ x : V, x ∈ span ℝ (L : Set V) := eq_top_iff'.mp IsZLattice.span_top
  induction span_top u, span_top v using span_induction₂ with
  | mem_mem x y hx hy => exact re_symm x hx y hy
  | _ => simp [*]

/-! ### Positive Riemann forms and the dual lattice -/

omit [IsFullRankLattice L] in
/-- Positivity of the Riemann form is an open condition on `B`: if the Riemann form of `B` is
positive (instance `hp`), so is that of `B - A` for every `A` near `0`. -/
lemma IsPosRiemann.eventually_add_neg :
    ∀ᶠ A : ThetaTori.LatticeForm L in nhds 0, IsPosRiemann (B + -A) := by
  -- Positivity on the unit sphere, a compact set, persists under a small change of the form.
  have sphere_pos : ∀ᶠ A in nhds (0 : RealComplexForm V), ∀ u ∈ Metric.sphere (0 : V) 1,
      (B - A).riemannForm u (I • u) ∈ Set.Ioi 0 := by
    -- At `A = 0` the values lie in the open set `Set.Ioi 0`.
    refine (isCompact_sphere 0 1).eventually_forall_mem (fun A u ↦ (B - A).riemannForm u (I • u)) _
      (fun u hu ↦ Ioi_mem_nhds ?_) ?_
    · simpa using hp.riemannForm_pos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
    · simp [riemannForm]
      fun_prop
  -- Scale a nonzero vector to the sphere.
  filter_upwards [sphere_pos] with A hA
  refine ⟨fun u hu ↦ ?_⟩
  have h_unit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by simp [norm_smul, hu]
  simpa [smul_comm I, hu, norm_smul] using hA (‖u‖⁻¹ • u) h_unit

/-! ### Theta functions on complex lines -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.GridPaths
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`. Here only the indices occur.

A path goes from `(m, 0)` to `(0, m)` by steps up (`j` grows) or left (`i` falls) and meets the
diagonal once, at some `(l, l)`. Its first half lies in the grid of the `Ỹ` and its second half in
that of the `Y`. Both halves are recorded in one shape, as paths from `(0, m)` to `(l, l)` by steps
down or right. The half in the grid of the `Y` is read backwards, the way conjugate forms move. The
half in the grid of the `Ỹ` is read forwards, the way forms move, with the two indices exchanged: a
step left is recorded as a step down, and a step up as a step right.

## Main definitions and results

* `New.GridPath`: a monotone path in one grid. `New.TwoGridPath`: a path through both grids, given
  by two halves that meet on the diagonal.
* `New.TwoGridPath.Turn`: a turn replaces a node `(i, j)` by `(i + 1, j + 1)`.
* `New.TwoGridPath.exists_turn`: every path but the last can be turned.
* `New.TwoGridPath.turn_induction`: induction backwards along turns, one at each `(i, j)` with
  `i, j < m`, from the last path to the first.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset

namespace TwoGridPath

variable {m : ℕ} {Γ Γ' : TwoGridPath m} {s : ℕ × ℕ}

/-- `Turn Γ (i, j) Γ'`: the path `Γ` reaches `(i, j)` from the right and leaves it upwards, and `Γ'`
arises from `Γ` by replacing the node `(i, j)` by `(i + 1, j + 1)`. -/
inductive Turn : TwoGridPath m → ℕ × ℕ → TwoGridPath m → Prop
  /-- A turn off the diagonal, at a corner `(a, b)` where one half comes down and leaves to the
  right. For `half true` the node has the indices `(b, a)`. -/
  | inner (Γ : TwoGridPath m) (z : Bool) {a b : ℕ} (q : GridPath 0 m a (b + 1))
      (r : GridPath (a + 1) b Γ.diagonalIndex Γ.diagonalIndex)
      (hΓ : Γ.half z = q.down.right.append r) :
      Turn Γ (bif z then (b, a) else (a, b))
        ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩
  /-- A turn on the diagonal: both halves end with a step down. -/
  | diagonal {j : ℕ} (q : Bool → GridPath 0 m j (j + 1)) :
      Turn ⟨j, fun z : Bool ↦ (q z).down⟩ (j, j) ⟨j + 1, fun z : Bool ↦ (q z).right⟩

/-- The unit squares between the first path and `Γ`, each named by its corner with the least
indices: the `(i, j)` with `i, j < Γ.diagonalIndex`, the squares of `Γ.half false`, and the mirror
images in the diagonal of the squares of `Γ.half true`. -/
def squares (Γ : TwoGridPath m) : Finset (ℕ × ℕ) :=
  range Γ.diagonalIndex ×ˢ range Γ.diagonalIndex ∪ (Γ.half false).squares ∪
    (Γ.half true).squares.image Prod.swap

end TwoGridPath

end New

end
end GRHReadable
end


