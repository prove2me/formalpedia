-- Prove2me | Definitions.hex_75.hex_d6.Def_GRHReadableT035
-- name    : GRHReadableT035
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:13:52.614633+00:00
-- url     : https://prove2.me/theorems/75d6c4ad-a724-51c1-97e7-3cf93bf71fc4
-- title:
--   Definitions bundle GRHReadableT035 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 141 declarations of that development: 25 definitions, 2 inductive types or structures, 8 instances and 106 theorems. The definitions and types are `GRHReadable.New.AutChar.HasWeight.baseChangeAlgebraic`, `GRHReadable.New.AutChar.tameChars`, `GRHReadable.New.CMLattice.IsTorsion`, `GRHReadable.New.CMLattice.monomialDeg`, `GRHReadable.New.CMLattice.monomialSection`, `GRHReadable.New.CMLattice.spanningExponents`, `GRHReadable.New.HasThetaCoords`, `GRHReadable.New.IsHeckeOfType.toAlgebraic`, `GRHReadable.New.PEL.HasClassLaws`, `GRHReadable.New.ThetaTori.ThetaTorus`, `GRHReadable.New.Variety.PadicTest.thetaIso`, `GRHReadable.New.Variety.affineSpace.snoc`, `GRHReadable.New.Variety.detCochain`, `GRHReadable.New.Variety.detCocycle`, `GRHReadable.New.Variety.jouanolouRel`, `GRHReadable.New.Variety.periodicSeq`, `GRHReadable.New.Variety.periodicSeq.shift`, `GRHReadable.New.Variety.thetaChart`, `GRHReadable.New.Variety.thetaEval`, `GRHReadable.New.Variety.wittConstCoeff`, `GRHReadable.New.blockParahoric`, `GRHReadable.New.dilationGroup`, `GRHReadable.New.invFirstRows`, `GRHReadable.New.invLastRows`, `GRHReadable.New.levelOf`, `GRHReadable.New.levelOf.reduction`, `GRHReadable.New.thetaQuotient`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharacter`, `Lib.Adelic.Adeles.LocalFactors`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Unitary.CongruenceLevels`, `Lib.Adelic.Unitary.RationalPoints`, `Lib.Adelic.Unitary.WeakApproximation`, `Lib.Adelic.Witt.WittTheorem`, `Lib.CM.ConjugateCurve`, `Lib.CM.Integrality.TorsionValues`, `Lib.CM.Sigma.Basic`, `Lib.CM.Sigma.ThetaSections`, `Lib.ClassField.HeckeCharacter.AlgebraicValues`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.ClassField.HeckeL.EulerProduct`, `Lib.ClassField.Places.TameInertia`, `Lib.Cohomology.Hodge.GrothendieckSymbol`, `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.General.LinearAlgebra.HermiteForm`, `Lib.General.LinearAlgebra.PartnerAlgebra`, `Lib.LocalGL.Iwahori.ParahoricStructure`, `Lib.PadicComparison.Crystalline.DividedPowerEnvelope`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicComparison.ToricTower`, `Lib.Shimura.ArcExtension`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`, `Lib.Weil.TameGaussSum`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026` and `GRHReadableT027` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT050`, `GRHReadableT051`, `GRHReadableT052`, `GRHReadableT053`, `GRHReadableT054`, `GRHReadableT055`, `GRHReadableT056`, `GRHReadableT057`, `GRHReadableT058` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_20.hex_3e.Def_GRHReadableT023
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_24.hex_3e.Def_GRHReadableT027

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.AdditiveCharacter
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGfForall𝔸f _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasGaussianIntegralMatrixHMulRealCastCardSumUniv _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isDualFamily_ratAdeles _root_.GRHReadable.New.isDualFamily_ratMatrices _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The additive character, Haar measures and the rational lattice in the adeles

The adeles `New.𝔸` of a number field `E` are one copy of `ℂ` for each infinite place, times the
finite adeles `New.𝔸f`; this is the adele ring when `E` is totally complex. `New.Ô` is the ring of
integral finite adeles. The file defines the standard additive character and the Haar measures
used in Fourier analysis on `New.𝔸`. For a totally complex field `E`, it proves that `E`, embedded
diagonally by `New.toAdele`, is a cocompact lattice of covolume one, and so are vectors and matrices
over `E`. The proof uses a fundamental domain built from a fractional ideal.

## Main definitions and results

* `New.ψf`: the character of the finite adeles that is trivial on `New.Ô` (`New.ψf_eq_one_of_mem`)
  and is `𝐞 (tr a)` on `a ∈ E` (`New.ψf_coe`), where `𝐞 t = exp (2πi t)`. These two properties
  define it, since every finite adele is an element of `E` plus an integral one.
* `New.stdAddChar`: its product with `𝐞 (-∑_w 2 re x_w)`. Here `x_w` is the component of the adele
  at the infinite place `w`.
* `New.volume_Ô`: `volume` on the finite adeles gives `New.Ô` the mass `New.volÔ`. On a completion
  `New.LocField w`, `volume` gives the local integers mass one (`New.volume_LocInt`). On the adeles
  it is the product with Lebesgue measure on each `ℂ`.
* `New.ratAdeles`, `New.ratVectors`, `New.ratMatrices`: the rational points, vectors and matrices.
* `New.HasFundDomain`: a compact set contains a fundamental domain of volume one.
* `New.IsCovolOneLattice`: a discrete cocompact subgroup whose quotient measure has mass one.

Notions from other files:
* `New.LocField`, `New.LocInt`: The completion E_w of E at the finite place w and its ring of
  integers.
* `New.PlaceEmbedding E`: a choice, for each infinite place `w`, of a complex embedding `Φ w` of
  `E` that induces `w`. The map `New.toAdele` uses these embeddings at the infinite places.

## Relation to the literature

For totally complex `E` the file proves a known result: a number field is a discrete subgroup of its
adeles with compact quotient, here with a measure for which the covolume is one.
-/

noncomputable section

/-!
## A fundamental domain for a fractional ideal and its volume

`New.exists_fundDomain_prod` builds a fundamental domain `F ×ˢ O` for a number field `I` acting by
translations on `V × W` (in the applications: infinite part times finite part of adeles), with `F` a
fundamental parallelotope of a fractional ideal, and gives the volume of `F`.
-/

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField.InfinitePlace _root_.NumberField.IsTotallyComplex _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.QuotientAddGroup
open scoped _root_.Pointwise

namespace New

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

variable {E m n f C}

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

/-! ### From a fundamental domain to a lattice -/

/-! ### The rational points of the adeles and finiteness in compact sets -/

/-- For totally complex `E` and finite `m`, `n`, a compact set of adelic `m × n` matrices contains
the entrywise diagonal images of only finitely many matrices over `E`. -/
lemma finite_setOf_map_toAdele_mem [Fintype m] {K : Set (Matrix m n (𝔸 E))} (hK : IsCompact K) :
    {A : Matrix m n E | A.map toAdele ∈ K}.Finite :=
  (isCovolOneLattice_ratMatrices (E := E) (m := m) (n := n)).finite_preimage
    (Matrix.map_injective (toAdele (E := E)).injective) hK

end New

end RationalLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDiscreteTopologyDiscreteUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instHasGaussianIntegralMatrixHMulRealCastCardSumUniv _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Filling.frameGram_inv _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Function _root_.Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

namespace Space

attribute [local simp] _root_.GRHReadable.New.Space.xFin
/-- The group `V.Γ = x⁻¹ U(J)(E) x` of rational points of a space `V = (J, x)` is discrete, because
the rational matrices are discrete among the adelic ones. -/
instance discreteTopology_Gamma : DiscreteTopology V.Γ := by
  -- `V.toRatCoords : g ↦ x g x⁻¹` is a continuous injection of `V.Γ` into the rational matrices
  have h_mem (g : V.Γ) : (V.toRatCoords g : GL n (𝔸 E)).val ∈ ratMatrices E n n := by
    obtain ⟨γ, hγ⟩ : ∃ γ : U V.J, V.ratEmbed γ = g := g.prop
    exact ⟨(γ : GL n E), by simp [← hγ, ratEmbed, U.map]⟩
  let f (g : V.Γ) : ratMatrices E n n := ⟨(V.toRatCoords g : GL n (𝔸 E)), h_mem g⟩
  have hf_cont : Continuous f := .subtype_mk ((continuous_const.matrix_mul
    (G.continuous_adeleMatrix.comp continuous_subtype_val)).matrix_mul continuous_const) h_mem
  exact .of_continuous_injective hf_cont (by simp [f, Injective, Units.val_inj])

end Space

end New

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.WittTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Witt's theorem over fields and over Ô; quasi-reflections, Eichler maps, frames

`J` is a hermitian matrix over a commutative ring with involution, with form
`h(u, v) = star u ⬝ᵥ J *ᵥ v`, and `New.U J` is the group of invertible `g` with `gᴴ * J * g = J`.
For invertible such `J`, Witt's theorem says that left invertible matrices with equal Gram matrices
differ by an element of `New.U J`. It is proved over a field with nontrivial involution using
quasi-reflections. Let `E` be a CM field that contains a primitive root of unity of order 5040
(`New.HasPrimitiveRoot5040 E`). Over its integral finite adeles `New.Ô E`, invertible hermitian
matrices have orthonormal bases, units fixed by conjugation are norms, and Witt's theorem is proved
for the standard hermitian form and primitive matrices, with an integral unitary matrix. For the
split form `T.splitGram` with `ϱ` hyperbolic planes and middle block `T`, the file then studies the
frame `f = (e₁, …, e_ϱ, z)` (`𝔰.besselFrame`, whose last entry `𝔰.besselFrame 𝔰.top` is `z`) and the
action of the unipotent group `New.Shape.Form.besselU` on it.

## Main definitions and results

* `New.quasiReflection`: the quasi-reflection along `v`, for a unit `σ` with `σ + star σ = h(v, v)`.
* `New.witt_of_quasiReflection_mem`: left invertible `X`, `Y` with the same Gram matrix satisfy
  `g * X = Y` for some `g` in any subgroup of `New.U J` that contains all quasi-reflections.
* `New.witt`: the same with `g` in `New.U J`.
* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.witt_Ô`: Witt's theorem for primitive `n × k` matrices over `Ô`.
* `New.exists_unitary_eq_eichlerMap`: for hermitian `J`, the Eichler map
  `v ↦ v + h(u, v) x - h(x, v) (u + ς x)` (`New.eichlerMap`) is an isometry if `x` is isotropic, `u`
  is orthogonal to `x` and `ς + star ς = h(u, u)`.

Notions from other files:
* `New.Shape`: the data `𝔰` of a number `ϱ` of hyperbolic planes and a finite index set `κ`. A
  `T : 𝔰.Form A` is a square matrix indexed by `κ` and one more index `z`.
* `New.Shape.Form.splitGram`: the Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero. Its unitary group is `T.G`.
* `New.Shape.Form.frameGram`: the (ϱ+1) × (ϱ+1) matrix of the products h(f_j, γ f_l) of the frame f
  with its image under γ, where h is the form `New.Shape.Form.splitGram T`.
* `New.frameMatrix`: the submatrix of γ on the rows and columns of the frame.
* `New.intGL`: for a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.Bruhat.FloorGroups` and
`Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

/-!
## Left invertible and primitive matrices, quasi-reflections

* `New.IsPrimitiveMatrix`: a matrix and some left inverse of it have entries in a subring.
-/

namespace New

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

/-- A matrix `X` over a field whose map `x ↦ X *ᵥ x` has trivial kernel has a left inverse. -/
lemma HasLeftInv.of_ker_le_bot (h_ker : X.mulVecLin.ker ≤ ⊥) : HasLeftInv X := by
  obtain ⟨g, hg⟩ := X.toLin'.exists_leftInverse_of_injective (le_bot_iff.1 h_ker)
  refine ⟨g.toMatrix', toLin'.injective ?_⟩
  rw [toLin'_mul, toLin'_toMatrix', hg, toLin'_one]

/-- A subspace `L` of `n → R` has a basis written as the columns of an `n × d` matrix `x`, where `d`
is the dimension of `L`: `x` has a left inverse and its column space is `L`. -/
lemma Filling.exists_hasLeftInv_colSpan_eq (L : Submodule R (n → R)) :
    ∃ x : Matrix n (Fin (Module.finrank R L)) R, HasLeftInv x ∧ colSpan x = L := by
  let e : (Fin (Module.finrank R L) → R) ≃ₗ[R] L := .ofFinrankEq _ _ (by simp)
  let f : (Fin (Module.finrank R L) → R) →ₗ[R] n → R := L.subtype ∘ₗ e.toLinearMap
  have h_lin : f.toMatrix'.mulVecLin = f := by rw [← toLin'_apply', toLin'_toMatrix']
  have h_ker : f.ker = ⊥ := by simp [f, LinearMap.ker_comp]
  have h_range : f.range = L := by simp [f]
  exact ⟨f.toMatrix', .of_ker_le_bot (by rw [h_lin, h_ker]), by rw [colSpan, h_lin, h_range]⟩

end Witt

end New

/-!
## Orthonormal bases and norms over Ô

Two consequences of `E` containing a primitive root of unity of order `7! = 5040`
(`New.HasPrimitiveRoot5040`), for the ring `New.Ô` of integral finite adeles of a CM field `E`. This
hypothesis is stronger than `E/E⁺` being unramified at the finite places. It is used through an
element `z` of `Ô E` with `z - star z` a unit (`New.exists_isUnit_sub_star_Ô`), which gives
orthonormal frames over the profinite ring `Ô E` (`New.exists_fixed_orthonormal_frame`).

* `New.exists_orthonormal_Ô`: a hermitian matrix invertible over `Ô` is `Ô`-congruent to `1`.
* `New.exists_unit_star_mul_self_eq`: a conjugation-invariant unit of `Ô` is a norm `star x * x`;
  this is the case of `1 × 1` matrices.
-/

/-!
## Witt's theorem over Ô

Witt's theorem for the standard hermitian form over the integral finite adeles `New.Ô E` of a CM
field `E`: primitive matrices with the same Gram matrix differ by an integral unitary matrix.

* `New.isPrimitiveMatrix_iff`: a square matrix is primitive over `O` iff it lies in `New.intGL n O`.

The proof finds an invertible `a` with `a * X = Y` and `aᴴ * Y = X`. It then makes `a` unitary with
an orthonormal frame of `aᴴ * a` (`New.exists_orthonormal_frame_Ô`).
-/

/-!
## The unipotent Bessel group acting on the frame

The basis indices `New.Shape.BesselIndex` are `e₁, …, e_ϱ`, then the middle indices (those of `κ`
and `z`), then `e*₁, …, e*_ϱ`.

* `New.eq_one_of_mem_besselU_of_fix`: an element of `New.Shape.Form.besselU` that fixes ϱ vectors
  whose coordinates at `e*₁, …, e*_ϱ` form the identity matrix is trivial.
-/

/-!
## Eichler isometries and leading minors of the frame matrix

Eichler maps in the unitary group `New.U J`, and the matrix `Z(γ) = T.frameGram γ` of the products
of the frame with its image under `γ`.

* `New.Filling.frameGram_inv`: `Z(γ⁻¹) = Z(γ)ᴴ` when the split form is hermitian and invertible.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.CongruenceLevels
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal levels and levels defined by reductions in the finite adelic unitary group

Let G_f = `New.Gf` be the finite adelic unitary group of the CM field E. Let Ô = `New.Ô` be the
integral finite adeles of E. Let K₀ = `New.stdLevel` be the elements of G_f lying in GL_n(Ô). This
file studies open subgroups (levels) of K₀ of two kinds. The first is the principal level of a
nonzero integer a of E. It consists of the g in K₀ with all entries of g - 1 in aÔ. The second is
the level `New.levelOf w H` of the elements whose reductions at a family of places w_i lie in a
subgroup H. If the places are finitely many, distinct, and none is conjugate to any w_j, then
reduction is onto the product. For a character χ of H, the vectors on which this level acts through
reduction and χ carry an action of the groups that normalise H and fix χ.

## Main definitions and results

* `New.exists_congruenceGL_subset`: every neighbourhood of `1` in `GL n` of the finite adeles
  contains a principal congruence subgroup of integer level. Here `New.Ô` is the ring of integral
  finite adeles, and `New.congruenceGL I id` is the group of matrices in `GL n` of it that are `1`
  modulo `I`.
* `New.principalLevel`, `New.isOpen_principalLevel`: the principal level of an integer a, open for
  a ≠ 0.
* `New.levelOf`: the k in K₀ whose reductions at a family of places w_i lie in a subgroup H of ∏
  GL_n(k_{w_i}); it is open for a finite family (`New.isOpen_levelOf`).
* `New.exists_reduceFamily_eq`, `New.relIndex_levelOf`: if the w_i are finitely many, distinct, and
  none is conjugate to a w_j, reduction is onto the product and the level has index [∏ GL_n : H].
* `New.relIndex_principalLevel_le`: the index of the principal level of `a ≠ 0` is at most
  `N(a) ^ (n ^ 2)`, where `N(a)` is the norm of `a`.
* `New.levelRep`: a group that normalises `H` and fixes `χ` acts on the vectors on which the level
  `New.levelOf w H` acts through reduction and `χ`.

Notions from other files:
* `New.Gf.atPlace`, `New.stdLevel.reduceAt`: The component at w of an element of G_f, and the
  reduction modulo w of an element of K₀. Elements of `trivialOn n P` have component 1 at each place
  in P.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.levelSpace`: The vectors v with π(k)v = χ(k)v for all k in the level.

## Relation to the literature

Known result: Congruence subgroups and level structures of adelic groups. Here levels are preimages
of subgroups of the reductions at a family of places, or principal levels of a global modulus, in
the unitary group of the identity form. Source: V. Platonov, A. Rapinchuk, Algebraic groups and
number theory, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93.
-/

noncomputable section

/-! ## Principal congruence subgroups in adelic GL_n -/

namespace New

/-!
## Reduction at places, principal levels and levels defined by reductions

`star w` is the complex conjugate place; `New.ofSplitPlace` puts a matrix of GL_n(E_w) into G_f at a
place w ≠ `star w`, with component 1 away from w and `star w`.
-/

section Levels

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Valued _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {w : FinPlace E} {a b : 𝓞 E}

/-! ### Reduction of GL_n and divisibility in the integral finite adeles -/

/-- For an integer a of E, a finite adele y lies in aÔ if and only if y lies in the ring Ô of
integral finite adeles and |y|_u ≤ |a|_u at every finite place u dividing a. -/
lemma mem_span_iff_valuation_le {y : 𝔸f E} :
    y ∈ Ô E ∙ (a : 𝔸f E) ↔ y ∈ Ô E ∧ ∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      a ∈ u.asIdeal → v (y u) ≤ u.intValuation a := by
  have h_a (u : FinPlace E) : v ((a : 𝔸f E) u) = u.intValuation a := v_algebraMap_eq_intValuation a
  -- Where `u` does not divide `a`, its valuation of `a` is `1` and the bound is integrality.
  have h_local (u : FinPlace E) : v (y u) ≤ u.intValuation a ↔
      v (y u) ≤ 1 ∧ (a ∈ u.asIdeal → v (y u) ≤ u.intValuation a) := by
    grind [u.intValuation_le_one a, u.intValuation_eq_one_iff]
  -- Membership in `aÔ` means `v (y u) ≤ v (a u)` at every place `u`. The arrow applies that
  -- rewriting before `simp` unfolds `Ô`.
  simpa [↓exists_eq_mul_iff_v_le, mem_Ô, ← forall_and, h_a] using forall_congr' h_local

/-! ### Principal levels -/

/-! ### Reduction of an element with given component -/

end Levels

/-! ### Levels cut out by reductions at a family of places -/

section LevelsAtPlaces

open _root_.Function _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.algebraMap

variable {n ι R S E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] {a : 𝓞 E}
  [IsCMField E]
variable {w : ι → FinPlace E} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))}

/-- The subgroup of G_f of elements of K₀ whose reductions modulo the places w_i form an element
of the subgroup H of ∏_i GL_n(k_{w_i}). -/
def levelOf (w : ι → FinPlace E) (H : Subgroup (∀ i : ι, GL n (ResField (w i)))) :
    Subgroup (Gf E n) :=
  (H.comap (reduceFamily w)).map (stdLevel E n).subtype

lemma levelOf_le_stdLevel : levelOf w H ≤ stdLevel E n := map_subtype_le _

/-- An element of G_f is in `levelOf w H` if and only if it lies in K₀ = `stdLevel E n` and its
family of reductions at the places w_i lies in H. -/
lemma mem_levelOf {g : Gf E n} :
    g ∈ levelOf w H ↔ ∃ h : g ∈ stdLevel E n, reduceFamily w ⟨g, h⟩ ∈ H := by
  simp [levelOf]

/-- The homomorphism from the level `New.levelOf` w H to H given by reduction modulo the places
w_i. -/
def levelOf.reduction (w : ι → FinPlace E) (H : Subgroup (∀ i : ι, GL n (ResField (w i)))) :
    levelOf w H →* H :=
  ((reduceFamily w).comp (inclusion levelOf_le_stdLevel)).codRestrict H fun g ↦
    (mem_levelOf.1 g.2).2

end LevelsAtPlaces

/-!
## Index bounds for principal levels and auxiliary facts on Ô and integers

* `New.relIndex_principalLevel_le`: the principal level of `a ≠ 0` has index at most
  `N(a) ^ (n ^ 2)` in K₀.
* `New.bijective_quot_Ô`, `New.card_Ô_quot_span`: `𝓞 / J ≃ Ô / I` when the ideal `I` of `Ô`
  contracts to `J` and `J` contains a nonzero integer. For `a ≠ 0`, `Ô / a Ô` has `N(a)` elements.
* Further lemmas on characters of nonarchimedean groups, on divisibility by an integer in `Ô` and
  on products of distinct places.
-/

section CongruenceLevel

open _root_.GRHReadable.Nat _root_.Nat _root_.Circle _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.stdLevel _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  {a b : 𝓞 E} {ι : Type*} [Fintype ι] {w : ι → FinPlace E}

/-- A continuous character χ : G → S¹ of a nonarchimedean topological group G is trivial on a
neighbourhood of 1. -/
lemma char_eventually_eq_one {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    (χ : G →* Circle) (hχ : Continuous χ) : ∀ᶠ k : G in nhds 1, χ k = 1 := by
  -- The preimage of the open arc of radius `π / 2` around `1` contains an open subgroup `K`, and
  -- only `1` has all its positive powers in that arc.
  obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (((isOpen_centeredArc (.pi / 2)).preimage hχ).mem_nhds ⟨0, by simp [Real.pi_pos]⟩)
  filter_upwards [K.mem_nhds_one] with k hk
  exact eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun m _ ↦ by simpa using hK (pow_mem hk m)

end CongruenceLevel

/-!
## Action on vectors of a level through lifts

* `New.liftResidue`: a chosen lift of an element of the product, supported at the `w i` and their
  conjugates.
* `New.apply_liftResidue_eq`: on vectors of level `levelOf w H` and character `χ` composed with
  reduction, all lifts act alike.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermiteForm
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermite forms over valuation pairs and integral matrices over valued fields

We reduce the columns and rows of matrices over a ring `A` by invertible matrices over a subring
`R`, under the hypothesis `New.IsValuationPair`. It says that any two elements `a, b` of `A` are
`R`-multiples of `a - e * (a - b)` for some idempotent `e` of `R`. It holds for a valuation domain
`A` with `R = ⊤`. For a field with a valuation into `ℤᵐ⁰`, we bound the entries of matrix products
and give a determinant test for integral invertible matrices.

## Main definitions and results

* `New.IsValuationPair.hermite`: Hermite form `y = U_ι * D` with `U ∈ GL_n(R)`, `D` block
  triangular.
* `New.IsValuationPair.exists_isPrimitiveMatrix_mul`: a matrix with a left inverse becomes primitive
  (`New.IsPrimitiveMatrix`) after multiplication by an invertible block triangular matrix.
* `New.IsValuationPair.exists_mul_clear_cols`: the transposed form, clearing the columns outside
  the image of `ι`.
* `New.mem_intGL_iff_det`: `g` lies in `New.intGL n 𝒪[F]` (the image of `GL n 𝒪[F]` in `GL n F`) iff
  its entries are integral and `v (det g) = 1`.

Notions from other files:
* `New.intGL n R`: the subgroup `GL_n(R)` of `GL_n(A)` of matrices that have their entries and
  those of their inverse in the subring `R`.
* `New.transvectionGL`: for distinct indices `i, j` and `a` in `A`, the element `1 + aE_{ij}` of
  `GL_n(A)`, with inverse `1 − aE_{ij}`.
* `New.IsPrimitiveMatrix R X`: `X` has entries in `R` and a left inverse with entries in `R`.

## Relation to the literature

The property `New.IsValuationPair` and the Smith normal form are in
`Lib.General.LinearAlgebra.IntegralLattices`.
-/

/-!
## Hermite forms over valuation pairs

`New.intGL` is `GL_n(R)` inside `GL_n(A)`; `wt` orders the columns, and an embedding `ι` picks the
pivot row of each column.
-/

section Hermite

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

variable [Fintype k]

/-- If (A, R) satisfies `New.IsValuationPair` (any u, v in A are R-multiples of u - e(u - v) for
some idempotent e of R) and the n × k matrix X over A has a left inverse, there is an invertible
b, block upper triangular for wt, such that X b has entries in R and a left inverse with entries
in R. -/
lemma IsValuationPair.exists_isPrimitiveMatrix_mul (hR : IsValuationPair R) [DecidableEq k]
    {X : Matrix n k A} (hX : HasLeftInv X) (wt : k → ℕ := 0) :
    ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  -- Take the Hermite form of `X` with a zero block below it: `X = U₁₂ * D` for an integral `U`.
  -- `D` is invertible because `X` has a left inverse, so `X * D⁻¹ = U₁₂`; the zero block makes
  -- the lower left block of `U⁻¹` a left inverse of `U₁₂`.
  obtain ⟨L, hL⟩ := hX
  obtain ⟨U, hU, D, hD, (h_form : X.fromRows 0 = U.val.submatrix id Sum.inr * D),
    (h_inv : U⁻¹.val.submatrix Sum.inr id * X.fromRows 0 = D)⟩ :=
    hR.hermite .inr (X.fromRows 0) wt
  obtain rfl : X = U.1.toBlocks₁₂ * D :=
    ext fun i j ↦ by simpa [toBlocks₁₂, mul_apply] using congrFun₂ h_form (.inl i) j
  obtain ⟨b, rfl⟩ : IsUnit D := .of_mul_eq_one_right (L * U.1.toBlocks₁₂) (by rwa [L.mul_assoc])
  obtain ⟨hU_int, hU_inv_int⟩ := mem_intGL.1 hU
  refine ⟨b⁻¹, by simpa using blockTriangular_inv_of_blockTriangular hD,
    by simp [IsIntMatrix, toBlocks₁₂, hU_int], U⁻¹.1.toBlocks₂₁, fun i j ↦ hU_inv_int _ _, ?_⟩
  -- of the product in `h_inv` only the lower left block of `U⁻¹` meets a non-zero row
  have h_left : U⁻¹.1.toBlocks₂₁ * (U.1.toBlocks₁₂ * b.1) = b.1 :=
    ext fun i j ↦ by simpa [toBlocks₂₁, mul_apply] using congrFun₂ h_inv i j
  rw [← Matrix.mul_assoc, h_left, Units.mul_inv]

end New

end Hermite

/-!
## Integral invertible matrices

A fact on matrices over a field `F` with a valuation `v` into `ℤᵐ⁰`, written multiplicatively
(`v x ≤ 1` on the integers `𝒪[F]`): a determinant test for membership in `GL_n(𝒪[F])`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.PartnerAlgebra
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rows and columns of integral matrices, primitive matrices and the law of partners

This file develops linear algebra over a subring `O` of a commutative ring `R`, for the local
computations with partner functions. The index set `n` is split by `e : b ⊕ a ≃ n`. For
`k ∈ GL n R`, `New.firstCols e k` is the matrix of the columns `b` of `k`, and
`New.invLastRows e k`, `New.invFirstRows e k` are the matrices of the rows `a` and `b` of `k⁻¹`.

## Main definitions and results

* `New.AreMatched`: two functions `Φ`, `Ψ` supported on the blocks `New.invLastRows e k` and
  `New.firstCols e k` of `k ∈ GL n O`, whose values differ by the factor `χ (det k)`.
* `New.IsPrimitiveMatrix.mul_iff`: for primitive `y`, the matrix `y * x` is primitive exactly if `x`
  is primitive.
* `New.exists_firstCols_eq_mul`: multiplying `firstCols e k` by an element of `GL b O` and
  `invLastRows e k` by an element of `GL a O` gives the blocks of another element of `GL n O`,
  whose determinant is computed.
* `New.IsValuationPair.exists_firstCols_iff`: if `New.IsValuationPair O` holds, the primitive
  matrices are the `firstCols e k` with `k` in `GL n O`.
* `New.AreMatched.lift_of_reduction`: partners over `R` lift along a surjective local homomorphism
  `O → R`; here `O` is a subring of another ring `F`.
* `New.AreMatched.left_mul`, `New.AreMatched.right_mul`: the transformation laws of two partner
  functions.

Notions from other files:
* `New.intGL n O`: the group `GL n O` as a subgroup of `GL n R`.
* `New.IsPrimitiveMatrix O y`: the matrix `y` and some left inverse of it have entries in `O`.
* `New.HasLeftInv X`: the matrix `X` has a left inverse over `R`.
* `New.liftIntegralFn π f`: the function that is `f` at the image under `π` of a matrix over `O`
  and zero at every other matrix.
* `New.IsValuationPair O`: for all `u`, `v` in `R` there is an idempotent `ε` in `O` such that `u`
  and `v` are `O`-multiples of `(1 - ε) u + ε v`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

/-! ## Invertibility detected after a local ring homomorphism -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Function

section Blocks

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-! ### Blocks of an invertible matrix and partners -/

/-- For `k` invertible and the indices split by `e : b ⊕ a ≃ n`, the rows of `k⁻¹` indexed by the
block `a`. -/
abbrev invLastRows : Matrix a n R := k⁻¹.val.submatrix (e ∘ Sum.inr) id

variable {O}

/-! ### Left inverses and primitive matrices -/

/-- For `k ∈ GL n R` and the indices split as `b ⊕ a`, the rows of `k⁻¹` indexed by `b`. -/
abbrev invFirstRows : Matrix b n R := k⁻¹.val.submatrix (e ∘ Sum.inl) id

omit [DecidableEq n] in
/-- Let `y` be primitive over `O`, that is, integral with an integral left inverse. Then `y * x` is
primitive if and only if `x` is. -/
lemma IsPrimitiveMatrix.mul_iff [DecidableEq a] [Fintype b] [DecidableEq b]
    {x : Matrix b a R} (hy_prim : IsPrimitiveMatrix O y) :
    IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x := by
  obtain ⟨hy, L, hL_int, hL⟩ := hy_prim
  refine ⟨fun ⟨hyx, M, hM_int, hM⟩ ↦ ?_, fun ⟨hx, M, hM_int, hM⟩ ↦ ?_⟩
  · -- `x = L * (y * x)` is integral, and `M * y` is a left inverse of `x`
    have hx : L * (y * x) = x := by rw [← L.mul_assoc, hL, Matrix.one_mul]
    exact ⟨by simpa only [hx] using hL_int.mul hyx, M * y, hM_int.mul hy, by rwa [M.mul_assoc]⟩
  · -- `M * L` is a left inverse of `y * x`
    exact ⟨hy.mul hx, M * L, hM_int.mul hL_int, by simp [← L.mul_assoc, hL, hM, Matrix.mul_assoc]⟩

/-- An invertible matrix is primitive over `O` if and only if it lies in `GL n O`. -/
lemma isPrimitiveMatrix_iff_mem_intGL : IsPrimitiveMatrix O k.val ↔ k ∈ intGL n O := by
  simp [isPrimitiveMatrix_iff, Units.val_inj]

/-! ### Columns of a matrix and rows of its inverse -/

end Blocks

/-! ### Lifting along a local homomorphism -/

section Lift

variable {R a b n : Type} [CommRing R] [Fintype n] [DecidableEq n] {F : Type} [CommRing F]
  {O : Subring F} {l m : Type} [Fintype l] [Fintype m]

/-- At a matrix `M` over the subring `O`, the lift `liftIntegralFn π f` takes the value of `f` at
the image of `M` under `π`. -/
lemma liftIntegralFn_map_coe (π : O →+* R) (f : Matrix l m R → ℂ) (M : Matrix l m O) :
    liftIntegralFn π f (M.map (↑)) = f (M.map π) :=
  dite_eq_left fun i j ↦ (M i j).property

/-- If the lift `liftIntegralFn π f` does not vanish at `S`, then `S` comes from a matrix `M` over
the subring `O`, and `f` does not vanish at the image of `M` under `π`. -/
lemma exists_map_coe_eq_of_liftIntegralFn_ne_zero {π : O →+* R} {f : Matrix l m R → ℂ}
    {S : Matrix l m F} (hS : liftIntegralFn π f S ≠ 0) :
    ∃ M : Matrix l m O, M.map (↑) = S ∧ f (M.map π) ≠ 0 := by
  have hS_int : ∀ (i : l) (j : m), S i j ∈ O := by_contra fun h_not ↦ hS (dite_eq_right h_not)
  exact ⟨of fun i j ↦ ⟨S i j, hS_int i j⟩, rfl, by rwa [← liftIntegralFn_map_coe π f]⟩

end Lift

/-! ### The laws of partners -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_neg _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_reindex _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

section CharacterExistence

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.QuotientGroup _root_.Unitary _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Circle _root_.CStarRing _root_.Function

namespace New

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

namespace AutChar

/-! ### Weight and tame part under the group operations -/

/-- Let `ψ` be a family of residue characters, trivial outside the finite set `S` of places. If
`f u = g u * ∏_w ψ_w(u mod w)` for all `u` with integral finite part, then `f u = g u` for `u` in
`New.integralU1 S`. -/
lemma eq_of_mem_integralU1 {f g : unitary (𝔸 E) → ℂ} (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (h_eq : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      f u = g u * ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩))
    (u : unitary (𝔸 E)) (hu : u ∈ integralU1 S) :
    f u = g u := by
  have h_int : (u : 𝔸 E).snd ∈ Ô E := snd_mem_Ô_of_mem_integralU1 hu
  -- Each factor `ψ_w(u mod w)` is 1: outside `S` as `ψ_w = 1`, on `S` as `u ≡ 1` modulo `w`.
  have h_tame : ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, h_int⟩) = 1 := by
    rw [finprod_tame_eq_prod_reduceU1 u hS h_int]
    refine Finset.prod_eq_one fun w hw ↦ ?_
    rw [val_reduceU1, reduceAt_eq_one_of_mem_integralU1 hu hw, map_one]
  rw [h_eq u h_int, h_tame, mul_one]

/-- If `μ` has weight `e` and tame part `ψ`, and `ν` has weight `e'` and tame part `ψ'`, then `μ ν`
has weight `e + e'` and tame part `ψ ψ'`. -/
lemma HasWeight.mul (h : μ.HasWeight e ψ) (h' : ν.HasWeight e' ψ') :
    (μ * ν).HasWeight (e + e') (ψ * ψ') := by
  have h_fin : ({w | ψ w ≠ 1} ∪ {w | ψ' w ≠ 1} : Set (FinPlace E)).Finite :=
    h.finite_ramification.union h'.finite_ramification
  refine ⟨h_fin.subset (by grind [Pi.mul_def]), fun u hu ↦ ?_⟩
  -- Write all three tame products over the finite set `T` where `ψ` or `ψ'` is nontrivial.
  set T : Finset (FinPlace E) := h_fin.toFinset
  have hψ : ∀ w : FinPlace E, w ∉ T → ψ w = 1 := by simp +contextual [T]
  have hψ' : ∀ w : FinPlace E, w ∉ T → ψ' w = 1 := by simp +contextual [T]
  have hψψ' : ∀ w : FinPlace E, w ∉ T → (ψ * ψ') w = 1 := by simp +contextual [hψ, hψ']
  have h_ne (v : InfinitePlace E) : (u : 𝔸 E).fst v ≠ 0 := by simp [← norm_ne_zero_iff]
  have h_μν : ((μ * ν).val u : ℂ) = μ.val u * ν.val u := rfl
  -- Both products of the weight `e + e'` and of the tame part `ψ ψ'` split into two.
  have h_arch : ∏ v, (u : 𝔸 E).fst v ^ (e + e') v =
      (∏ v, (u : 𝔸 E).fst v ^ e v) * ∏ v, (u : 𝔸 E).fst v ^ e' v := by
    simp [zpow_add₀ (h_ne _), Finset.prod_mul_distrib]
  have h_tame (r : ∀ w : FinPlace E, ResField w) :
      ∏ w ∈ T, (ψ * ψ') w (r w) = (∏ w ∈ T, ψ w (r w)) * ∏ w ∈ T, ψ' w (r w) := by
    simp only [Pi.mul_apply, MulChar.mul_apply, Finset.prod_mul_distrib]
  rw [h_μν, h.apply_eq u hu, h'.apply_eq u hu, finprod_tame_eq_prod_reduceU1 u hψ hu,
    finprod_tame_eq_prod_reduceU1 u hψ' hu, finprod_tame_eq_prod_reduceU1 u hψψ' hu, h_arch,
    h_tame fun w ↦ reduceU1 w ⟨u, mem_integralU1_empty_of_snd_mem_Ô hu⟩]
  ring

/-- The `n`-th power of a character has `n` times the weight and the `n`-th power of the tame
part. -/
lemma HasWeight.zpow (h : μ.HasWeight e ψ) (n : ℤ) : (μ ^ n).HasWeight (n • e) (ψ ^ n) := by
  induction n with
  | zero => simpa using HasWeight.one
  | succ k ih => simpa [zpow_add_one, add_smul] using ih.mul h
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg]
    exact ih.mul (HasWeight.inv (h := h))

/-! ### Existence and finiteness -/

/-- Let ψ be trivial off a finite set S. A homomorphism χ : U(1)(𝔸) → ℂ, trivial on rational
points and equal to ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) on integral u, is a continuous unitary
character of weight e and tame part ψ. -/
lemma exists_hasWeight (χ : unitary (𝔸 E) →* ℂ) (h_rat : rationalU1 ≤ χ.ker)
    (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (hχ : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      χ u = (∏ v : InfinitePlace E, (u : 𝔸 E).fst v ^ e v) *
          ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩)) :
    ∃ μ : AutChar E, HasWeight μ e ψ ∧ ∀ u : unitary (𝔸 E), μ.val u = χ u := by
  -- On the open subgroup `integralU1 S` the tame part is trivial and χ is the archimedean monomial.
  have h_arch : ∀ u ∈ integralU1 S, χ u = ∏ v, (u : 𝔸 E).fst v ^ e v :=
    eq_of_mem_integralU1 hS hχ
  -- So |χ| = 1 on `integralU1 S` as on `rationalU1`: |χ| factors through the finite class group,
  -- and a nonnegative real of finite order is 1.
  have h_ker : rationalU1 ⊔ integralU1 S ≤ (normHom.toMonoidHom.comp χ).ker :=
    sup_le (fun u hu ↦ by simp [MonoidHom.mem_ker.mp (h_rat hu)])
      (fun u hu ↦ by simp [h_arch u hu])
  have h_norm (u : unitary (𝔸 E)) : ‖χ u‖ = 1 := by
    have h_order : IsOfFinOrder ‖χ u‖ :=
      (lift (rationalU1 ⊔ integralU1 S) (normHom.toMonoidHom.comp χ) h_ker).isOfFinOrder
        (isOfFinOrder_of_finite (u : AdelicU1ClassGroup S))
    exact h_order.eq_one (norm_nonneg _)
  -- χ agrees with the monomial near 1, so it is continuous at 1, hence everywhere.
  have h_cont : Continuous χ := by
    have h_near : χ =ᶠ[nhds 1] fun u ↦ ∏ v, (u : 𝔸 E).fst v ^ e v :=
      .mono ((isOpen_integralU1 S).mem_nhds (one_mem _)) h_arch
    have h_monomial : ContinuousAt (fun u : unitary (𝔸 E) ↦ ∏ v, (u : 𝔸 E).fst v ^ e v) 1 := by
      fun_prop (disch := simp)
    exact continuous_of_continuousAt_one χ (h_monomial.congr h_near.symm)
  let χ' : unitary (𝔸 E) →ₜ* Circle :=
    ⟨χ.codRestrict _ fun u ↦ mem_sphere_zero_iff_norm.mpr (h_norm u), h_cont.subtype_mk _⟩
  have h_trivial : χ' ∈ charsTrivialOnPrincipal E (unitary (𝔸 E)) Subtype.val :=
    fun u hu ↦ ext (h_rat hu)
  have h_finite : {w : FinPlace E | ψ w ≠ 1}.Finite :=
    S.finite_toSet.subset fun w hw ↦ by_contra fun h_notMem ↦ hw (hS w h_notMem)
  exact ⟨⟨χ', h_trivial⟩, ⟨h_finite, hχ⟩, fun _ ↦ rfl⟩

/-- Let ψ be trivial off a finite set S. If ∏_v Φ_v(u)^{e(v)} · ∏_{w∈S} ψ_w(u mod w) = 1 for every
integer u of E with uū = 1 (Φ_v the embedding of E chosen at v), then some character of U(1)(𝔸),
trivial on rational points, has weight e and tame part ψ. -/
lemma exists_hasWeight_of_prod_eq_one (hS : ∀ w : FinPlace E, w ∉ S → ψ w = 1)
    (h_one : ∀ (u : unitary E) (hu : algebraMap E (𝔸f E) u ∈ Ô E),
      (∏ v : InfinitePlace E, Φ v (u : E) ^ e v) *
        ∏ w ∈ S, ψ w (reduceAt w ⟨algebraMap E (𝔸f E) u, hu⟩) = 1) :
    ∃ μ : AutChar E, HasWeight μ e ψ := by
  -- The formula defines a character θ of the points with integral finite part.
  let θ : integralU1 (∅ : Finset (FinPlace E)) →* ℂ :=
    { toFun u := (∏ v, ((u : unitary (𝔸 E)) : 𝔸 E).fst v ^ e v) * ∏ w ∈ S, ψ w (reduceU1 w u)
      map_one' := by simp
      map_mul' := by simp [mul_zpow, Finset.prod_mul_distrib, field] }
  -- By `h_one` it kills the rational integral points, so it extends to a character χ of U(1)(𝔸)
  -- that kills all rational points.
  have h_θ_rat : ∀ u : integralU1 (∅ : Finset (FinPlace E)),
      (u : unitary (𝔸 E)) ∈ rationalU1 → θ.toHomUnits u = 1 := by
    rintro ⟨⟨x, hx_unitary⟩, hx_int⟩ hx_rat
    obtain ⟨y, rfl⟩ := exists_unitary_of_mem_rationalU1 hx_rat
    exact ext (h_one y (snd_mem_Ô_of_mem_integralU1 hx_int))
  obtain ⟨χ, h_rat, hχ⟩ : ∃ χ : unitary (𝔸 E) →* ℂˣ, rationalU1 ≤ χ.ker ∧
      ∀ u : integralU1 (∅ : Finset (FinPlace E)), χ u = θ.toHomUnits u :=
    exists_monoidHom_extend (integralU1 ∅).subtype θ.toHomUnits rationalU1 h_θ_rat
  have h_rat_ℂ : rationalU1 ≤ ((coeHom ℂ).comp χ).ker :=
    fun u hu ↦ by simp [MonoidHom.mem_ker.mp (h_rat hu)]
  have h_formula : ∀ (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).snd ∈ Ô E),
      (coeHom ℂ).comp χ u = (∏ v : InfinitePlace E, (u : 𝔸 E).fst v ^ e v) *
        ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(u : 𝔸 E).snd, hu⟩) := fun u hu ↦ by
    rw [finprod_tame_eq_prod_reduceU1 u hS hu]
    -- At `u`, `χ` is `θ`, which is the formula.
    exact congrArg Units.val (hχ ⟨u, mem_integralU1_empty_of_snd_mem_Ô hu⟩)
  obtain ⟨μ, hμ, -⟩ := exists_hasWeight (e := e) ((coeHom ℂ).comp χ) h_rat_ℂ hS h_formula
  exact ⟨μ, hμ⟩

/-- For a finite set S of finite places, the group of pairs (μ, ψ): μ a character of U(1)(𝔸) of
weight 0 with tame part ψ, and ψ trivial outside S. -/
noncomputable def tameChars (S : Finset (FinPlace E)) :
    Subgroup (AutChar E × ∀ w : FinPlace E, MulChar (ResField w) ℂ) :=
  ofDiv {μ : AutChar E × ((w : FinPlace E) → MulChar (ResField w) ℂ) |
    HasWeight μ.1 0 μ.2 ∧ ∀ w ∉ S, μ.2 w = 1} ⟨1, HasWeight.one, by simp⟩
    fun _ ⟨hμ, _⟩ _ ⟨hν, _⟩ ↦ ⟨(hμ.mul hν.inv :), by simp_all⟩

/-- Let `μ` have weight `e` and tame part `ψ`, and let `u` in `U(1)(𝔸)` have archimedean part 1.
There are `n > 0` and `γ` in `E` with `γ γ̄ = 1` such that (a) `uⁿ γ` is a unit at every finite
place, and (b) `μ(u)ⁿ = ∏_v Φ_v(γ)^{e v}`, with `Φ` the CM type. -/
lemma HasWeight.exists_pow_eq_prod (h : μ.HasWeight e ψ) (hu : (u : 𝔸 E).fst = 1) :
    ∃ n : ℕ, n > 0 ∧ ∃ γ : unitary E,
      -- (a)
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        Valued.v (((u : 𝔸 E).snd ^ n * ((γ : E) : 𝔸f E)) w) = 1) ∧
      -- (b)
      (μ.val u : ℂ) ^ n = ∏ v : InfinitePlace E, Φ v (γ : E) ^ e v := by
  -- Let n be the order of the class group of the level `T` of ψ; then uⁿ = g z with g rational
  -- and z integral and 1 modulo `T`. Take γ = g⁻¹, so that z = uⁿγ.
  set T : Finset (FinPlace E) := h.finite_ramification.toFinset
  let H : Subgroup (unitary (𝔸 E)) := rationalU1 ⊔ integralU1 T
  obtain ⟨g, hg, z, hz, hgz⟩ : ∃ g ∈ rationalU1, ∃ z ∈ integralU1 T, g * z = u ^ H.index :=
    mem_sup.mp (pow_index_mem H u)
  obtain ⟨γ, hγ⟩ := exists_unitary_of_mem_rationalU1 (inv_mem hg)
  have hz_eq : z = g⁻¹ * u ^ H.index := eq_inv_mul_of_mul_eq hgz
  refine ⟨H.index, Nat.pos_of_ne_zero index_ne_zero_of_finite, γ, fun w ↦ ?_, ?_⟩
  · -- z is integral with nonzero reduction at w.
    have hz_int : (z : 𝔸 E).snd ∈ Ô E := snd_mem_Ô_of_mem_integralU1 hz
    have h_val : Valued.v ((z : 𝔸 E).snd w) = 1 := (mem_Ô.mp hz_int w).eq_of_not_lt fun h_lt ↦
      (isUnit_reduceAt_unitary z hz_int w).ne_zero (reduceAt_eq_zero.mpr h_lt)
    have hz_snd : (z : 𝔸 E).snd = (u : 𝔸 E).snd ^ H.index * ((γ : E) : 𝔸f E) := by
      simp [hz_eq, ← hγ, mul_comm]
    rwa [hz_snd] at h_val
  · -- μ(z) is the archimedean monomial, μ(g) = 1, and z and γ have the same archimedean part.
    have h_arch : (μ.val z : ℂ) = ∏ v, (z : 𝔸 E).fst v ^ e v :=
      eq_of_mem_integralU1 (fun w hw ↦ by simpa [T] using hw) h.apply_eq z hz
    have hμ_g : μ.val g = 1 := μ.property _ hg
    have hμ_z : (μ.val z : ℂ) = (μ.val u : ℂ) ^ H.index := by simp [hz_eq, hμ_g]
    have hz_fst (v : InfinitePlace E) : (z : 𝔸 E).fst v = Φ v (γ : E) := by
      simp [hz_eq, ← hγ, hu]
    simp only [← hμ_z, h_arch, hz_fst]

end AutChar

end New

end CharacterExistence

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.LocalFactors
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.SplittingChar end GRHReadable.New.SplittingChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Idelic generators of ideals, semilocal fields and tame local characters

The file collects local and idelic facts about number fields. For a CM field `E` it computes values
of the splitting character `υ`, and with `New.HasPrimitiveRoot5040 E` it shows that `New.Ô E` in the
finite adeles forms an adelic pair. It defines Schwartz–Bruhat functions, semilocal fields and tame
local characters, and shows that a finite product of completions is a semilocal field. An auxiliary
fact gives the valuation of natural numbers prime to one of valuation less than 1.

## Main definitions and results

* `New.exists_reduction_and_idele_generator`: a nonzero ideal `I` of `𝓞 E` has an idelic generator
  `t` in the integral finite adeles `New.Ô`, and `Ô / t Ô = 𝓞 / I`.
* `New.upsilon_toAdele`: the splitting character `υ` (`New.SplittingChar`) is trivial on the
  principal ideles.
* `New.upsilon_eq_prod_mul_of_v_eq`, `New.upsilon_eq_atUniformizer_zpow`,
  `New.upsilon_atUniformizer_mul_star`: values of `υ`, which is unramified at all finite places,
  computed from the valuations of the finite part and the values at the chosen uniformisers.
* `New.schwartzBruhat`: locally constant, compactly supported complex functions that vanish outside
  a set. `New.schwartzBruhat.comp`, `New.schwartzBruhat.isLocallyConstant_curry` and
  `New.integral_mem_of_isLocallyConstant` are tools for substituting and averaging.
* `New.SemilocalField`: conditions on a topological ring `F` that a finite product of
  non-archimedean local fields meets, with ring of integers `O` and uniformiser `ϖ`.
* `New.invOnUnits`, `New.TameLocalChar`: `χ⁻¹` cut off to the units of `O`, and the data showing
  that it comes from a primitive character (`New.Exchange.IsPrimitiveMulChar`) of the finite ring
  `O / ϖ`.

Notions from other files:
* `New.IsAdelic`: The properties of the pair Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is open, compact and
  stable under conjugation, locally a valuation ring, contains a skew element i with −i·i = 1 and an
  element of trace 1, and −1 is a norm from R.
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.SplittingChar`: a unitary Hecke character `υ` of `E` that complex conjugation inverts and
  whose value at an idele `x` with unit finite part is `∏ x_τ / |x_τ|` over the infinite places
  `τ`; `υ.atUniformizer w` is its value at the chosen uniformiser at the finite place `w`.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` and `Lib.Weil.TameGaussSum` for sources.
-/

noncomputable section

/-!
## Idelic generators and the splitting character

An adele `x` is a pair: `x.1` the infinite and `x.2` the finite components. The valuation `v` is
multiplicative, with value `exp (-1)` at a uniformiser.
-/

namespace New

open _root_.GRHReadable.New.SplittingChar _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.IsDedekindDomain _root_.Ideal.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.WithZero _root_.Valued _root_.RingEquiv _root_.IsDedekindDomain.HeightOneSpectrum.RingEquiv

variable {E : Type*} [Field E] [CMType E] [SplittingChar E]

/-- Let `υ` be the splitting character and let the idele `x`, with infinite components `x.val.1`
and finite components `x.val.2`, be a unit at all finite places other than `w`. Then `υ x` is
`∏ x_τ / |x_τ|` over the infinite places `τ`, times the value `υ.atUniformizer w` of `υ` at the
uniformiser at `w` to the power `ord_w x` (which is `-log (v (x.val.2 w))`). -/
lemma upsilon_eq_atUniformizer_zpow (w : FinPlace E) {x : (𝔸 E)ˣ}
    (h_unit : ∀ u : FinPlace E, u ≠ w → v (x.val.2 u) = 1) :
    υ.val x = (∏ τ : InfinitePlace E, x.val.1 τ / ‖x.val.1 τ‖) *
      υ.atUniformizer w ^ (-log (v (x.val.2 w))) := by
  -- Apply `upsilon_eq_prod_mul_of_v_eq` to the power of the uniformiser at `w` that has the
  -- valuation of `x` there.
  let xw : (LocField w)ˣ := ideleAt w (x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)))
  let k : ℤ := log (v xw.val)
  let y : (𝔸f E)ˣ := locIdele w ((uniformizer w)⁻¹ ^ k)
  have h_val (u : FinPlace E) : v (x.val.2 u) = v (y.val u) := by
    obtain rfl | hu := eq_or_ne u w
    · change v xw.val = v (y.val u)
      simp [y, k, -map_inv, -map_zpow]
    · simp [y, h_unit u hu, hu, -map_inv, -map_zpow]
  simpa [k, y, xw] using! upsilon_eq_prod_mul_of_v_eq y h_val

end New

/-! ## Natural numbers of valuation one -/

/-!
## The integral finite adeles as an adelic pair

The instance `New.isAdelic_Ô` lets the local results, proved for an abstract pair `R ⊆ A` with
`New.IsAdelic R`, be applied to the integral finite adeles `New.Ô E` of a CM field `E` with
`New.HasPrimitiveRoot5040 E`.
-/

/-- The integral finite adeles of a CM field `E` with `HasPrimitiveRoot5040 E` have the properties
collected in `IsAdelic`. -/
instance New.isAdelic_Ô {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
    [HasPrimitiveRoot5040 E] : IsAdelic (Ô E) where
  isOpen_isCompact := ⟨isOpen_Ô, isCompact_Ô⟩
  isValuationPair := isValuationPair_Ô
  exists_skew_unit := by
    -- the integers `i` and `τ` of `E` keep their relations in the finite adeles
    obtain ⟨i, τ, hi_sq, hi_star, hτ, -⟩ :=
      HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
    refine ⟨algebraMap E (𝔸f E) i, coe_mem_Ô i, algebraMap E (𝔸f E) τ, coe_mem_Ô τ, ?_⟩
    simp only [neg_mul, star_algebraMap_finAdele]
    norm_cast
    exact ⟨by rw [hi_sq, neg_neg], hi_star, hτ⟩
  exists_norm_neg_one := ⟨_, by simp, star_normNegOne_mul_self⟩

/-!
## Schwartz–Bruhat spaces, semilocal fields and tame characters

Schwartz–Bruhat functions on topological spaces, then semilocal fields `F` (rings that behave like
finite products of non-archimedean local fields) and tame characters of them.
-/

section LocalDefs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

namespace New

/-! ### Locally constant functions with compact support -/

/-! ### Semilocal fields and their characters -/

open _root_.GRHReadable.New.SemilocalField

attribute [instance] TameLocalChar.commRing

end New

end LocalDefs

/-!
## Finite products of completions

For a finite set `P` of finite places of a number field `E`, the product `New.LocProd` of the
completions `New.LocField` at `P` satisfies the conditions `New.SemilocalField`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.WeakApproximation
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Closed matrix embedding of adelic unitary groups, discrete rational points, weak approximation

This file concerns the adelic unitary group `New.G E s = G_∞ × G_f` over a CM field `E` (hypothesis
`IsCMField E`; the discreteness instance and the `New.Space` results assume `CMType E` instead,
which makes `E` a CM field), together with the rational points of a hermitian space `V` with signs
`s`. When all signs are `1`, the finite parts of the rational points form a discrete subgroup of
`G_f`.

## Main definitions and results

* `New.G.isClosedEmbedding_adeleMatrix`: sending `g` to its adelic matrix is a closed embedding.
  Hence a map into the group is continuous when its matrix is (`New.G.continuous_iff`), and elements
  with the same matrix are equal (`New.G.ext_adeleMatrix`).
* An instance: for a space `W` whose signs are all `1`, the group `New.Space.Γf` of finite parts of
  the rational points is discrete in `G_f`.
* `New.Space.cayleyMap`: a map from all rational matrices to the rational points, through the Cayley
  transform of a rational skew matrix.
* `New.Space.eventually_tendsto_cayleyMap`: for all but finitely many parameters `c`, the image of
  `A` under this map tends to `g` at a given place as `A + e • B` (`A` rational, `B` adelic) tends
  to `V.toRatCoords g`, if the place kills the adeles `e` and `star e`.
* `New.Space.weak_approximation`: weak approximation. The consequence that a rational translate of a
  finite adelic point is integral above a prime is `New.exists_mul_mem_integralAbove`, in
  `Lib.Adelic.AutomorphicForms.PAdicGauge`.

Notions from other files:
* `New.G E s`: the adelic unitary group for the signs `s`; `New.G.adeleMatrix g` is the `n × n`
  matrix over the adeles of its element `g`.
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
* `New.Space.ratEmbed`, `New.Space.embFin`: `γ ↦ x⁻¹ γ x` from the rational unitary group of `J` to
  `G`, and its finite part; their images are `New.Space.Γ` and `New.Space.Γf`.
* `New.Space.toRatCoords`: `g ↦ x g x⁻¹` from `G` to the adelic unitary group of `J`.

## Relation to the literature

Known result: weak approximation for unitary groups. Source: V. Platonov, A. Rapinchuk, Algebraic
Groups and Number Theory, 1994, ch. 7. Here a hermitian space comes with an adelic frame to a fixed
diagonal form, and this form is the identity at all finite places, so every space of one signature
shares one adelic group.
-/

/-! ## Closed embedding into matrices and discreteness of rational points -/

namespace New

open _root_.NumberField _root_.Topology _root_.GRHReadable.New.U

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- For a space `W` whose signs are all `1`, the finite parts of the rational points form a
discrete subgroup `W.Γf` of `G_f`. -/
instance instDiscreteTopologySubtypeGfMemSubgroupΓf {E : Type*} [Field E] [CMType E] (W : Space E n 1) : DiscreteTopology W.Γf := by
  -- The rational points are discrete in `G E 1`, so a compact set holds only finitely many.
  have h_emb : Filter.Tendsto W.ratEmbed .cofinite (.cocompact (G E 1)) :=
    W.ratEmbed.tendsto_coe_cofinite_of_isDiscrete W.ratEmbed_injective ⟨W.discreteTopology_Gamma⟩
  -- All signs are `1`, so the infinite part of `G E 1` is compact and can be dropped.
  have h_fin : Filter.Tendsto (fun γ : U W.J ↦ (W.ratEmbed γ).2) .cofinite
    (.cocompact (Gf E n)) := by
    simpa [← Filter.coprod_cocompact, Function.comp_def] using h_emb
  -- `W.Γf` is the range of `W.embFin γ = (W.ratEmbed γ).2`.
  refine continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
    (.mono_left ?_ (Set.rangeFactorization_surjective (f := W.embFin)).le_map_cofinite)
  exact h_fin

end New

/-!
## Weak approximation at infinity and finitely many finite places

Let `x` be the point of `V`. Then `V.toRatCoords g = x g x⁻¹` and `V.ratEmbed γ = x⁻¹ γ x`
translate between `New.G` and the unitary group of `V.J`.

The idea: let `γ = V.toRatCoords g` and take a rational `c` with `star c * c = 1` and `1 + c γ`
invertible at the given places. The Cayley transform of `c γ` is skew for `V.J`, rational skew
matrices `u` approach it, and the rational isometries `c⁻¹ (1 - u) (1 + u)⁻¹` approach `γ`; so
their images under `V.ratEmbed` approach `g`. The matrices `u` come from rational matrices that
approach `γ` (`New.Exchange.denseRange_rat_matrix_add`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.RationalPoints
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points and vectors of spaces under sums, moves and block embeddings

Elementary facts on adelic unitary groups and hermitian spaces.

* `New.U.mem_range_sum_left`, `New.U.mem_range_sum_right`: which unitary matrices for a block
  diagonal form come from one block.
* `New.Space.mem_Gamma_iff_range`: `g` is a rational point iff `x g x⁻¹` has rational entries.
* `New.Space.witt`: Witt's theorem for the form of a space.
* `New.Space.stdForm_vecAtPoint`: in the coordinates of the point, the form `J` becomes
  `New.stdForm`.

A space `V` (`New.Space`) is a rational matrix `J` with an adelic point `x` such that `xᴴ J x` is
the standard form of signs `s`; `New.G E s` is the adelic unitary group of that form. Rational
unitary matrices and rational vectors are read in these coordinates by `V.ratEmbed γ = x⁻¹ γ x`,
with image `V.Γ`, and `V.vecAtPoint y = x⁻¹ y`.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `g.adeleMatrix` is the adelic matrix of `g`.
* `New.Space.sum`, `New.Space.reindex`, `New.Space.move`: the block diagonal sum of two spaces, the
  relabelling of the indices, and the space `(J, x a)` for `a` in G.
* `New.signedSpace`: the standard space with matrix diag(s), defined when E has a primitive 5040th
  root of unity (`New.HasPrimitiveRoot5040`).

## Relation to the literature

Witt's extension theorem for hermitian forms is classical; `New.Space.witt` is its matrix form
`New.witt` applied to the matrix of a space.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### Block embeddings and continuity -/

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

/-! ### Rational points and vectors of a space -/

attribute [local simp] _root_.GRHReadable.New.Space.mem_Gamma_iff_range
/-- A rational unitary matrix `γ` acts in the coordinates of the point as it does on rational
vectors. -/
lemma ratEmbed_mulVec_vecAtPoint (γ : U V.J) (y : n → E) :
    (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y = V.vecAtPoint (γ *ᵥ y) := by
  simp [adeleMatrix_ratEmbed, vecAtPoint, Function.comp_def, RingHom.map_mulVec]

/-! ### Sums, relabelling and moves -/

end Space

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

section WeierstrassP

open _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.GRHReadable.Set _root_.Set _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.New.IsAppellHumbert

/-- The second derivative of the Weierstrass function ℘ of L: for z outside the lattice,
℘′′(z) = 6℘(z)² − g₂/2. -/
lemma New.deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have h_open : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  -- Differentiate `℘' ^ 2 = 4 ℘ ^ 3 - g₂ ℘ - g₃`; where `℘'` is not zero, divide by `2 ℘'`.
  have h_first (w : ℂ) (hw : w ∉ L.lattice) :
      2 * ℘'[L] w * deriv ℘'[L] w = 4 * (3 * ℘[L] w ^ 2 * ℘'[L] w) - L.g₂ * ℘'[L] w := by
    simpa (disch := fun_prop) using EqOn.deriv L.derivWeierstrassP_sq h_open hw
  rcases ne_or_eq (℘'[L] z) 0 with h_ne | h_zero
  · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h_ne)
    linear_combination h_first z hz
  -- At a zero of `℘'`, differentiate once more; only the terms free of `℘'` remain.
  have h_second : 2 * deriv ℘'[L] z * deriv ℘'[L] z =
      4 * (3 * ℘[L] z ^ 2 * deriv ℘'[L] z) - L.g₂ * deriv ℘'[L] z := by
    simpa (disch := fun_prop) [h_zero] using EqOn.deriv h_first h_open hz
  -- There `℘''` is not zero: `2 z` is a lattice point, a simple zero of `σ`, and the derivative of
  -- the duplication formula reads `2 σ' (2 z) = -℘'' z σ z ^ 4`.
  have h_simple : deriv L.σ (2 * z) ≠ 0 :=
    deriv_sigma_ne_zero (by simpa [two_mul] using (derivWeierstrassP_eq_zero_iff L hz).1 h_zero)
  have h_sigma : 2 * deriv L.σ (2 * z) = -(deriv ℘'[L] z * L.σ z ^ 4) := by
    simpa (disch := fun_prop) [deriv_comp_mul_left, h_zero] using
      EqOn.deriv (fun w hw ↦ sigma_two_mul L hw) h_open hz
  apply mul_left_cancel₀ (fun h_eq ↦ h_simple (by simpa [h_eq] using h_sigma) : deriv ℘'[L] z ≠ 0)
  linear_combination h_second / 2

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Transference, first minima and short bases of lattices of hermitian spaces

Minkowski's bound and weak transference in a Euclidean space `E` of dimension `m` give short vectors
and a covering radius for a subgroup `Λ` whose dual has no nonzero vectors shorter than `ρ > 0`. For
a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`, and
a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.weak_transference`: if `m ≥ 1`, `Λ` has a nonzero vector shorter than `2 m / ρ`.
* `New.weak_transference_covering_radius`: every vector is within `m ^ 2 / ρ` of `Λ`.
* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

## Relation to the literature

Known result: Transference theorem for the covering radius of a lattice against its dual's first
minimum. The constant here is m squared in dimension m, where the sharp forms have a constant linear
in m. The result holds for any subgroup of a Euclidean space whose dual has no short nonzero vector,
and is proved by projecting along a short vector. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev
bases and successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990); sharp
forms in Banaszczyk, Math. Ann. 296 (1993), and Miller-Stephens-Davidowitz, Kissing numbers and
transference theorems from generalized tail bounds, SIAM J. Discrete Math. 33 (2019).

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

section Transference

open _root_.Module _root_.Submodule _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.LinearMap.BilinForm _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski's bound. If the nonzero vectors of the lattice spanned by a basis `b` of a Euclidean
space of dimension `m ≥ 1` have length at least `ρ > 0`, then its covolume `|det b|`, in the
coordinates of an orthonormal basis `o`, is at least `(ρ / √m) ^ m`. -/
lemma minkowski_pow_le_abs_det [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    {o : OrthonormalBasis (Fin m) ℝ E} {b : Basis (Fin m) ℝ E}
    (h_long : ∀ y ∈ span ℤ (Set.range b), y ≠ 0 → ρ ≤ ‖y‖) :
    (ρ / √m) ^ m ≤ |det (of fun i : Fin m ↦ o.repr (b i))| := by
  -- In the coordinates of `o`, the open cube of half-side `ρ / √m` (a ball for the sup norm) has no
  -- nonzero lattice point.
  let c : Basis (Fin m) ℝ (Fin m → ℝ) := b.map o.toBasis.equivFun
  have sup_norm_ge (x : E) (hx : x ∈ span ℤ (Set.range b)) (hx_ne : x ≠ 0) :
      ρ / √m ≤ ‖(o.repr x).ofLp‖ := by
    grw [h_long x hx hx_ne, ← o.repr.norm_map, PiLp.norm_eq_of_L2, norm_le_pi_norm]
    simp [field]
  have no_point : ¬∃ x : (span ℤ (Set.range c)).toAddSubgroup,
      x ≠ 0 ∧ (x : Fin m → ℝ) ∈ Metric.ball 0 (ρ / √m) := by
    simpa [c, ← ZSpan.map] using fun x hx_ne hx ↦ sup_norm_ge x hx hx_ne
  -- So by Minkowski's theorem its volume `(2 * ρ / √m) ^ m` is at most `2 ^ m` times the covolume.
  have : Countable (span ℤ (Set.range c)).toAddSubgroup := countable_of_Lindelof_of_discrete
  have vol_le : volume (Metric.ball (0 : Fin m → ℝ) (ρ / √m)) ≤
      volume (ZSpan.fundamentalDomain c) * 2 ^ finrank ℝ (Fin m → ℝ) :=
    not_lt.1 fun h_lt ↦ no_point <| exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' c volume) (by simp) (convex_ball 0 _) h_lt
  have vol_cube : volume (Metric.ball (0 : Fin m → ℝ) (ρ / √m)) =
      ENNReal.ofReal ((ρ / √m) ^ m) * 2 ^ m := by
    simp [Real.volume_pi_ball, hρ, hm, mul_pow, mul_comm]
  have covolume : volume (ZSpan.fundamentalDomain c) =
      ENNReal.ofReal |det (of fun i : Fin m ↦ o.repr (b i))| :=
    ZSpan.volume_fundamentalDomain c
  simpa [vol_cube, covolume, ENNReal.mul_le_mul_iff_left] using vol_le

/-- A subgroup `Λ` of a Euclidean space spans the space if the nonzero vectors of its dual (the `y`
with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least `ρ > 0`. -/
lemma span_eq_top_of_le_norm_dual (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) :
    span ℝ (Λ : Set E) = ⊤ := by
  -- The orthogonal complement lies in the dual, so it is discrete; being connected, it is zero.
  have h_mem (u : (span ℝ (Λ : Set E))ᗮ) : (u : E) ∈ dualSubmodule (innerₗ E) Λ :=
    fun y hy ↦ by simp [real_inner_comm, u.2 y (subset_span hy)]
  have : DiscreteTopology (span ℝ (Λ : Set E))ᗮ :=
    .of_forall_le_norm hρ fun u hu ↦ h_dual u (h_mem u) (by simpa using hu)
  exact orthogonal_eq_bot_iff.1 (subsingleton_iff_eq_bot.1 PreconnectedSpace.trivial_of_discrete)

/-- Weak transference. Let `Λ` be a subgroup of a Euclidean space of dimension `m ≥ 1`. If the
nonzero vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least
`ρ > 0`, then `Λ` has a nonzero vector of length less than `2 m / ρ`.

A consequence of Minkowski's convex body theorem. -/
lemma weak_transference (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (hm : 0 < finrank ℝ E) :
    ∃ b ∈ Λ, b ≠ 0 ∧ ‖b‖ < 2 * finrank ℝ E / ρ := by
  -- Otherwise `Λ` is a lattice, and Minkowski's bounds for `Λ` and its dual contradict each other.
  by_contra! h_long
  have h_pos : 0 < 2 * finrank ℝ E / ρ := by positivity
  have : DiscreteTopology Λ := .of_forall_le_norm h_pos fun u hu ↦ h_long u u.2 (by simpa using hu)
  have : IsZLattice ℝ Λ := ⟨span_eq_top_of_le_norm_dual Λ hρ h_dual⟩
  obtain ⟨b, rfl⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, span ℤ (Set.range b) = Λ :=
    ⟨_, (finBasisOfFinrankEq ℤ Λ (ZLattice.rank ℝ Λ)).ofZLatticeBasis_span ℝ⟩
  have h_nondeg : LinearMap.BilinForm.Nondegenerate (innerₗ E) := by
    simp +contextual [nondegenerate_iff', isSymm_inner]
  -- The dual basis `b'` spans the dual lattice.
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := dualBasis (innerₗ E) h_nondeg b
  rw [dualSubmodule_span_of_basis _ h_nondeg] at h_dual
  -- The covolumes of the lattice and of its dual have product 1, while the product of the two
  -- lower bounds `minkowski_pow_le_abs_det` is `2 ^ m`, `m` the dimension.
  let o : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let A : Matrix _ _ ℝ := of fun i j ↦ o.repr (b i) j
  let A' : Matrix _ _ ℝ := of fun i j ↦ o.repr (b' i) j
  have h_inverse : A * A'ᵀ = 1 := by
    ext i j
    calc (A * A'ᵀ) i j = innerₗ E (b' j) (b i) := by
          simp [A, A', mul_apply, ← o.repr.inner_map_map (b' j), PiLp.inner_apply,
            -LinearIsometryEquiv.inner_map_map]
      _ = (1 : Matrix _ _ ℝ) i j := by rw [apply_dualBasis_left h_nondeg b j i, one_apply]
  have det_mul_det : |det A'| * |det A| = 1 := by
    rw [← det_transpose, ← abs_mul, mul_comm, ← det_mul, h_inverse, det_one, abs_one]
  have two_pow_le : (ρ / √(finrank ℝ E) * (2 * finrank ℝ E / ρ / √(finrank ℝ E))) ^ finrank ℝ E
      ≤ 1 := by
    grw [mul_pow, minkowski_pow_le_abs_det hρ hm (o := o) (b := b') h_dual,
      minkowski_pow_le_abs_det h_pos hm (o := o) h_long, det_mul_det]
  have h_two : ρ / √(finrank ℝ E) * (2 * finrank ℝ E / ρ / √(finrank ℝ E)) = 2 := by simp [field]
  rw [h_two] at two_pow_le
  exact two_pow_le.not_gt (one_lt_pow₀ one_lt_two hm.ne')

/-- Covering radius. Let `Λ` be a subgroup of a Euclidean space of dimension `m`. If the nonzero
vectors of its dual (the `y` with `⟪y, x⟫ ∈ ℤ` for all `x ∈ Λ`) have length at least `ρ > 0`, then
every vector `u` lies within distance `m ^ 2 / ρ` of some vector of `Λ`.

Known result: the Lagarias–Lenstra–Schnorr transference theorem for the covering radius of a
lattice against its dual's first minimum, here with a weaker constant. -/
lemma weak_transference_covering_radius (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}
    (hρ : 0 < ρ) (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ E ^ 2 / ρ := by
  -- Induction on the dimension: each step along a short vector `b ∈ Λ` costs at most `‖b‖ / 2`.
  induction hn : finrank ℝ E generalizing E with
  | zero => exact ⟨0, zero_mem Λ, by simp [finrank_zero_iff_forall_zero.1 hn u]⟩
  | succ n ih =>
    obtain ⟨b, hb, hb_ne, norm_b⟩ := weak_transference Λ hρ h_dual (by lia)
    -- Project `Λ` and `u` to the hyperplane orthogonal to `b`. The dual of the image `Λ'` lies in
    -- the dual of `Λ`, so the induction hypothesis applies to it.
    let Λ' : Submodule ℤ (ℝ ∙ b)ᗮ :=
      Λ.map ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
    have h_dual' (y : (ℝ ∙ b)ᗮ) (hy : y ∈ dualSubmodule (innerₗ _) Λ') (hy_ne : y ≠ 0) : ρ ≤ ‖y‖ :=
      h_dual y (fun z hz ↦ by simpa using hy _ ⟨z, hz, rfl⟩) (by simpa using hy_ne)
    have : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, norm_x⟩ :=
      ih Λ' h_dual' ((ℝ ∙ b)ᗮ.orthogonalProjectionOnto u) (finrank_orthogonal_span_singleton hb_ne)
    -- The projection of `u - x` is `u - x - t • b` for a real `t`; round `t` to an integer.
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ‖u - x - t • b‖ ≤ n ^ 2 / ρ :=
      ⟨inner ℝ b u / ‖b‖ ^ 2 - inner ℝ b x / ‖b‖ ^ 2, by
        simpa [starProjection_singleton, sub_sub_sub_comm u, ← sub_smul] using norm_x⟩
    refine ⟨x + round t • b, add_mem hx (smul_mem _ _ hb), ?_⟩
    calc ‖u - (x + round t • b)‖
      _ ≤ ‖u - x - t • b‖ + |t - round t| * ‖b‖ := by
        grw [← sub_sub, norm_sub_le_norm_sub_add_norm_sub _ (t • b), ← Int.cast_smul_eq_zsmul ℝ,
          ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ n ^ 2 / ρ + 1 / 2 * (2 * (n + 1 : ℕ) / ρ) := by grw [ht, abs_sub_round, norm_b, hn]
      _ ≤ (n + 1 : ℕ) ^ 2 / ρ := by
        field_simp
        push_cast
        linarith [n.cast_nonneg (α := ℝ)]

/-- Short vectors span. If every vector of a finite-dimensional Euclidean space lies within distance
`r > 0` of a set `S`, then the vectors of `S` of length at most `3 r` span the space. -/
lemma span_norm_le_eq_top_of_covering [Module.Finite ℝ E] {S : Set E} {r : ℝ} (hr : 0 < r)
    (h_cover : ∀ u : E, ∃ x ∈ S, ‖u - x‖ ≤ r) :
    span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} = ⊤ := by
  -- A vector `x` of `S` within `r` of a vector `u` of length `2 r` has length at most `3 r` and is
  -- not orthogonal to `u`. So no nonzero vector is orthogonal to all short vectors.
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  by_contra hy_ne
  let u : E := (2 * r / ‖y‖) • y
  have hu_norm : ‖u‖ = 2 * r := by simp [u, norm_smul, abs_of_pos hr, hy_ne]
  obtain ⟨x, hx_mem, hx_near⟩ := h_cover u
  have hx_norm : ‖x‖ ≤ 3 * r := by linarith [norm_sub_norm_le x u, norm_sub_rev x u]
  have hx_span : x ∈ span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} := subset_span ⟨hx_mem, hx_norm⟩
  have h_orth : inner ℝ u x = 0 := inner_left_of_mem_orthogonal hx_span (smul_mem _ _ hy)
  have h_sq : ‖u - x‖ ^ 2 ≤ r ^ 2 := by gcongr
  rw [norm_sub_sq_real, h_orth, hu_norm] at h_sq
  nlinarith [sq_nonneg ‖x‖]

end New

end Transference

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

section Height

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

/-- The dilations along the columns of `A` for the form `J` (implicit, read from the type of the
unitary group `U J`): the pairs `(g, c)` in `U J × Rˣ` such that `g` is the scalar `c` on the
columns of `A` and `wᴴ J g v = wᴴ J v` whenever `Aᴴ J v = 0` and `Aᴴ J w = 0`. The test objects `v`,
`w` are square matrices, standing for families of vectors orthogonal to the columns of `A`. -/
def dilationGroup {J : Matrix n n R} : Subgroup (U J × Rˣ) :=
  Subgroup.ofDiv
    {g : U J × Rˣ |
      ((g.1 : GL n R) : Matrix n n R) * A = g.2 • A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (((g.1 : GL n R) : Matrix n n R) * v)) = wᴴ * (J * v)}
    ⟨1, by simp⟩ <| by
      rintro ⟨g, c⟩ ⟨hg_scale, hg_form⟩ ⟨k, d⟩ ⟨hk_scale, hk_form⟩
      let M (u : U J) : Matrix n n R := (u : GL n R)
      have M_mul (u u' : U J) : M (u * u') = M u * M u' := rfl
      change M g * A = c • A at hg_scale
      change M k * A = d • A at hk_scale
      refine ⟨?_, fun v w hv hw ↦ ?_⟩
      · -- Multiply by the scalar `d` and use `k * A = d • A`.
        change M (g * k⁻¹) * A = (c * d⁻¹) • A
        rw [← smul_left_cancel_iff d, ← Matrix.mul_smul, ← hk_scale, ← Matrix.mul_assoc, ← M_mul,
          inv_mul_cancel_right, hg_scale, smul_smul, mul_comm c, mul_inv_cancel_left]
      · -- `k⁻¹ * v` is again orthogonal to `A`, because `k` preserves `J` and scales `A`.
        have h_cancel : M k * (M k⁻¹ * v) = v := by simp [M, ← mul_assoc]
        have h_orth : Aᴴ * (J * (M k⁻¹ * v)) = 0 := by
          -- Replace `Aᴴ * J` by `(k * A)ᴴ * J * k` and cancel.
          rw [← Matrix.mul_assoc, ← U.gram_invariant k A]
          simp [M, hk_scale, Matrix.mul_assoc, Units.smul_def, hv]
        -- So neither `k⁻¹` nor `g` changes the pairing with `w`.
        change wᴴ * (J * (M (g * k⁻¹) * v)) = wᴴ * (J * v)
        rw [M_mul, mul_assoc, hg_form _ w h_orth hw, ← hk_form _ w h_orth hw, h_cancel]

end New

end Height

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open _root_.EuclideanSpace _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-- At an infinite place `w`, the standard adelic form `stdForm E s` is the complex hermitian form
with the diagonal matrix `signMatrix s` of the signs `s`. Here `z.1 w` is the complex component at
`w` of an adele `z : 𝔸 E`. -/
lemma stdForm_dotProduct_fst (a b : n → 𝔸 E) (w : NumberField.InfinitePlace E) :
    (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
      star (fun i : n ↦ (a i).1 w) ⬝ᵥ signMatrix s *ᵥ fun i : n ↦ (b i).1 w := by
  simp [dotProduct, stdForm, mulVec_diagonal, fst_sum, signMatrix]

/-- Moving the point `x` of `V` to `x g`, for `g` in the adelic unitary group, multiplies the adelic
coordinates `x⁻¹ ξ` of a rational vector `ξ` by the matrix of `g⁻¹`. -/
lemma vecAtPoint_move (g : G E s) (ξ : n → E) :
    (V.move g).vecAtPoint ξ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint ξ := by
  change (g⁻¹.adeleMatrix * V.x⁻¹.val) *ᵥ (toAdele ∘ ξ) = g⁻¹.adeleMatrix *ᵥ V.x⁻¹.val *ᵥ
    (toAdele ∘ ξ)
  rw [mulVec_mulVec]

/-- Every rational vector has a nonzero integer multiple in the lattice `V.baseLattice` of the
vectors whose adelic coordinates are integral at the finite places. -/
lemma exists_smul_mem_baseLattice (ξ : n → E) : ∃ N : ℕ, N ≠ 0 ∧ N • ξ ∈ V.baseLattice := by
  simpa [← nsmul_eq_mul, baseLattice] using
    exists_forall_mul_mem_Ô fun i : n ↦ (V.vecAtPoint ξ i).2

/-! ### The first minimum and comparison of lengths -/

/-! ### Lower bounds for the first minimum -/

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.ThetaSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions of a CM elliptic curve: Weierstrass equation and spanning monomials

Let `C : New.CMLattice d` be a CM datum with lattice Λ, point t of order two and constant a₁. Let
H(l, z) = π l̄ z / area(Λ), and let σ be the sigma function of Λ. Let θ be the twisted translate of
σ by t with θ(0) = 1 and multiplier χ = `New.CMLattice.multiplier`. Write x(z) = ℘(z + t) − ℘(t),
y(z) = ½(℘′(z + t) − a₁x(z)) and G = `New.CMLattice.translatedYThetaCube`; `New.CMLattice.sections`
m is the space of theta functions for Λ, the form mH and χ^m. The file proves an addition formula
for θ and the Weierstrass equation for x, y and for σ², θ, G, shows that the monomials θ^a σ^{2b}
G^c with c ≤ 1 span the sections of each degree, and transfers the identities to the Taylor series
of x and y at 0.

## Main definitions and results

* `New.CMLattice.theta_add_mul_theta_sub`, `New.CMLattice.theta_sq`: the addition formula for
  θ(z + w)θ(z − w) with z off t + Λ, and θ² = (℘ − ℘(t))σ² off Λ.
* `New.CMLattice.deriv_translatedX_sq`, `New.CMLattice.weierstrass_equation`,
  `New.CMLattice.deriv_translatedY_eq`: off t + Λ, x′² = x(4x² + a₁²x + 4), y² + a₁xy = x³ + x and
  y′ = 1 + 3x² − a₁y.
* `New.CMLattice.translatedYThetaCube_sq_add`: G² + a₁σ²θG = σ⁶ + σ²θ⁴ everywhere.
* `New.CMLattice.comp_mul_mem_sections`, `New.CMLattice.twistedTranslate_comp_mem`: for d a
  prime ≡ 7 mod 8, sections pull back along isogenies z ↦ az, and z ↦ (T_uθ)(δ̄z) is a section of
  degree N when z ↦ δ̄z is a degree-N isogeny of C to itself and δu lies in Λ.
* `New.CMLattice.exists_mul_eq_of_mem_sections`: division by a section z ↦ (T_uθ)(az) with a ≠ 0,
  where T_u = `D.twistedTranslate 1 u` and θ belong to a CM datum D. The zeros of such a section are
  simple (`New.CMLattice.deriv_twistedTranslate_theta_comp_mul_ne_zero`).
* `New.CMLattice.monomialDeg`, `New.CMLattice.monomialSection`: the degree a + 2b + 3c of a triple
  (a, b, c) and the monomial θ^a σ^{2b} G^c.
* `New.CMLattice.sections_le_span_monomialSection`: the monomials with c ≤ 1, a + 2b + 3c = m (the
  triples in `New.CMLattice.spanningExponents` m) span the sections of degree m.

Notions from other files:
* `New.CMLattice`: A lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`. The conditions on `ℚ(√-d)` and `ω` are void for `d = 0`.
* `PeriodPair.σ`: the sigma function of the lattice, a chosen odd theta function for the form H and
  the multiplier `New.sigmaSign`, with derivative 1 at 0.
* `New.sigmaSign`: The multiplier of σ: 1 at w if w/2 lies in Λ, and −1 otherwise.
* `New.IsAppellHumbert` B χ, for a form B on a lattice L: Re B is symmetric, and on L one has
  |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.CMLattice.translatedYThetaCube`: The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as
  a pointwise product of functions.

## Relation to the literature

Known results: sigma and theta functions of a lattice, their addition formulas, the Weierstrass
equation and the elliptic functions with poles at one point are classical. See `Lib.CM.Sigma.Basic`
for the sigma function used here and for sources.
-/

section CurveTheta

open _root_.Complex _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.GRHReadable.Set _root_.Set

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {z : ℂ}

/-! ### The function θ: multiplier, zeros, parity and square -/

/-- The multiplier χ of a CM lattice satisfies the Appell–Humbert condition for the hermitian form H
of Λ. -/
instance isAppellHumbert_multiplier : IsAppellHumbert C.hermitianForm C.multiplier :=
  .mul_riemannPhase _

/-- The function `θ` of a CM lattice `C` is a section of degree one, meaning a theta function for
`Λ` with hermitian form H and multiplier χ. Here `θ` is related to the sigma function σ of `Λ` by
σ² = θ²·x off t + Λ, where x(z) = ℘(z + t) − ℘(t). -/
lemma theta_mem : C.θ ∈ C.sections 1 := by
  -- The translate of `σ` by `t` has the multiplier χ; `θ` is a constant multiple of it.
  have h_shift : C.hermitianForm.thetaShift C.t C.σ ∈ C.hermitianForm.thetaSpace C.multiplier :=
    IsAppellHumbert.thetaShift_mem sigma_mem_thetaSpace _
  exact ⟨by fun_prop [θ], fun l hl z ↦ by simp [θ, twistedTranslate, h_shift.2 l hl, field]⟩

@[fun_prop]
lemma differentiable_theta : Differentiable ℂ C.θ := C.theta_mem.1

@[simp]
lemma theta_zero : C.θ 0 = 1 := by simp [θ, thetaShift_apply, t_notMem]

/-- For a CM lattice `C` (a lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that
`℘''(t) = 2`), the function `C.θ` vanishes at `z` exactly when `z + t ∈ Λ`. So its zero set is the
translate `−t + Λ`. -/
@[simp]
lemma theta_eq_zero_iff : C.θ z = 0 ↔ z + C.t ∈ C.Λ := by simp [θ, thetaShift_apply, t_notMem]

/-- The twisted translation by a point l of the lattice Λ, θ ↦ (z ↦ exp(−H(l, z) − H(l,
l)/2)·θ(z + l)), multiplies θ by χ(l), the multiplier of θ at l. -/
lemma twistedTranslate_theta_of_mem {l : ℂ} (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 l C.θ = C.multiplier l • C.θ := by
  rw [twistedTranslate, thetaShift_of_mem C.theta_mem hl, pow_one]

/-- A function F is a section of degree n exactly when it is entire and, for every l in the lattice
Λ, the twisted translation of degree n by l, F ↦ (z ↦ exp(−n(H(l, z) + H(l, l)/2))·F(z + l)),
multiplies F by χ(l)ⁿ, with χ the multiplier of θ. -/
lemma mem_sections_iff_twistedTranslate {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔
      Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, C.twistedTranslate n l F = C.multiplier l ^ n • F := by
  refine ⟨fun hF ↦ ⟨hF.1, fun l hl ↦ thetaShift_of_mem hF hl⟩,
    fun ⟨hF_diff, hF_law⟩ ↦ ⟨hF_diff, fun l hl z ↦ ?_⟩⟩
  have h_value : cexp (-((n • C.hermitianForm) l z + (n • C.hermitianForm) l l / 2)) * F (z + l) =
      C.multiplier l ^ n * F z :=
    congrFun (hF_law l hl) z
  rw [exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at h_value
  rw [h_value, Pi.pow_apply, mul_left_comm, mul_assoc]

/-- For z in Λ, the multiplier χ(z) = ±exp(2πi E(z, t)) of θ (sign + exactly when z/2 ∈ Λ), with E
the Riemann form of H, E(u, v) = Im(ū v)/area(Λ), and t the point of order two, is minus the sigma
sign of 2t + z, that is −1 if t + z/2 lies in Λ and 1 otherwise. -/
lemma multiplier_eq_neg_sigmaSign (hz : z ∈ C.Λ) :
    C.multiplier z = -sigmaSign C.periodPair (C.t + C.t + z) := by
  have h_add : sigmaSign C.periodPair (C.t + C.t + z) =
      sigmaSign C.periodPair (C.t + C.t) * sigmaSign C.periodPair z *
        cexp (Real.pi * I * C.hermitianForm.riemannForm z (C.t + C.t)) :=
    isAppellHumbert_hermitianForm.semicharacter _ C.two_t_mem _ hz
  have h_sign : sigmaSign C.periodPair (C.t + C.t) = -1 := by simp [sigmaSign, t_notMem]
  have h_phase : C.hermitianForm.riemannPhase z C.t =
      cexp (Real.pi * I * C.hermitianForm.riemannForm z (C.t + C.t)) := by
    simp [riemannForm_def]
    ring_nf
  rw [multiplier, h_add, h_sign, h_phase, neg_one_mul, neg_mul, neg_neg]

/-- The functional equation of the sigma function for the period 2t of Λ:
σ(z + 2t) = −exp(2H(t, z) + 2H(t, t))·σ(z). -/
lemma sigma_add_two_t (z : ℂ) :
    C.σ (z + (C.t + C.t)) =
      -cexp (2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t) * C.σ z := by
  have h_sign : sigmaSign C.periodPair (C.t + C.t) = -1 := by simp [sigmaSign, t_notMem]
  have h_exponent : C.hermitianForm (C.t + C.t) z + C.hermitianForm (C.t + C.t) (C.t + C.t) / 2 =
      2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t := by
    simp only [map_add, add_apply]
    ring
  rw [sigma_mem_thetaSpace.2 _ C.two_t_mem z, h_sign, h_exponent, neg_one_mul]

/-- The function θ, the normalised translate of the sigma function of Λ by the point t of order two
of C, is even: θ(−z) = θ(z). -/
@[simp]
lemma theta_neg (z : ℂ) : C.θ (-z) = C.θ z := by
  -- `σ` is odd, and the functional equation for the period `2t` compares `z + t` with `z - t`.
  have h_period : C.σ (z + C.t) = -cexp (2 * C.hermitianForm C.t z) * C.σ (z - C.t) := by
    rw [← sub_add_add_cancel z C.t C.t, C.sigma_add_two_t, map_sub, mul_sub, sub_add_cancel]
  suffices h : cexp (C.hermitianForm C.t z) * C.σ (-z + C.t) =
      cexp (-C.hermitianForm C.t z) * C.σ (z + C.t) by
    simpa [-hermitianForm_apply, θ, thetaShift_apply, exp_add, exp_neg, t_notMem, fieldEq] using h
  rw [neg_add_eq_sub, ← neg_sub z, sigma_neg, h_period, two_mul, exp_add, exp_neg]
  field

/-! ### The curve in the coordinates x, y, and the addition formula for θ -/

/-- The invariant g₃ equals 4℘(t)³ − g₂℘(t): this is the equation ℘′² = 4℘³ − g₂℘ − g₃ at the
point t, where ℘′ vanishes. -/
lemma g₃_eq : C.g₃ = 4 * ℘[C.periodPair] C.t ^ 3 - C.g₂ * ℘[C.periodPair] C.t := by
  have h_zero : ℘'[C.periodPair] C.t = 0 := by grind [derivWeierstrassP_eq_zero_iff, CMLattice]
  linear_combination C.derivWeierstrassP_sq C.t C.t_notMem - ℘'[C.periodPair] C.t * h_zero

lemma translatedX_add_of_mem (z : ℂ) {l : ℂ} (hl : l ∈ C.Λ) :
    C.translatedX (z + l) = C.translatedX z := by
  rw [translatedX, translatedX, add_right_comm, C.weierstrassP_add_coe (z + C.t) ⟨l, hl⟩]

/-- The derivative of x is 2y + a₁x, with x(z) = ℘(z + t) − ℘(t) (`translatedX`) and
y(z) = ½(℘′(z + t) − a₁x(z)) (`translatedY`). -/
@[simp]
lemma deriv_translatedX (z : ℂ) :
    deriv C.translatedX z = 2 * C.translatedY z + C.a₁ * C.translatedX z := by
  simp [translatedX.eq_unfold, translatedY, deriv_comp_add_const, fieldEq]

/-- Let t be the point of order two of C and a₁ the chosen square root of 12℘(t). For z with z + t ∉
Λ, the derivative of y at z is 1 + 3x(z)² − a₁y(z). Here x(z) = ℘(z + t) − ℘(t) is `translatedX` and
y(z) = ½(℘′(z + t) − a₁x(z)) is `translatedY`. -/
lemma deriv_translatedY_eq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedY z = 1 + 3 * C.translatedX z ^ 2 - C.a₁ * C.translatedY z := by
  -- Differentiate y(z) = ½(℘′(z + t) − a₁x(z)) by ℘″ = 6℘² − g₂/2.
  have h_deriv : deriv C.translatedY z = (6 * ℘[C.periodPair] (z + C.t) ^ 2 - C.g₂ / 2 -
      C.a₁ * ℘'[C.periodPair] (z + C.t)) / 2 := by
    simp (disch := fun_prop) [translatedY.eq_unfold, translatedX.eq_unfold,
      deriv_derivWeierstrassP _ hz, deriv_comp_add_const]
  -- The normalisations `g₂ = 12 ℘(t)² - 4` and `a₁² = 12 ℘(t)` identify the two sides.
  grind [translatedY, translatedX.eq_1, a₁_sq, g₂_eq]

@[fun_prop]
lemma analyticAt_translatedX_zero : AnalyticAt ℂ C.translatedX 0 := by
  fun_prop (disch := simp [t_notMem]) [translatedX]

@[fun_prop]
lemma analyticAt_translatedY_zero : AnalyticAt ℂ C.translatedY 0 := by
  fun_prop (disch := simp [t_notMem]) [translatedY]

/-- The function `y = C.translatedY`, given by `y(z) = ½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))` for the
point `t` of order two of the CM lattice `C`, has derivative `1` at `0`. -/
@[simp]
lemma deriv_translatedY_zero : deriv C.translatedY 0 = 1 := by
  simp [deriv_translatedY_eq, translatedX, t_notMem]

/-- The complement of t + Λ, the set on which x and y are holomorphic, is open. -/
lemma isOpen_setOf_add_t_notMem : IsOpen {w : ℂ | w + C.t ∉ C.Λ} :=
  C.isClosed_lattice.isOpen_compl.preimage_of_continuous

/-- The derivative of an identity Kσ² = xθ² that holds off t + Λ, with K a constant: off t + Λ,
2Kσσ′ = (2y + a₁x)θ² + 2xθθ′. -/
lemma mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq {K : ℂ}
    (hK : ∀ w : ℂ, w + C.t ∉ C.Λ → K * C.σ w ^ 2 = C.translatedX w * C.θ w ^ 2)
    {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    K * (2 * C.σ z * deriv C.σ z) =
      (2 * C.translatedY z + C.a₁ * C.translatedX z) * C.θ z ^ 2 +
        C.translatedX z * (2 * C.θ z * deriv C.θ z) := by
  have hx_diff : DifferentiableAt ℂ C.translatedX z := by fun_prop [translatedX]
  have h_deriv : deriv (fun w ↦ K * C.σ w ^ 2) z = deriv (fun w ↦ C.translatedX w * C.θ w ^ 2) z :=
    EqOn.deriv hK C.isOpen_setOf_add_t_notMem hz
  simpa (disch := fun_prop) using h_deriv

/-! ### Isogenies and the multiplier of θ -/

/-- Let multiplication by a map the lattice Λ of C into the lattice Λ′ of C′ with degree N, that is,
a·ā·area(Λ) = N·area(Λ′). Then the hermitian forms H of Λ and H′ of Λ′ satisfy
H′(au, av) = N·H(u, v). -/
lemma hermitianForm_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (u v : ℂ) :
    C'.hermitianForm (a * u) (a * v) = N * C.hermitianForm u v := by
  -- As H(u, v) = π ū v / area, this is the degree condition a ā area(Λ) = N area(Λ′).
  grind [hermitianForm_apply, _root_.GRHReadable.PeriodPair.IsIsogeny, ofReal_ne_zero, area_pos]

/-- Twisted translation commutes with pull-back along an isogeny. Here the twisted translation of
degree m by y for a lattice of area A is (Tf)(z) = exp(−mπ(zȳ + |y|²/2)/A)·f(z + y). Let
multiplication by a map the lattice Λ of C into the lattice Λ′ of C′ with degree N, that is,
a·ā·area(Λ) = N·area(Λ′); then for every degree n, function G and complex number u, the twisted
translate by u, for Λ and degree nN, of z ↦ G(az) is z ↦ (T′G)(az), where T′ is the twisted
translation by au for Λ′ and degree n. -/
lemma twistedTranslate_comp_isogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.twistedTranslate (n * N) u (fun z : ℂ ↦ G (a * z)) =
      fun z : ℂ ↦ C'.twistedTranslate n (a * u) G (a * z) := by
  -- The form nN·H of Λ is the pull-back along z ↦ az of the form n·H′ of Λ′.
  have h_form (v w : ℂ) :
      ((n * N) • C.hermitianForm) v w = (n • C'.hermitianForm) (a * v) (a * w) := by
    simp [C.hermitianForm_mul_of_isIsogeny h_isog, mul_assoc]
  funext z
  rw [twistedTranslate, twistedTranslate, thetaShift_apply, thetaShift_apply, h_form, h_form,
    mul_add]

variable [PrimeSevenModEight d]

/-- Let d be a prime ≡ 7 mod 8. For z in Λ and a equal to (1 + √−d)/2 or its conjugate, the
multiplier of θ at az is 1. -/
lemma multiplier_quadGen_mul {a : ℂ} (ha : a = quadGen d ∨ a = conj (quadGen d)) (hz : z ∈ C.Λ) :
    C.multiplier (a * z) = 1 := by
  -- By `multiplier_eq_neg_sigmaSign` it suffices that `x = t + a z / 2` is not in `Λ`.
  -- As `1 - a = ā`, we have `x - a x = ā t + (a ā / 2) z`, and `a ā` is even; so `x ∈ Λ` would put
  -- `ā t` in `Λ`, against `quadGen_mul_t_notMem`.
  have h_mul {x : ℂ} (hx : x ∈ C.Λ) : a * x ∈ C.Λ :=
    C.mul_mem_of_quadInt (a := a) (by grind [quadGen_mem_quadInt, conj_mem_quadInt]) hx
  have h_norm : quadGen d * conj (quadGen d) = 2 * (d / 8).succ := by
    have h_cast : (1 + d : ℝ) = 2 ^ 3 * ((d / 8 : ℕ) + 1) := by
      exact_mod_cast (by grind [PrimeSevenModEight] : 1 + d = 8 * (d / 8).succ)
    simpa [↓mul_conj, quadGen, normSq, fieldEq] using congrArg ((↑) : ℝ → ℂ) h_cast
  have h_notMem : (C.t + C.t + a * z) / 2 ∉ C.lattice := fun hx ↦ by
    have h_diff : (C.t + C.t + a * z) / 2 - a * ((C.t + C.t + a * z) / 2) -
        (d / 8).succ • z = (1 - a) * C.t := by grind [conj_quadGen]
    have h_conj : (1 - a) * C.t ∈ C.Λ := by
      simpa only [← h_diff] using sub_mem (sub_mem hx (h_mul hx)) (nsmul_mem hz (d / 8).succ)
    grind [conj_quadGen, quadGen_mul_t_notMem]
  rw [multiplier_eq_neg_sigmaSign _ (h_mul hz), sigmaSign, ite_eq_right h_notMem, neg_neg]

/-- Let d be a prime ≡ 7 mod 8. For z in Λ, the multiplier χ(z) is the canonical one
`New.ThetaTori.canonicalMultiplier` for multiplication by ω̄, that is χ(z) = exp(πi E(ω̄z, z)), with
ω = (1 + √−d)/2 and E the Riemann form of H. The linear map z ↦ ω̄z is written as ω̄ times the
identity map `1`. -/
lemma multiplier_eq_canonicalMultiplier (hz : z ∈ C.Λ) :
    C.multiplier z = ThetaTori.canonicalMultiplier C.hermitianForm (conj (quadGen d) • 1) z := by
  -- Apply the cocycle rule to `z = ω z + ω̄ z`; `multiplier` is `1` on both summands by
  -- `multiplier_quadGen_mul`.
  have h_add : C.multiplier (quadGen d * z + conj (quadGen d) * z) =
      C.multiplier (quadGen d * z) * C.multiplier (conj (quadGen d) * z) *
        cexp (Real.pi * I * C.hermitianForm.riemannForm (conj (quadGen d) * z) (quadGen d * z)) :=
    C.isAppellHumbert_multiplier.semicharacter _ (C.mul_mem_of_quadInt quadGen_mem_quadInt hz) _
      (C.mul_mem_of_quadInt (conj_mem_quadInt quadGen_mem_quadInt) hz)
  have h_sum : quadGen d * z + conj (quadGen d) * z = z := by simp [conj_quadGen, sub_mul]
  -- The form `E` is alternating, so `E(ω̄ z, ω z) = E(ω̄ z, z - ω̄ z) = E(ω̄ z, z)`.
  have h_alt : C.hermitianForm.riemannForm (conj (quadGen d) * z) (quadGen d * z) =
      C.hermitianForm.riemannForm (conj (quadGen d) * z) z := by
    rw [eq_sub_of_add_eq h_sum]
    simp [↓riemannForm_def, -hermitianForm_apply]
  rw [h_sum, h_alt, C.multiplier_quadGen_mul (.inl rfl) hz, C.multiplier_quadGen_mul (.inr rfl) hz,
    one_mul, one_mul] at h_add
  simpa [ThetaTori.canonicalMultiplier] using h_add

/-- Let d be a prime ≡ 7 mod 8, let Λ be the lattice of `C` (stable under the ring of integers of
ℚ(√-d)) with area A, and let l ∈ Λ. Then |l|²√d/(2A) is an integer n. Moreover, the twisted
translate `C.twistedTranslate 1 l C.θ`, z ↦ exp(−π(z l̄ + |l|²/2)/A)·θ(z + l) with θ = `C.θ`, equals
(−1)ⁿθ. -/
theorem exists_int_twistedTranslate_theta_eq_neg_one_zpow {l : ℂ} (hl : l ∈ C.Λ) :
    ∃ n : ℤ, (n : ℝ) = ‖l‖ ^ 2 * √(d : ℝ) / (2 * C.area) ∧
      C.twistedTranslate 1 l C.θ = (-1 : ℂ) ^ n • C.θ := by
  -- The multiplier at l is exp(πi E(ω̄l, l)), with ω = (1 + √−d)/2 and E the Riemann form; the
  -- number E(ω̄l, l) = |l|²√d/(2A) is an integer because ω̄l lies in Λ.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, C.hermitianForm.riemannForm (conj (quadGen d) * l) l = n :=
    isAppellHumbert_hermitianForm.le_dualLattice
      (C.mul_mem_of_quadInt (conj_mem_quadInt quadGen_mem_quadInt) hl) l hl
  have h_value : (n : ℝ) = ‖l‖ ^ 2 * √(d : ℝ) / (2 * C.area) := by
    rw [← hn, riemannForm_hermitianForm, map_mul, conj_conj, mul_assoc, conj_mul', ← ofReal_pow,
      im_mul_ofReal]
    simp [quadGen, field]
  have h_mult : C.multiplier l = (-1 : ℂ) ^ n :=
    calc _ = cexp (Real.pi * I * C.hermitianForm.riemannForm (conj (quadGen d) * l) l) := by
          simp [C.multiplier_eq_canonicalMultiplier hl, ThetaTori.canonicalMultiplier]
      _ = (-1 : ℂ) ^ n := by rw [hn, ofReal_intCast, mul_comm, exp_int_mul, exp_pi_mul_I]
  exact ⟨n, h_value, by rw [C.twistedTranslate_theta_of_mem hl, h_mult]⟩

/-- Let C, C′ be CM data for a prime d ≡ 7 mod 8, with aΛ ⊂ Λ′ and a·ā·area(Λ) = N·area(Λ′), N
natural. For l in Λ, the multipliers χ of C and χ′ of C′ satisfy χ′(al) = χ(l)^N. -/
lemma multiplier_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {l : ℂ} (hl : l ∈ C.Λ) :
    C'.multiplier (a * l) = C.multiplier l ^ N := by
  -- The multiplier at l is (−1)ⁿ with n = |l|²√d/(2 area(Λ)); at al the exponent is multiplied
  -- by N.
  have h_sign (D : CMLattice d) {w : ℂ} (hw : w ∈ D.Λ) :
      ∃ n : ℤ, (n : ℝ) = ‖w‖ ^ 2 * √(d : ℝ) / (2 * D.area) ∧ D.multiplier w = (-1 : ℂ) ^ n := by
    obtain ⟨n, hn, h_translate⟩ := D.exists_int_twistedTranslate_theta_eq_neg_one_zpow hw
    exact ⟨n, hn, by simpa [D.twistedTranslate_theta_of_mem hw] using congrFun h_translate 0⟩
  obtain ⟨n, hn, hχ⟩ := h_sign C hl
  obtain ⟨n', hn', hχ'⟩ := h_sign C' (h_isog.1 l hl)
  have h_area : ‖a‖ ^ 2 * C.area = N * C'.area :=
    ofReal_injective (by simpa [mul_conj'] using h_isog.2)
  have h_exponent : (n' : ℝ) = n * N := by
    rw [hn, hn', norm_mul, div_mul_eq_mul_div, div_eq_div_iff
      (mul_ne_zero two_ne_zero (area_pos _).ne') (mul_ne_zero two_ne_zero (area_pos _).ne')]
    linear_combination 2 * ‖l‖ ^ 2 * √(d : ℝ) * h_area
  rw [hχ, hχ', show n' = n * N by exact_mod_cast h_exponent, zpow_mul, zpow_natCast]

/-- Let C, C′ be CM data for a prime d ≡ 7 mod 8, with aΛ ⊂ Λ′ and a·ā·area(Λ) = N·area(Λ′), N
natural. If g is a section of degree k for C′, that is a theta function for Λ′ with form kH′ and
multiplier χ′^k, then z ↦ g(az) is a section of degree kN for C. -/
lemma comp_mul_mem_sections {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {k : ℕ} {g : ℂ → ℂ} (hg : g ∈ C'.sections k) :
    (fun z : ℂ ↦ g (a * z)) ∈ C.sections (k * N) := by
  -- Translate by a point l of Λ: the translation passes through the pull-back and multiplies g by
  -- χ′(al)^k = χ(l)^(kN).
  obtain ⟨hg_diff, hg_law⟩ := C'.mem_sections_iff_twistedTranslate.1 hg
  refine C.mem_sections_iff_twistedTranslate.2 ⟨by fun_prop, fun l hl ↦ ?_⟩
  calc _ = fun z : ℂ ↦ C'.twistedTranslate k (a * l) g (a * z) :=
        C.twistedTranslate_comp_isogeny h_isog k g l
    _ = fun z : ℂ ↦ C'.multiplier (a * l) ^ k * g (a * z) := by
        simp only [hg_law (a * l) (h_isog.1 l hl), Pi.smul_apply, smul_eq_mul]
    _ = C.multiplier l ^ (k * N) • fun z : ℂ ↦ g (a * z) := by
        simp [funext_iff, C.multiplier_mul_of_isIsogeny h_isog hl, pow_mul']

end New.CMLattice

end CurveTheta

/-!
## Monomials spanning the sections of each degree; division of sections

With θ of degree 1, σ² of degree 2 and G of degree 3 (G is the entire function equal to yθ³ off
t + Λ), the spanning result is proved by repeated division by θ.

`New.CMLattice.twistedTranslate m u` is the translation by u twisted by
exp(−m(H(u, z) + H(u, u)/2)). θ is the section of degree 1 with θ(0) = 1; it vanishes exactly on
t + Λ.
-/

namespace New.CMLattice

open _root_.Submodule _root_.Complex _root_.ComplexConjugate _root_.Function _root_.GRHReadable.New.IsAppellHumbert

variable {d : ℕ} (C : CMLattice d)

/-- A function F is a section of degree n exactly when it is entire and, for every l in the lattice
Λ, F(z + l) = (χ(l)·exp(H(l, z) + H(l, l)/2))ⁿ·F(z), with χ the multiplier and H the hermitian form
of C. -/
lemma mem_sections_iff {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔ Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, ∀ z : ℂ, F (z + l) =
        (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * F z := by
  have h_factor (l z : ℂ) :
      (C.multiplier ^ n) l * cexp ((n • C.hermitianForm) l z + (n • C.hermitianForm) l l / 2) =
        (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n := by
    simp [mul_pow, ← exp_nsmul, mul_div_assoc]
  simp only [← h_factor]
  -- The right side is now the definition of the space of theta functions for `(n H, χ ^ n)`.
  exact Iff.rfl

/-- The degree a + 2b + 3c of a triple of exponents (a, b, c): the degree of the monomial
`New.CMLattice.monomialSection` of the triple as a section. -/
@[simp]
abbrev monomialDeg (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 * 2 + x.2.2 * 3

/-- The monomial θ^a·(σ²)^b·G^c of a triple of exponents (a, b, c).
Here σ is the sigma function of the lattice and G = `New.CMLattice.translatedYThetaCube` is the
entire function equal to yθ³ off t + Λ. The factors θ, σ², G are sections of degree 1, 2, 3. -/
@[local simp]
noncomputable def monomialSection (x : ℕ × ℕ × ℕ) : ℂ → ℂ :=
  C.θ ^ x.1 * ((C.σ ^ 2) ^ x.2.1 * C.translatedYThetaCube ^ x.2.2)

@[fun_prop]
lemma differentiable_monomialSection (e : ℕ × ℕ × ℕ) : Differentiable ℂ (C.monomialSection e) := by
  fun_prop [monomialSection, translatedYThetaCube]

/-- The triples (a, b, c) with c ≤ 1 and degree a + 2b + 3c = m. -/
def spanningExponents (m : ℕ) : Set (ℕ × ℕ × ℕ) := {e : ℕ × ℕ × ℕ | e.2.2 ≤ 1 ∧ monomialDeg e = m}

@[simp]
lemma mk_mem_spanningExponents {a b c m : ℕ} :
    (a, b, c) ∈ spanningExponents m ↔ c ≤ 1 ∧ monomialDeg (a, b, c) = m := Iff.rfl

end New.CMLattice

/-!
## Taylor series of x and y: Weierstrass equation and derivatives

The functions x (`New.CMLattice.translatedX`) and y (`New.CMLattice.translatedY`) are holomorphic
at `0`. Their Taylor series, moved to a field `K` along a ring homomorphism `ι : ℂ →+* K`
(`New.taylorVia`), satisfy the same identities as the functions.

* `New.CMLattice.taylorVia_curve_eq`: the Weierstrass equation `y² + a₁ x y = x³ + x`.
* `New.CMLattice.derivative_taylorVia_translatedX`,
  `New.CMLattice.derivative_taylorVia_translatedY`: `x' = 2 y + a₁ x` and
  `y' = 1 + 3 x² - a₁ y`.
-/

section FormalCurve

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K)

@[simp ↓]
lemma constantCoeff_taylorVia (f : ℂ → ℂ) : constantCoeff (taylorVia ι f) = ι (f 0) := by
  simp [taylorVia, ← coeff_zero_eq_constantCoeff_apply, taylorAtZero]

/-- The formal derivative of the Taylor series of `f` at `0`, moved to `K` along `ι`, is the Taylor
series of the derivative of `f`. -/
lemma derivative_taylorVia [CharZero K]
    (f : ℂ → ℂ) : d⁄dX K (taylorVia ι f) = taylorVia ι (deriv f) :=
  PowerSeries.ext fun n ↦ by simp [coeff_derivative, iteratedDeriv_succ', Nat.factorial, field]

/-- Functions that agree off `t + Λ` agree near `0`, so they have the same Taylor series at `0`. -/
lemma taylorAtZero_congr {f g : ℂ → ℂ} (hfg : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = g z) :
    taylorAtZero f = taylorAtZero g := by
  -- The complement of `t + Λ` is open and contains 0, so the derivatives at 0 agree.
  ext n
  simp [taylorAtZero, Set.EqOn.iteratedDeriv_of_isOpen (s := {z : ℂ | z + C.t ∉ C.Λ}) hfg
    C.isOpen_setOf_add_t_notMem n (show (0 : ℂ) + C.t ∉ C.Λ by simpa using C.t_notMem)]

variable [CharZero K]

/-- The Taylor series at `0` of `x = C.translatedX` and `y = C.translatedY`, moved to `K` along
`ι`, satisfy `x' = 2 y + a₁ x`. -/
@[simp]
lemma derivative_taylorVia_translatedX :
    d⁄dX K (taylorVia ι C.translatedX) =
      2 * taylorVia ι C.translatedY + PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX := by
  simp (disch := fun_prop) [funext C.deriv_translatedX, taylorVia, derivative_taylorVia, map_ofNat]

/-- The Taylor series at `0` of `x = C.translatedX` and `y = C.translatedY`, moved to `K` along
`ι`, satisfy `y' = 1 + 3 x² - a₁ y`. -/
@[simp]
lemma derivative_taylorVia_translatedY :
    d⁄dX K (taylorVia ι C.translatedY) =
      1 + 3 * taylorVia ι C.translatedX ^ 2 -
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedY := by
  have h_taylor : taylorAtZero (deriv C.translatedY) =
      taylorAtZero fun z : ℂ ↦ 1 + 3 * C.translatedX z ^ 2 - C.a₁ * C.translatedY z :=
    C.taylorAtZero_congr fun z hz ↦ C.deriv_translatedY_eq hz
  rw [derivative_taylorVia]
  simp (disch := fun_prop) [← neg_mul, h_taylor, taylorVia, sub_eq_add_neg, map_ofNat]

end New.CMLattice

end FormalCurve
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ConjugateCurve
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Galois conjugates of CM curves: conjugate sections, isogenies and translates of θ

Let `σ` be a field automorphism of `ℂ`, and let `C`, `C'` be CM data (`New.CMLattice`) with
`C'.a₁ = σ C.a₁`, so that their cubics y² + a₁xy = x³ + x are conjugate under `σ`. Write `θ`, `θ'`
for their theta functions, and `New.taylorVia σ f` for the Taylor series of `f` at 0 with `σ`
applied to its coefficients. The bare letter `σ` is the automorphism, while `C.σ` is the sigma
function of the lattice of `C`. For `σ ∈ Aut(ℂ/K)` with `K = ℚ(√-d)` (`quadInt d` is the image of
`𝓞_K` in `ℂ`, fixed by `σ`), a conjugate CM datum exists, and conjugation extends to isogenies and
to translates of `θ`; this is a step towards `New.CMLattice.complex_multiplication_theta`.

## Main definitions and results

* `New.thetaQuotient`: the quotient `θ' / σ θ` of power series, by which the theta functions differ.
* `New.taylorAtZero_monomialSection`, `New.exists_conjugate_section`: monomial sections, and hence
  all sections `f` of degree `m` of `C`, have conjugates with Taylor series `(θ' / σ θ) ^ m * σ f`;
  the second lemma transports points as well.
* `New.CMLattice.exists_galConjugate_of_g₂_g₃`, `New.CMLattice.galConjugate`: a lattice with the
  invariants `σ g₂`, `σ g₃` carries a CM datum with the number `σ a₁`, and one such datum is chosen.
* `New.CMLattice.thetaQuotient_eq_one`, `New.CMLattice.taylorAtZero_theta_eq_taylorVia`: for a CM
  datum `D` with invariant `σ a₁`, the Taylor series of the theta function is the conjugate of that
  of `θ`.
* `New.CMLattice.exists_taylorVia_twistedTranslate_theta`: when the lattice of `C` is `Ω 𝓞_K` and
  `S` is a finite subset of `K`, there is a period `v` of `D` such that, for all `s ∈ S`, the Taylor
  series of the translate by `s v` of the theta function of `D` is the conjugate of that of the
  translate of `θ` by `s Ω`.

Notions from other files:
* `New.CMLattice.θ`: The twisted translate (`twistedTranslate 1 u f` is
  `z ↦ exp(−π(zū + |u|²/2)/area Λ) f(z + u)`) of the sigma function `C.σ` by the point t of order
  two, normalised to 1 at 0; it vanishes exactly on t + Λ.
* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: The coordinates x(z) = ℘(z + t) − ℘(t)
  and y(z) = ½(℘′(z + t) − a₁x(z)) of the curve.
* `New.CMLattice.sections`: The sections of degree m: theta functions for the lattice Λ with
  hermitian form mH and multiplier χ^m, for the hermitian form H and multiplier χ of `θ`.
* `PeriodPair.IsIsogeny`: L.IsIsogeny M a N says that a maps the periods of L to those of M and that
  a·ā·area(L) = N·area(M).
* `New.CMLattice.monomialSection`: For j = (a, b, c), the section θ^a·(C.σ²)^b·G^c of degree
  a + 2b + 3c, with C.σ the sigma function and G = `New.CMLattice.translatedYThetaCube`.

## Relation to the literature

Part of a known result: Main theorem of complex multiplication for elliptic curves, soft form. See
`Lib.CM.ChowlaSelberg`. No reciprocity law is used: the conjugate lattice comes from uniformisation,
and points are matched by transporting sections.
-/

/-!
## Transport of sections and points to a conjugate curve

The series of `x` and `y` are conjugate because they solve the same differential system.
-/

namespace New

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.New.CMLattice _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule

variable {d d' : ℕ}

/-- The power series θ′/σθ: the Taylor series of the theta function of C' times the inverse of
the σ-conjugate of that of C. -/
noncomputable def thetaQuotient (C : CMLattice d) (σ : ℂ ≃+* ℂ) (C' : CMLattice d') : ℂ⟦X⟧ :=
  taylorAtZero C'.θ * (taylorVia σ C.θ)⁻¹

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.TorsionValues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of values of sections at torsion points

The file defines the value `torsionValue` at a point of a function with a degree `n` (the function
value times an exponential factor that depends on `n`), which is used for sections at torsion
points, and the property `HasIntegralValues`. For a prime `d ≡ 7 (mod 8)` the file shows that `a₁`
is integral, that `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points, and that monomials in `θ`, `σ²`
and the section `translatedYThetaCube` have integral torsion values. Here `translatedYThetaCube` is
`y θ³`, where `y` is the coordinate `translatedY` in the cubic `y² + a₁ x y = x³ + x`.

Notions from other files:
* `CMLattice d`: a lattice `Λ` with a point `t` of order two in `ℂ / Λ` and a coefficient `a₁` of
  its cubic. For `d ≠ 0` the lattice has complex multiplication by the integers of `ℚ(√-d)`.
* `σ` and `θ`: the sigma function of `Λ`, normalised so that twisted translation by a period
  multiplies it by a sign, and the theta function that vanishes exactly on `-t + Λ`.
* `twistedTranslate n v G`: the translate of a function `G` by `v`, multiplied by the exponential
  factor of `n` times the Hermitian form `H(l, z) = (π / area Λ) l̄ z`.
* `ιₚ`: the fixed embedding of `ℂ` into `ℂ_p` (`PadicPlace p`); integral means of norm at most `1`,
  that is, lying in `valRingCp p`, the set of elements of `ℂ_p` of norm at most `1`.

## Main definitions and results

* `New.CMLattice.torsionValue`, `New.CMLattice.HasIntegralValues`: the torsion value `G[u]` and the
  property that all of these are integral at torsion points.
* `New.CMLattice.norm_a₁_le_one`: `a₁` is integral, because `a₁ ^ 4 - 64` is a unit.
* `New.CMLattice.torsionValue_mul`, `New.CMLattice.torsionValue_comp_isogeny`,
  `New.CMLattice.torsionValue_twistedTranslate`: the rules for products, pull-backs and translates.
* `New.CMLattice.max_norm_torsionValue`: `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points.
* `New.CMLattice.hasIntegralValues_monomialSection`: monomials have integral torsion values.

## Relation to the literature

Known result: the Weber invariants of discriminant `-d` with `d ≡ 7 mod 8` are integral. Source:
Birch, *Weber's class invariants*.

Known result: the integrality of Siegel functions at torsion points. Source: Kubert and Lang,
*Modular Units*.
-/

/-! ## Integrality of the coefficient `a₁` -/

/-!
## Torsion values and their norms

The proof of `max_norm_torsionValue` rests on three facts: doubling raises the norm of the nonzero
pair `(θ[u]², σ[u]²)` to the fourth power, this norm depends only on `u` modulo `Λ`, and modulo
`Λ` the orbit of a torsion point under doubling is finite.
-/

section TorsionValues

open _root_.Complex _root_.ComplexConjugate
open scoped _root_.Real

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- `u` lies in `ℚ Λ`, that is, it represents a torsion point of `ℂ / Λ`. -/
def IsTorsion (u : ℂ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ n * u ∈ C.Λ

end New.CMLattice

end TorsionValues
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.EulerProduct
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

Up to a bounded error, the logarithm of the product is the sum of `a v * q ^ (-s)` over the primes
of degree one (`New.norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one`,
`New.sum_inv_minFac_sq_le_finrank`). Here `New.FinPlace K` is the type of nonzero primes of `𝓞 K`,
`q = v.q` is the absolute norm of `v`, and degree one means that `q` is prime.

Notions from other files:
* `New.locIdele v`: sends `x ∈ K_vˣ` to the finite idele with component `x` at `v` and `1`
  elsewhere; `New.uniformizer v` is a chosen uniformiser of the completion `K_v`.
* `Φ w` (class `New.PlaceEmbedding`): a chosen complex embedding of `K` inducing the infinite
  place `w`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Filter _root_.Topology _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.ContinuousAt _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

variable {a b} {l l' : ℂ}

attribute [local simp] _root_.GRHReadable.New.eulerProd_eq_exp
/-- For `‖a v‖ ≤ 1`, a finite set `Q` of primes and `P s = ∏ w ∈ Q, (1 - a w * q_w ^ (-s))`: `P` is
analytic at the real point `1`, `P 1 ≠ 0`, and for real `s > 1` setting the coefficients at `Q` to
zero multiplies the Euler product by `P s`. -/
lemma eulerProd_erase (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (Q : Finset (FinPlace K)) :
    let P (s : ℂ) : ℂ := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
    AnalyticAt ℝ (P ∘ ofReal) 1 ∧
    P 1 ≠ 0 ∧
    ∀ s > (1 : ℝ), eulerProd (indicator Qᶜ a) s = eulerProd a s * P s := by
  intro P
  have h_factor_ne {t : ℝ} (ht : 1 ≤ t) (w : FinPlace K) : 1 - a w * w.q ^ (-t : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using
      slitPlane_ne_zero (one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one ha ht w)
  have hP_analytic : AnalyticAt ℂ P 1 := by fun_prop (disch := simp)
  have hP_one : P 1 ≠ 0 := prod_ne_zero_iff.mpr fun w _ ↦ by simpa using h_factor_ne le_rfl w
  refine ⟨(hP_analytic.restrictScalars (𝕜' := ℂ)).comp_of_eq (ofRealCLM.analyticAt 1) (by simp),
    hP_one, fun s hs ↦ ?_⟩
  -- The two convergent products have the same factors outside `Q`, so their values differ by
  -- the quotient of the finite products over `Q`.
  let g (v : FinPlace K) : ℂ := (1 - Set.indicator Qᶜ a v * v.q ^ (-s : ℂ))⁻¹
  have h_erased : HasProd g (eulerProd (Set.indicator Qᶜ a) s) :=
    hasProd_eulerProd (fun v ↦ (norm_indicator_le_norm_self a v).trans (ha v)) hs
  have h_congr : HasProd g (eulerProd a s *
      ((∏ w ∈ Q, g w) / ∏ w ∈ Q, (1 - a w * w.q ^ (-s : ℂ))⁻¹)) :=
    (hasProd_eulerProd ha hs).congr_cofinite₀ (fun w _ ↦ inv_ne_zero (h_factor_ne hs.le w))
      fun w hw ↦ by simp [g, hw]
  -- At `Q` the new factors are `1` and the old ones have product `(P s)⁻¹`.
  have h_g_one : ∀ w ∈ Q, g w = 1 := fun w hw ↦ by simp [g, hw]
  rw [h_erased.unique h_congr, prod_eq_one h_g_one, prod_inv_distrib, one_div, inv_inv]

open _root_.Real

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

/-- Let `s` lie in the inertia group of `A` and let `n` be a unit of `A`. If `w ^ n = u` is a unit
of `A` fixed by `s`, then `s` fixes `w`. -/
lemma inertia_fixes_root_of_unit (hs : s ∈ inertiaGroup Γ A) {n : ℕ} (hn : A.valuation n = 1)
    {w u : Ω} (hw : w ^ n = u) (hu : A.valuation u = 1) (h_fix : s • u = u) :
    s • w = w := by
  -- `s • w / w` is an `n`-th root of unity congruent to `1`, and `n` is a unit, so it is `1`.
  subst hw
  have w_unit : A.valuation w = 1 := by simpa [show n ≠ 0 by aesop] using hu
  have root : (s • w / w) ^ n = 1 := by simp [div_pow, ← smul_pow', h_fix, show w ≠ 0 by aesop]
  exact eq_of_div_eq_one
    (eq_of_val_sub_lt_one hn root (one_pow n) (valuation_smul_div_sub_one_lt_one hs w_unit))

end Cohomology

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-! ### The tame theorem -/

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.AlgebraicValues
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Values of algebraic Hecke characters

An algebraic Hecke character of a number field `K` is a character of the finite ideles with open
kernel that is `∏ τ, τ x ^ (-n τ)` on `Kˣ`, for integers `n τ` indexed by the complex embeddings of
`K`. Over a CM field, a unitary Hecke character of suitable type becomes algebraic after a twist by
a half-integral power of the absolute value. This is applied to the base change `y ↦ μ (y / ȳ)` of a
character `μ` of `U(1)(𝔸)` with a weight, and to `υ |·| ^ (-1 / 2)`, with `υ` the splitting
character of the Weil data.

## Main definitions and results

* `New.AlgHeckeChar.exists_pow_eq_prod`, `New.AlgHeckeChar.norm_map_eq_sqrt_finIdeleAbs_zpow`,
  `New.AlgHeckeChar.norm_padic_eq_prod`, `New.AlgHeckeChar.conjugateBy`: powers, complex and
  `p`-adic absolute values and conjugates of the values of an algebraic Hecke character.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight.isHeckeOfType`: if `ν` has weight `e`, its base change has type `2 • e`.
* `New.AutChar.HasWeight.baseChangeAlgebraic`: this base change as an algebraic Hecke character.
* `New.AutChar.HasWeight.norm_map_eq_one`, `New.AutChar.HasWeight.norm_padic_eq_prod`: at a point
  `u` of `U(1)(𝔸)` with archimedean part `1`, the conjugates of the value `μ u` of a character of
  weight `e` have modulus `1`, and its absolute value under `ι : ℂ →+* ℂ_[p]` is
  `∏ τ, ‖u_τ‖ ^ (-e τ)`, with `u_τ` the component of `u` at the prime induced by `ι ∘ Φ τ`.
* `New.WeilData.chiFinAlgebraic`: the character `υ |·|^{-1/2}` as an algebraic Hecke character.

Notions from other files:
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.adeleExtension` σ: the extension of an embedding σ of E into `ℂ_[p]` to the finite adeles,
  through the prime that σ induces.

## Relation to the literature

Known result: the values of characters of type A₀. Source: A. Weil, On a certain type of characters
of the idèle-class group of an algebraic number-field (1956).
-/

noncomputable section

namespace New

/-!
## Values of algebraic Hecke characters

An element `θ` of `New.AlgHeckeChar K` is a pair of a character `θ.val.fst` of the finite ideles
with open kernel and exponents `n τ = θ.val.snd.toAdd τ`, one for each complex embedding `τ` of `K`,
such that the character is `∏ τ, τ x ^ (-n τ)` on `Kˣ`.
-/

namespace AlgHeckeChar

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset

variable {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) (y : (𝔸f K)ˣ)

/-- Let `θ` be an algebraic Hecke character with exponents `n τ` and `y` a finite idele. There are
`N > 0` and `γ` in `Kˣ` such that `y ^ N / γ` is a unit at all finite places and
`θ(y) ^ N = ∏ τ, τ γ ^ (-n τ)`. This is the key step in Weil's proof that characters of type A₀
take algebraic values on finite ideles. -/
theorem exists_pow_eq_prod :
    ∃ N > (0 : ℕ), ∃ γ : Kˣ,
      y ^ N / principalIdele γ ∈ idelesUnitOff ∅ ∧
      (θ.val.fst y : ℂ) ^ N = ∏ τ : K →+* ℂ, τ γ ^ (-θ.val.snd.toAdd τ) := by
  -- The principal ideles and the units in the kernel generate an open subgroup `H` of finite index.
  obtain ⟨h_open, (h_principal : ∀ x : Kˣ, (θ.val.fst (principalIdele x) : ℂ) =
      ∏ τ : K →+* ℂ, τ x ^ (-θ.val.snd.toAdd τ))⟩ := θ.property
  let H : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ (θ.val.fst.ker ⊓ idelesUnitOff ∅)
  have h_fin : H.FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen H
      (Subgroup.isOpen_mono le_sup_right (h_open.inter (isOpen_idelesUnitOff ∅)))
      fun x _ ↦ Subgroup.mem_sup_left ⟨x, rfl⟩
  obtain ⟨_, ⟨γ, rfl⟩, u, ⟨hu_ker, hu_unit⟩, h_eq⟩ : ∃ a ∈ principalIdele.range,
      ∃ u ∈ θ.val.fst.ker ⊓ idelesUnitOff ∅, a * u = y ^ H.index :=
    Subgroup.mem_sup.1 (H.pow_index_mem y)
  refine ⟨H.index, h_fin.index_ne_zero.pos, γ, ?_, ?_⟩
  · rwa [← h_eq, mul_div_cancel_left]
  · rw [← Units.val_pow_eq_pow_val, ← map_pow, ← h_eq, map_mul,
      show θ.val.fst u = 1 from hu_ker, mul_one, h_principal]

/-- Let `γ` in `Kˣ` and the finite idele `y` be such that `y ^ N / γ` is a unit at all finite
places. Then the moduli of the conjugates `σ (τ γ)` have product `|y| ^ (-N)`, where `|y|` is the
norm of `y` and `τ` runs over the embeddings of `K`. This is the product formula for `γ`. -/
theorem prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow {N : ℕ} {γ : Kˣ}
    (h_unit : y ^ N / principalIdele γ ∈ idelesUnitOff ∅) (σ : ℂ →+* ℂ) :
    ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ = (finIdeleAbs y ^ N)⁻¹ := by
  have h_one : finIdeleAbs (y ^ N / principalIdele γ) = 1 := ideleAbs_finIdeleIncl_eq_one h_unit
  have h_prod : ∏ τ : K →+* ℂ, τ γ = (Algebra.norm ℚ γ.val : ℚ) :=
    ((RingHom.equivRatAlgHom K ℂ).prod_comp (· γ.val)).trans
      (Algebra.norm_eq_prod_embeddings ℚ ℂ γ.val).symm
  rw [← map_pow, ← div_mul_cancel (y ^ N) (principalIdele γ), map_mul, h_one, one_mul,
    finIdeleAbs_principalIdele, ← norm_prod, ← map_prod, h_prod]
  simp

/-- Let `K` be a CM field and `θ` an algebraic Hecke character whose exponents satisfy
`n τ + n τ̄ = j` for all `τ`. Then every conjugate `σ (θ y)` of a value has modulus `|y| ^ (j / 2)`,
where `|y|` is the norm of the finite idele `y`. -/
theorem norm_map_eq_sqrt_finIdeleAbs_zpow [IsCMField K] {j : ℤ}
    (hj : ∀ τ : K →+* ℂ, θ.val.snd.toAdd τ + θ.val.snd.toAdd (star τ) = j) (σ : ℂ →+* ℂ) :
    ‖σ (θ.val.fst y)‖ = √(finIdeleAbs y) ^ j := by
  -- The embeddings `σ τ` and `σ τ̄` are complex conjugate. So the square of the modulus of
  -- `σ (θ(y) ^ N)` is `∏ τ, |σ τ γ| ^ (-j)`, and `∏ τ, |σ τ γ|`, the modulus of the norm of `γ`, is
  -- `|y| ^ (-N)` by the product formula.
  obtain ⟨N, hN, γ, h_unit, h_pow⟩ : ∃ N > (0 : ℕ), ∃ γ : Kˣ,
      y ^ N / principalIdele γ ∈ idelesUnitOff ∅ ∧
      (θ.val.fst y : ℂ) ^ N = ∏ τ : K →+* ℂ, τ γ ^ (-θ.val.snd.toAdd τ) :=
    θ.exists_pow_eq_prod y
  have h_conj (τ : K →+* ℂ) : ‖σ (star τ γ)‖ = ‖σ (τ γ)‖ := by
    rw [show star τ γ = τ (star γ.val) from (map_star_complex τ γ).symm, ← σ.comp_apply,
      map_star_complex, norm_star, σ.comp_apply]
  have h_norm : ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ = (finIdeleAbs y ^ N)⁻¹ :=
    prod_norm_map_embeddings_eq_inv_finIdeleAbs_pow y h_unit σ
  have h_value : ‖σ (θ.val.fst y)‖ ^ N = ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ ^ (-θ.val.snd.toAdd τ) := by
    simp [← norm_pow, ← map_pow, h_pow]
  have h_value_conj :
      ‖σ (θ.val.fst y)‖ ^ N = ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ ^ (-θ.val.snd.toAdd (star τ)) := by
    rw [h_value, ← Equiv.prod_comp (Function.Involutive.toPerm star star_involutive)]
    simp only [Function.Involutive.coe_toPerm, h_conj]
  -- It is enough to compare the powers with exponent `N * 2`.
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (mul_ne_zero hN.ne' two_ne_zero)).1 ?_
  calc ‖σ (θ.val.fst y)‖ ^ (N * 2)
    _ = ∏ τ : K →+* ℂ, ‖σ (τ γ)‖ ^ (-j) := by
      rw [pow_mul, sq]
      nth_rw 1 [h_value]
      rw [h_value_conj, ← prod_mul_distrib]
      exact prod_congr rfl fun τ _ ↦ by rw [← zpow_add₀ (by simp), ← neg_add, hj]
    _ = finIdeleAbs y ^ ((N : ℤ) * j) := by
      rw [prod_zpow, h_norm, inv_zpow', neg_neg, zpow_mul, zpow_natCast]
    _ = (√(finIdeleAbs y) ^ j) ^ (N * 2) := by
      rw [← zpow_natCast (_ ^ j), zpow_comm, zpow_natCast, pow_mul',
        Real.sq_sqrt (show 0 ≤ finIdeleAbs y from ideleAbs_pos.le), zpow_mul, zpow_natCast]

/-- Let `θ` be an algebraic Hecke character with exponents `n τ`, and let `ι : ℂ →+* ℂ_[p]`. Then
`‖ι (θ y)‖ = ∏ τ, ‖y_τ‖ ^ (-n τ)`, where `y_τ` is the image in `ℂ_[p]` of the component of the
finite idele `y` at the prime induced by `ι ∘ τ`. -/
theorem norm_padic_eq_prod {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    ‖ι (θ.val.fst y)‖ =
      ∏ τ : K →+* ℂ, ‖adeleExtension (ι.comp τ) y.val‖ ^ (-θ.val.snd.toAdd τ) := by
  obtain ⟨N, hN, γ, h_unit, (h_pow : (θ.val.fst y : ℂ) ^ N =
      ∏ τ : K →+* ℂ, τ γ ^ (-θ.val.snd.toAdd τ))⟩ := θ.exists_pow_eq_prod y
  have h_norm (τ : K →+* ℂ) : ‖ι (τ γ)‖ = ‖adeleExtension (ι.comp τ) y.val‖ ^ N := by
    -- `y ^ N / γ` is a unit at the prime induced by `ι ∘ τ`.
    have h_val : ‖adeleExtension (ι.comp τ) (y ^ N / principalIdele γ).val‖ =
        ‖adeleExtension (ι.comp τ) 1‖ :=
      (norm_adeleExtension_eq_iff _ _).2
        (by simpa using mem_idelesUnitOff.1 h_unit _ (Set.notMem_empty _))
    rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
      ← div_mul_cancel (y ^ N) (principalIdele γ), Units.val_mul, map_mul, norm_mul, h_val]
    simp
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) hN.ne').1 ?_
  calc ‖ι (θ.val.fst y)‖ ^ N
    _ = ∏ τ : K →+* ℂ, ‖ι (τ γ)‖ ^ (-θ.val.snd.toAdd τ) := by simp [← norm_pow, ← map_pow, h_pow]
    _ = (∏ τ : K →+* ℂ, ‖adeleExtension (ι.comp τ) y.val‖ ^ (-θ.val.snd.toAdd τ)) ^ N := by
      simp only [h_norm, ← zpow_natCast, zpow_comm _ (N : ℤ), prod_zpow]

/-- If the finite idele `y` is a unit at all primes above `p`, then the value `θ y` of an algebraic
Hecke character is a unit at `ι : ℂ →+* ℂ_[p]`. -/
theorem norm_padic_eq_one {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (hy : ∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → Valued.v (y.val w) = 1) :
    ‖ι (θ.val.fst y)‖ = 1 := by
  have h_unit (τ : K →+* ℂ) :
      ‖adeleExtension (ι.comp τ) y.val‖ = ‖adeleExtension (ι.comp τ) 1‖ :=
    (norm_adeleExtension_eq_iff _ _).2 (by simpa using hy _ (natCast_mem_placeOfEmb _))
  simp [θ.norm_padic_eq_prod y ι, h_unit]

end AlgHeckeChar

/-! ## Algebraic characters from unitary Hecke characters of a CM field -/

section ToAlgebraic

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Real _root_.GRHReadable.New.Variety

-- `Type _`: the algebraic characters need `E : Type`, the lemma on `finPart` has any universe.
variable {E : Type _} [Field E] [CMType E] {ψ : (𝔸f E)ˣ →* ℂˣ} {m : (E →+* ℂ) → ℤ} {k : ℤ}

/-- Let `Φ w` be the embedding of the CM type at an infinite place `w`. Suppose that
`m (Φ w) + m (Φ̄ w) = k` for every `w` and that the character `ψ` of the finite ideles is the finite
part of a Hecke character of type `m (Φ w) - m (Φ̄ w)`. This is the algebraic Hecke character
`ψ |·| ^ (k / 2)` of infinity type `m`. -/
def IsHeckeOfType.toAlgebraic
    (hk : ∀ w : NumberField.InfinitePlace E, m (Φ w) + m (star (Φ w)) = k)
    (H : IsHeckeOfType ψ fun w : NumberField.InfinitePlace E ↦ m (Φ w) - m (star (Φ w))) :
    AlgHeckeChar E where
  val :=
    (ψ *
        MonoidHom.toHomUnits (G := (𝔸f E)ˣ) (M := ℂ)
          { toFun a := √(finIdeleAbs a)
            map_one' := by simp
            -- Without `id (…)`, `simp` cannot evaluate this homomorphism below.
            map_mul' := id (by simp [finIdeleAbs]) } ^ k,
      Multiplicative.ofAdd m)
  property := by
    obtain ⟨h_open, h_principal⟩ := H
    refine ⟨?_, fun x ↦ ?_⟩
    · -- The kernel contains the open group `ψ.ker ⊓ idelesUnitOff ∅`, as `finIdeleAbs` is `1` on
      -- `idelesUnitOff ∅`.
      refine (ψ.ker ⊓ idelesUnitOff ∅).isOpen_mono (fun y hy ↦ ?_)
        (h_open.and (isOpen_idelesUnitOff _))
      obtain ⟨hy_ker, hy_unit⟩ := hy
      ext
      simp [show ψ y = 1 from hy_ker,
        show finIdeleAbs y = 1 from ideleAbs_finIdeleIncl_eq_one hy_unit]
    · -- For `z = Φ w x` and `k = a + b`, from `z * conj z = ‖z‖ ^ 2` we get
      -- `(z / ‖z‖) ^ (a - b) * ‖z‖ ^ (a + b) = z ^ a * conj z ^ b`.
      have h_place (w : NumberField.InfinitePlace E) :
          (Φ w x / ‖Φ w x‖) ^ (m (Φ w) - m (star (Φ w))) * ‖Φ w x‖ ^ k =
            Φ w x ^ m (Φ w) * starRingEnd ℂ (Φ w x) ^ m (star (Φ w)) := by
        simp [← hk w, div_zpow, zpow_add₀, zpow_sub₀, field, ← mul_zpow, mul_conj', sq]
      -- On `Eˣ` the value of `ψ` is given by its type, that of `finIdeleAbs` by the product
      -- formula.
      have h_psi := eq_inv_of_mul_eq_one_left (h_principal x)
      have h_sqrt : √|(Algebra.norm ℚ (x : E) : ℝ)| =
          ∏ w : NumberField.InfinitePlace E, ‖Φ w x‖ := by
        simp [abs_norm_eq_prod_norm_sq, sqrt_prod]
      -- After inverting both sides we compare products over the infinite places.
      simp [h_psi, h_sqrt, prod_embeddings_eq_prod_pairs, ← prod_zpow, ← mul_inv,
        ← prod_mul_distrib, h_place]

/-- At the idele `locIdele w x` (equal to `x` at `w` and `1` elsewhere), the value of
`ψ |·| ^ (k / 2)` is `ψ x` times the power `k` of the square root of `|x|_w`. The logarithm of the
valuation of `x` is minus its order, so `|x|_w = q_w ^ log (v x)`, where `q_w = w.q` is the size of
the residue field at `w`. -/
@[simp]
lemma IsHeckeOfType.toAlgebraic_locIdele
    (hk : ∀ w : NumberField.InfinitePlace E, m (Φ w) + m (star (Φ w)) = k)
    (H : IsHeckeOfType ψ fun w : NumberField.InfinitePlace E ↦ m (Φ w) - m (star (Φ w)))
    (w : FinPlace E) (x : (LocField w)ˣ) :
    ((H.toAlgebraic hk).val.fst (locIdele w x)).val =
      ψ (locIdele w x) * √w.q ^ (k * (Valued.v x.val).log) := by
  simp [toAlgebraic, norm_locField_eq_q_zpow, sqrt_eq_rpow, zpow_mul', ← rpow_zpow_comm]

/-- If the unitary Hecke character `χ` is `z ↦ ∏ w, (z w / ‖z w‖) ^ n w` at infinity, its finite
part has type `n`: it has open kernel and is inverse to `∏ w, (Φ w x / ‖Φ w x‖) ^ n w` on `Eˣ`. Here
`E` is a CM field and `Φ w` is the complex embedding that the CM type chooses to induce the infinite
place `w`. -/
lemma HeckeChar.isHeckeOfType_finPart {n : NumberField.InfinitePlace E → ℤ} (χ : HeckeChar E)
    (h_inf : ∀ z : (NumberField.InfinitePlace E → ℂ)ˣ,
      χ.val (Units.map (MonoidHom.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) z) =
        ∏ w : NumberField.InfinitePlace E, (z.val w / ‖z.val w‖) ^ n w) :
    IsHeckeOfType χ.finPart n := by
  refine ⟨χ.finPart.ker.isOpen_of_mem_nhds (g := 1) ?_, fun x ↦ ?_⟩
  · -- A continuous character of a nonarchimedean group is trivial near `1`.
    let χf : (𝔸f E)ˣ →ₜ* Circle :=
      χ.val.comp
        ⟨Units.map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)), .units_map _ (.prodMk_right _)⟩
    refine (char_eventually_eq_one _ χf.continuous_toFun).mono fun y hy ↦ Units.ext ?_
    show (χf y : ℂ) = 1
    exact congrArg Subtype.val hy
  · -- `χ` is trivial on the principal idele of `x`, the product of its finite and infinite parts.
    let a : (𝔸 E)ˣ := .map (.inr (NumberField.InfinitePlace E → ℂ) (𝔸f E)) (principalIdele x) *
      .map (.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) (x.map (.pi fun w ↦ Φ w))
    -- It is the image of `x` in the adeles.
    have h_one : χ.val a = 1 := χ.property a ⟨x.val, by aesop⟩
    simpa [a, h_inf, Circle.ext_iff, HeckeChar.finPart] using h_one

end ToAlgebraic

/-! ## Characters of U(1) with a weight -/

namespace AutChar.HasWeight

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.Variety

section BaseChangeType

variable {E : Type*} [Field E] [CMType E] {e : InfinitePlace E → ℤ} {ν : AutChar E}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- At infinity the base change `x ↦ ν (x / x̄)` of a character `ν` of weight `e` is
`z ↦ ∏ w, (z w / ‖z w‖) ^ (2 * e w)`. -/
lemma baseChange_apply_inf [h : ν.HasWeight e ψ] (z : (NumberField.InfinitePlace E → ℂ)ˣ) :
    ν.baseChange.val (Units.map (MonoidHom.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) z) =
      ∏ w : NumberField.InfinitePlace E, (z.val w / ‖z.val w‖) ^ (2 • e) w := by
  -- The idele `z / z̄` has finite part `1`, so only the factors at infinity remain, and
  -- `z / z̄ = (z / |z|) ^ 2`.
  set x : (𝔸 E)ˣ := Units.map (MonoidHom.inl (NumberField.InfinitePlace E → ℂ) (𝔸f E)) z with hx
  have h_fin : (divStar x : 𝔸 E).snd ∈ Ô E := by simp [hx, coe_divStar]
  rw [show (ν.baseChange.val x : ℂ) = ν.val (divStar x) from rfl, h.apply_eq _ h_fin]
  suffices h_factor : ∀ v : NumberField.InfinitePlace E,
      z.val v * (starRingEnd ℂ (z.val v))⁻¹ = (z.val v / ‖z.val v‖) ^ 2 by
    simp [hx, coe_divStar, zpow_mul, ← OneMemClass.one_def, h_factor]
  exact fun v ↦ by grind [Complex.mul_conj', (z.isUnit.apply v).ne_zero]

/-- If the character `ν` of `U(1)(𝔸)` has weight `e` and tame part `ψ`, then the restriction of
`x ↦ ν (x / x̄)` to the finite ideles of `E` is the finite part of a Hecke character of type
`2 e`. -/
lemma isHeckeOfType [h : ν.HasWeight e ψ] : IsHeckeOfType ν.baseChange.finPart (2 • e) :=
  ν.baseChange.isHeckeOfType_finPart h.baseChange_apply_inf

end BaseChangeType

variable {E : Type} [Field E] [CMType E] {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

open scoped _root_.Classical in
/-- The base change `y ↦ μ (y / ȳ)` of a character `μ` of `U(1)(𝔸)` of weight `e`, on finite
ideles, as an algebraic Hecke character: its exponents are `e` on the CM type and `-e` on its
conjugate. -/
def baseChangeAlgebraic (h : μ.HasWeight e ψ) : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 0)
    (m := fun σ : E →+* ℂ ↦
      if σ = Φ (InfinitePlace.mk σ) then e (InfinitePlace.mk σ) else -e (InfinitePlace.mk σ))
    (by simp)
    (μ.baseChange.isHeckeOfType_finPart fun z ↦ by simp [h.baseChange_apply_inf z, two_mul])

/-- For a character `μ` of weight `e`, the algebraic Hecke character `h.baseChangeAlgebraic`, which
is the base change of `μ` on finite ideles, has the exponent `e w` at the embedding `Φ w` of the CM
type and `-e w` at its conjugate. -/
lemma baseChangeAlgebraic_exponent (h : μ.HasWeight e ψ) (w : InfinitePlace E) :
    h.baseChangeAlgebraic.val.snd.toAdd (Φ w) = e w ∧
    h.baseChangeAlgebraic.val.snd.toAdd (star (Φ w)) = -e w := by
  simp [baseChangeAlgebraic, IsHeckeOfType.toAlgebraic]

/-- Let `μ` have weight `e` and tame part `ψ`. If `u` in `U(1)(𝔸)` has archimedean part `1`, then
its finite part is `y / ȳ` for a finite idele `y`, and `μ u` is the value at `y` of the base change
of `μ`. -/
lemma exists_baseChangeAlgebraic_apply_eq (h : μ.HasWeight e ψ) (u : unitary (𝔸 E))
    (hu : (u : 𝔸 E).fst = 1) :
    ∃ y : (𝔸f E)ˣ,
      (u : 𝔸 E).snd = y.val * star (y⁻¹).val ∧
      (h.baseChangeAlgebraic.val.fst y : ℂ) = μ.val u := by
  obtain ⟨y, hy⟩ := exists_snd_div_divStar_finIdeleIncl_eq_one u
  have h_fst : ((u / divStar (finIdeleIncl y) : unitary (𝔸 E)) : 𝔸 E).fst = 1 := by
    simp [div_eq_mul_inv, ← map_inv, hu, coe_divStar, finIdeleIncl]
  obtain rfl : u = divStar (finIdeleIncl y) := div_eq_one.1 (Subtype.ext (Prod.ext h_fst hy))
  refine ⟨y, rfl, ?_⟩
  simp [baseChangeAlgebraic, IsHeckeOfType.toAlgebraic, HeckeChar.finPart,
    baseChange_apply_coe_toFun]

/-- Let `μ` have weight `e` and tame part `ψ`. If `u` in `U(1)(𝔸)` has archimedean part `1`, then
`|σ (μ u)| = 1` for every ring homomorphism `σ : ℂ → ℂ`. -/
lemma norm_map_eq_one [h : μ.HasWeight e ψ] (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).fst = 1)
    {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (σ : F) :
    ‖σ (μ.val u)‖ = 1 := by
  obtain ⟨y, -, h_val⟩ := h.exists_baseChangeAlgebraic_apply_eq u hu
  have h_sum (τ : E →+* ℂ) : h.baseChangeAlgebraic.val.snd.toAdd τ +
      h.baseChangeAlgebraic.val.snd.toAdd (star τ) = 0 := by
    obtain ⟨h_pos, h_neg⟩ := h.baseChangeAlgebraic_exponent (InfinitePlace.mk τ)
    obtain h_eq | h_eq : Φ (InfinitePlace.mk τ) = τ ∨ star (Φ (InfinitePlace.mk τ)) = τ :=
      InfinitePlace.mk_eq_iff.1 (mk_Φ _) <;>
    · rw [← h_eq]
      simp [h_pos, h_neg]
  simpa [h_val] using h.baseChangeAlgebraic.norm_map_eq_sqrt_finIdeleAbs_zpow y h_sum (σ : ℂ →+* ℂ)

/-- Let `μ` have weight `e` and tame part `ψ`, let `ι : ℂ →+* ℂ_[p]`, and let `u` in `U(1)(𝔸)` have
archimedean part `1`. Then `‖ι (μ u)‖ = ∏ τ, ‖u_τ‖ ^ (-e τ)` over the infinite places `τ`, where
`u_τ` is the image in `ℂ_[p]` of the finite part of `u` at the prime induced by `ι ∘ Φ τ`, with `Φ`
the CM type. -/
lemma norm_padic_eq_prod {p : ℕ} [Fact p.Prime] (h : μ.HasWeight e ψ) (ι : ℂ →+* ℂ_[p])
    (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).fst = 1) :
    ‖ι (μ.val u)‖ =
      ∏ τ : InfinitePlace E, ‖adeleExtension (ι.comp (Φ τ)) (u : 𝔸 E).snd‖ ^ (-e τ) := by
  obtain ⟨y, h_snd, h_val⟩ := h.exists_baseChangeAlgebraic_apply_eq u hu
  rw [← h_val, AlgHeckeChar.norm_padic_eq_prod, prod_embeddings_eq_prod_pairs, h_snd]
  refine prod_congr rfl fun w _ ↦ ?_
  obtain ⟨h_pos, h_neg⟩ := h.baseChangeAlgebraic_exponent w
  -- The conjugate embedding reads `y` at the conjugate prime.
  have h_emb : ι.comp (star (Φ w)) = (ι.comp (Φ w)).comp (starRingEnd E) := by
    ext x
    simp [starRingEnd_apply (R := E)]
  have h_star : adeleExtension (ι.comp (Φ w)) (star (y⁻¹).val) =
      (adeleExtension (ι.comp (star (Φ w))) y.val)⁻¹ := by
    rw [adeleExtension_star, h_emb, map_units_inv]
  rw [map_mul, h_star, norm_mul, norm_inv, mul_zpow, inv_zpow', h_pos, h_neg]

end AutChar.HasWeight

/-! ## The character `υ |·| ^ (-1 / 2)` on finite ideles -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Analyticity at 1 of L-functions of nontrivial Hecke characters

This file proves that partial Hecke `L`-functions `New.eulerProd (heckeCoeff ψ S)` of nontrivial
characters extend analytically to `s = 1`. Here `ψ` satisfies `New.IsHeckeOfType ψ n`, `S` is a
finite set of primes, and only real `s ≥ 1` is treated. The file combines the theta-sum estimate
of `Lib.ClassField.HeckeL.IdelicThetaSum` with the finite-place half of Tate's thesis. This yields
three results: analyticity at `1`, a prime density statement and, for `ψ ^ 2 ≠ 1`, nonvanishing
on `[1, ∞)`. Valuations are multiplicative: `v x ≤ 1` means integral.

## Main definitions and results

* `New.IsHeckeOfType.integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul`: the integral of `f ψ |·| ^ s`
  over the finite ideles is the partial `L`-function of `ψ` times a volume;
  `New.IsHeckeOfType.tate_integral` adds that this volume is nonzero.
* `New.IsHeckeOfType.exists_analyticAt_one_eulerProd`: for `ψ ≠ 1` the partial `L`-function extends
  analytically to a neighbourhood of `1`.
* `New.IsHeckeOfType.exists_hasPrimeDensity`: for `ψ ≠ 1` the partial `L`-function is continuous on
  `[1, ∞)`, and the values of `ψ` have mean `-m` over the primes of degree one, for some natural
  number `m`.
* `New.IsHeckeOfType.eulerProd_ne_zero`: for `ψ ^ 2 ≠ 1` the partial `L`-function has no zero on
  `[1, ∞)`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity. `New.ZetaIntegral.ideleModule`: the module of an idele.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.
  `New.ZetaIntegral.adelicTent r d`: a tent of radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.eulerProd`: The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with
  `q = v.q` the norm of `v`, as a function of real `s > 1`; at `s = 1` it is the limit from the
  right, if that exists.
* `New.IsHeckeOfType ψ n`: the character `ψ` of the finite ideles is the finite part of a Hecke
  character of type `n`: its kernel is open and `ψ x * ∏_w (Φ_w x / |Φ_w x|) ^ (n w) = 1` on `Kˣ`.
* `New.heckeCoeff ψ S`: the function on finite places sending `v ∉ S` to the value of `ψ` at the
  local idele of the chosen uniformiser at `v`, and `v ∈ S` to `0`.

## Relation to the literature

Known result: Hecke L-functions with Euler product, continuation to s = 1, non-vanishing and prime
densities. Only real s is treated, and a non-trivial character of integral angular type is continued
to a neighbourhood of 1 from Tate's integral by a Riemann sum instead of Poisson summation.
Non-vanishing is proved only when the square of the character is non-trivial, and densities are
taken over primes of degree one, with bounded error. Source: J. Tate, Fourier analysis in number
fields and Hecke's zeta-functions, 1950, in Cassels–Fröhlich ch. XV, §4.4–4.5; J. Milne, Class Field
Theory, VI 4.8–4.9 (finite order); S. Lang, Algebraic Number Theory (non-vanishing); Titchmarsh,
Theory of the Riemann zeta-function, §2.11 (the Riemann-sum continuation is Müntz's formula over ℚ).
-/

noncomputable section

section HeckeContinuation

open _root_.NumberField _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Function _root_.IsDedekindDomain

namespace New

variable {K : Type*} [Field K] [NumberField K] {ψ : (𝔸f K)ˣ →* ℂˣ}

/-- If `ψ` is unramified at `w`, its value at the local idele of `x` is its value at the uniformiser
raised to the order `-log (v x)` of `x`. -/
lemma CharUnramifiedAt.apply_locIdele_eq_zpow {w : FinPlace K} (hψ : CharUnramifiedAt ψ w)
    (x : (LocField w)ˣ) :
    ψ (locIdele w x) = ψ (locIdele w (uniformizer w)) ^ (-(v x.val).log) := by
  have h_unit : v (x * uniformizer w ^ (v x.val).log).val = 1 := by
    simp [WithZero.exp_neg]
  simpa [← div_eq_one] using hψ (x * uniformizer w ^ (v x.val).log) h_unit

namespace IsHeckeOfType

variable [PlaceEmbedding K] {n : InfinitePlace K → ℤ} {S : Set (FinPlace K)}
  (h : IsHeckeOfType ψ n) (hS : S.Finite)

attribute [local fun_prop] Continuous.rpow_const

open _root_.NumberField.mixedEmbedding (mixedSpace)

/-- Finite integral of a difference, for a Mellin-type integrand. Let `N > 0` and suppose that
`|θ₁ a - θ₂ a| ≤ C * N a ^ δ * (|φ₁ a| + |φ₂ a|)` for all `a`, and that `u * φ₁ * N ^ (σ + δ)` and
`u * φ₂ * N ^ (σ + δ)` are integrable. Then `u * (θ₁ - θ₂) * N ^ σ` has finite integral. -/
theorem _root_.GRHReadable.MeasureTheory.hasFiniteIntegral_mul_sub_mul_rpow_of_abs_sub_le
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {N : G → ℝ} (hN_pos : ∀ a : G, 0 < N a)
    {u : G → ℂ} {θ₁ θ₂ φ₁ φ₂ : G → ℝ} {C δ σ : ℝ}
    (h₁ : Integrable (fun a : G ↦ u a * φ₁ a * (N a ^ (σ + δ) : ℝ)) μ)
    (h₂ : Integrable (fun a : G ↦ u a * φ₂ a * (N a ^ (σ + δ) : ℝ)) μ)
    (h_le : ∀ a : G, |θ₁ a - θ₂ a| ≤ C * N a ^ δ * (|φ₁ a| + |φ₂ a|)) :
    HasFiniteIntegral (fun a : G ↦ u a * ((θ₁ a : ℂ) - θ₂ a) * (N a ^ σ : ℝ)) μ := by
  refine ((h₁.norm.add h₂.norm).const_mul C).hasFiniteIntegral.mono' (.of_forall fun a ↦ ?_)
  have h_norm (x τ : ℝ) : ‖u a * x * (N a ^ τ : ℝ)‖ = ‖u a‖ * |x| * N a ^ τ := by
    simp [abs_of_pos (Real.rpow_pos_of_pos (hN_pos a) τ)]
  calc ‖u a * ((θ₁ a : ℂ) - θ₂ a) * (N a ^ σ : ℝ)‖
      = ‖u a‖ * |θ₁ a - θ₂ a| * N a ^ σ := by rw [← Complex.ofReal_sub, h_norm]
    _ ≤ ‖u a‖ * (C * N a ^ δ * (|φ₁ a| + |φ₂ a|)) * N a ^ σ := by
        gcongr
        exacts [Real.rpow_nonneg (hN_pos a).le σ, h_le a]
    _ = C * (‖u a * φ₁ a * (N a ^ (σ + δ) : ℝ)‖ + ‖u a * φ₂ a * (N a ^ (σ + δ) : ℝ)‖) := by
        rw [h_norm, h_norm, Real.rpow_add (hN_pos a)]
        ring

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace PadicTest

/-- The natural isomorphism O_C ⊗_{A_inf} W(S^♭) ≅ S of O_C-algebras on p-adic tests S, induced
by Fontaine's map θ. -/
def thetaIso : tilt ⋙ wittFunctor ⋙ algBaseChange OC ≅ algFunctor :=
  isoOfAppBijective
    ((baseChangeTranspose (tilt ⋙ wittFunctor) algFunctor).invFun
      { app c :=
          ofHom
            { toRingHom := fontaineTheta c.ProdRing p,
              commutes' := fontaineTheta_map_tiltMap c.structureMap }
        naturality _ _ f := ext_apply (fontaineTheta_map_tiltMap f.toRingHom) })
    fun c ↦ by
      constructor
      · -- As `theta` is onto, every element is some `1 ⊗ x`. If `θ x = 0` then `x = ξ • y`
        -- (`ker_theta`), and `1 ⊗ ξ • y = θ ξ • (1 ⊗ y) = 0`.
        refine (injective_iff_map_eq_zero _).mpr
          ((mk_surjective _ _ _ theta_surjective).forall.mpr ?_)
        intro x hx
        obtain ⟨y, rfl⟩ : xi.map (algebraMap OFlat (PreTilt c.ProdRing p)) ∣ x :=
          mem_span_singleton.mp (c.ker_theta.le ((one_smul OC _).symm.trans hx))
        -- `erw`: the base change of the Witt functor of the tilt is `OC ⊗ W(c.TiltRing)` only after
        -- unfolding.
        erw [map_smul _ xi, ← algebraMap_smul OC, theta_xi, zero_smul]
        rfl
      · -- θ is onto, as the ring is absolutely integrally closed and p-complete
        intro z
        obtain ⟨x, hx⟩ :=
          fontaineTheta_surjective_of_isAbsIntegrallyClosed (p := p) (R := c.ProdRing) z
        exact ⟨1 ⊗ₜ x, (one_smul OC _).trans hx⟩

end PadicTest

end TestProperties

/-! ## Maps into the tilt and full faithfulness of tilting -/

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Period end GRHReadable.New.Period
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

/-!
## The zeroth Witt coefficient and p-torsion-freeness

An O^♭-algebra b is an algebra over A_inf = W(O^♭) through the zeroth Witt coefficient.
-/

section WittTensorRegular

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period _root_.WittVector

variable {p : ℕ} [ThePrime p] (b : CommAlg OFlat)

noncomputable instance instAlgebraAinfCarrierOFlat : Algebra Ainf b := .compHom _ constantCoeff

instance instIsScalarTowerAinfOFlatCarrier : IsScalarTower Ainf OFlat b := .of_compHom ..

/-- For an O^♭-algebra b, the A_inf-linear map W(b) → b sending a Witt vector to its zeroth
coefficient. -/
noncomputable def wittConstCoeff : wittFunctor.obj b →ₗ[Ainf] b :=
  AlgHom.toLinearMap { toRingHom := constantCoeff, commutes' _ := rfl }

/-- If the A_inf-module 𝒜 has no p-torsion and the O^♭-algebra b is perfect without p♭-torsion
(`New.Variety.IsPerfectTorsionFree`), then 𝒜 ⊗ W(b), over A_inf, has no p-torsion. -/
lemma isSMulRegular_tensor_witt {𝒜 : Type} [AddCommGroup 𝒜] [Module Ainf 𝒜]
    (h𝒜_reg : IsSMulRegular 𝒜 p) {b : CommAlg OFlat} (hb : IsPerfectTorsionFree b) :
    IsSMulRegular (𝒜 ⊗[Ainf] wittFunctor.obj b) p := by
  obtain ⟨hb_perf, hb_reg⟩ : PerfectRing b p ∧ IsSMulRegular b pFlat := hb
  -- Every nonzero element of the valuation ring `OFlat` divides a power of the non-unit `pFlat`, so
  -- `b`, which has no `pFlat`-torsion, is torsion-free and hence flat over `OFlat`.
  have hb_torsionFree : Module.IsTorsionFree OFlat b :=
    isTorsionFree_of_dvd_pow hb_reg (OFlat.exists_dvd_pow not_isUnit_pFlat)
  -- `OFlat = Ainf / p` and `b = W(b) / p`, and `W(b)` has no `p`-torsion.
  have hO_mod : IsReductionMod p (constantCoeff : WittVector p OFlat →+* OFlat) :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat OFlat).left
  have hb_mod : IsReductionMod p (wittConstCoeff b) :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b).left
  have hW_reg : IsSMulRegular (WittVector p b) p :=
    (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b).right.left.regular
  -- So `W(b) / p` is flat over `Ainf / p`; this keeps `p` regular on the tensor product.
  exact isSMulRegular_tensor_of_flat_mod (wittConstCoeff b) hO_mod hb_mod hW_reg h𝒜_reg

end WittTensorRegular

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

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.GrothendieckSymbol
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
namespace GRHReadable.New.Variety.witnessed end GRHReadable.New.Variety.witnessed
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points

Let `k` be a field (of characteristic zero for `symbolClass_succ`). Spaces are functors `X` from
`k`-algebras to sets. `New.Variety.HodgeH (relFreeAb U) d` is the Hodge cohomology of `X` relative
to a subfunctor `U`, and `New.Variety.offPoints s` is the complement of a set `s` of `k`-points;
`ComesFromPoints s K x` says that `x ∈ X(K)` is the image of some `z ∈ s`. Grothendieck's symbol
`New.Variety.symbolClass` is a class in the Hodge cohomology of affine d-space relative to the
complement of the origin. `[dg / g]` denotes its pull-back along a tuple of functions `g`.

## Main definitions and results

* `New.Variety.CutsOutLocus X P x f` says that the elements `f i` of `R` cut out the locus of
  `Spec R` where the point `x` of `X(R)` satisfies `P`.
* `New.Variety.symbolClass`: the class, given by the cocycle (v, l_1, …, l_d) ↦ det(l) · dT(v).
* `New.Variety.symbolClass_transformation`: the transformation law between the pull-backs along two
  tuples.
* `New.Variety.symbolClass_succ`: the class in degree d + 1 restricts to the product of the classes
  in degrees d and 1.
* `New.Variety.IsPointSum`: near each `z ∈ s`, a relative class is `n z • [dg / g]` for functions
  `g` that cut out `z`; `New.Variety.pointClass` is the image of a chosen class of multiplicity `1`.
* `New.Variety.IsPointSum.map_eq_smul_pointClass`, `New.Variety.IsPointSum.map_eq_sum_pointClass`:
  on a separated `X`, a class with support in a finite set `s` and multiplicities `n` maps to
  `∑ z ∈ s, n z • pointClass d z`. The proof is by excision for one point and by Mayer–Vietoris for
  several.

Notions from other files:
* `New.Variety.unimodular`: The subfunctor of affine d-space of vectors whose entries generate the
  unit ideal.
* `New.Variety.pointMap`: The map Hom(A, −) → Y given by a point y of Y(A) (Yoneda).
* `New.Variety.IsSeparatedFunctor`: X is separated: for x, y in X(A) there is an ideal J of A such
  that φ: A → B makes x and y equal exactly when φ kills J.
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.HodgeTest.sqZeroExt`: The functor sending a pair (A, M) to the square-zero extension
  A ⊕ M, as a k-algebra.
* `New.Variety.hodgeCoeff`: The functor (A, M) ↦ ⋀_A M to abelian groups, the coefficients.
* `New.Variety.EtaleChart`: A chart of X: a k-algebra R with finitely many étale coordinates and a
  point of X(R) that embeds Spec R as an open subfunctor (its image is `a.locus`).
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and
`Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Functions cutting out a locus of points, and its complement

* `New.Variety.CutsOutLocus.preimage_fieldLocus_not`: the locus where `P` fails at every field point
  pulls back to the locus where `g` is a unimodular vector.
-/

/-!
## Grothendieck's symbol [dT/T] and its product formula

A point v of (A ⊕ M)^d off the origin has a witness: a linear form l ∈ A^d with value 1 on the
A-part of v (`New.Variety.jouanolouRel`). Points with several witnesses turn cocycles into relative
classes. The cocycle condition and the product formula are Laplace expansions
(`New.Variety.sum_minor_eq_mul_det`).

* `New.Variety.symbolClass_one`: in degree 1 the class is the boundary of dT/T.
-/

section GrothendieckSymbol

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.RingHom _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.exteriorPower _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.Fin _root_.Matrix.Fin _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.witnessed _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

/-! ### Witnesses and the cocycle of the symbol -/

/-- For f from V to d-tuples in A ⊕ M, the subfunctor of pairs (v, l), l ∈ A^d, with l · f̄(v) = 1,
where f̄ is the A-component of f. The second factor is the functor (A, M) ↦ A^d. -/
def jouanolouRel :
    Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d) where
  obj c := {(v, l) | l.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1}
  map {c c' : HodgeTest k} (φ : c ⟶ c') x hx := by
    -- apply the ring map `φ.fst` to the equation at `c`, and use that `f` is natural
    change (φ.fst ∘ x.snd.down) ⬝ᵥ fst ∘ (f.app c' (V.map φ x.fst)).down = 1
    rw [f.naturality_apply]
    have h_image := congrArg φ.fst.hom.toRingHom
      (hx : x.snd.down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c x.fst).down = 1)
    rw [map_one, map_dotProduct] at h_image
    exact h_image

variable {R : Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d)}
  (ω : freeAb.obj V ⟶ hodgeCoeff) {c : HodgeTest k}

/-- The exterior algebra ⋀_A M of a test c = (A, M) as a module over A. -/
instance instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff : Module c.baseAlg (hodgeCoeff.obj c) := module' (M := ExteriorAlgebra ..)

/-- The map (v, l_1, …, l_d) ↦ det(l_1, …, l_d)·ω(v) from the free abelian group on points v with d
witnesses l_i ∈ A^d, that is, (v, l_i) ∈ R for each i (the functor `witnessed R d`), to ⋀_A M. -/
@[simp]
def detCochain : freeAb.obj (witnessed R d) ⟶ hodgeCoeff :=
  desc (Y := witnessed R d)
    (fun c t ↦ det (fun i ↦ (t.val.snd i).down) • ω.app c (FreeAbelianGroup.of t.val.fst))
    fun c c' φ t ↦ by
      -- `φ` commutes with `det`, and `ω` is natural
      refine congrArg up (.symm ((exteriorMap_smul ..).trans (congrArg₂ _ (map_det ..) ?_)))
      exact (congrArg ULift.down (ω.naturality_apply φ (FreeAbelianGroup.of t.val.fst))).symm

/-- If every row of t has dot product 1 with f, then the signed sum over j of the minors of t
without row j and column i is f i · det t. -/
lemma sum_minor_eq_mul_det (t : Matrix (Fin (d + 1)) (Fin (d + 1)) c.baseAlg)
    (f : Fin (d + 1) → c.baseAlg) (i : Fin (d + 1)) (h : ∀ j : Fin (d + 1), t j ⬝ᵥ f = 1) :
    ∑ j : Fin d.succ, (-1) ^ (j.val + i.val) • (t.submatrix j.succAbove i.succAbove).det =
      f i * t.det := by
  -- Replacing column `i` of `t` by `t *ᵥ f`, the column of ones, multiplies the determinant by
  -- `f i`; the left side is the Laplace expansion of the new determinant along column `i`.
  have h_col : (fun j ↦ ∑ l, f l • t j l) = fun _ ↦ (1 : c.baseAlg) := by
    ext j
    simpa [dotProduct, mul_comm] using h j
  have h_scale : (t.updateCol i fun _ ↦ 1).det = f i * t.det := by
    rw [← h_col, t.det_updateCol_sum i f, smul_eq_mul]
  rw [← h_scale, Matrix.det_succ_column _ i]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [submatrix_updateCol_succAbove]

/-- The map (v, l_1, …, l_d) ↦ det(l_1, …, l_d)·ω(v), on points with d witnesses for
`New.Variety.jouanolouRel` f, kills boundaries. This is the induced map on the cokernel. -/
def detCocycle : abCoker (boundary (jouanolouRel f) d) ⟶ hodgeCoeff :=
  abCoker.desc (detCochain ω) <|
    freeAb.hom_ext fun c ⟨⟨v, l⟩, hl_one⟩ ↦ by
      -- The boundary of `(v, l)` goes to the alternating sum of the `d × d` minors of `l`. Border
      -- `l` with a zero column and apply `sum_minor_eq_mul_det` there: the right side is `0`.
      have h_rows (j : Fin (d + 1)) :
          vecCons 0 (l j).down ⬝ᵥ vecCons 0 (TrivSqZeroExt.fst ∘ (f.app c v).down) = 1 := by
        have h_row : (l j).down ⬝ᵥ TrivSqZeroExt.fst ∘ (f.app c v).down = 1 := hl_one j
        simpa using h_row
      -- The minors of the bordered matrix without its new column are the minors of `l`.
      have h_minor (j : Fin (d + 1)) :
          (submatrix (fun j ↦ vecCons 0 (l j).down) j.succAbove succ).det =
            det fun i ↦ (l (j.succAbove i)).down :=
        rfl
      have h_sum :
          ∑ j : Fin (d + 1), (-1) ^ (j : ℕ) * (det fun i ↦ (l (j.succAbove i)).down) = 0 := by
        simpa [h_minor] using sum_minor_eq_mul_det (fun j ↦ vecCons 0 (l j).down) _ 0 h_rows
      -- `NatTrans.app_sum` is left out so that `sum_app_apply` evaluates the sum at the generator
      simpa [boundary, sum_app_apply, -NatTrans.app_sum, ← smul_assoc, sum_smul, reindexWitness]
        using congrArg (· • ω.app c (.of v)) h_sum

@[simp]
lemma pi_comp_detCocycle :
    abCoker.π (boundary (jouanolouRel f) d) ≫ detCocycle f ω = detCochain ω :=
  rfl

section

variable (k : Type) [Field k] (d : ℕ)

/-! ### Product formula -/

/-- The natural map 𝔸^d × 𝔸^1 → 𝔸^{d+1} appending a last coordinate. -/
@[simp]
def affineSpace.snoc : affineSpace k d ⊗ affineSpace k 1 ⟶ affineSpace k d.succ where
  app _ := ↾fun v ↦ ⟨Fin.snoc v.1.1 (v.2.1 0)⟩
  naturality := by aesop_cat (add simp [affineSpace, comp_snoc])

end

end GrothendieckSymbol

/-! ## Point classes, excision and classes supported at finitely many points -/

section PointClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety.relFreeAb _root_.Field _root_.GRHReadable.New.Variety.HodgeTest

variable {k : Type} [Field k]
  {X X' : CommAlg k ⥤ Type 1} {d e : ℕ} {R R' : CommAlg k} {U : Subfunctor X} {g : Fin d → R}
  {m : k} {ξ : HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (CommAlgCat.of k k)}

seal H.map

/-! ### Symbols on a chart and excision -/

/-- Pulling a Hodge class back along α ≫ β is pulling it back along β, then along α. -/
@[local simp ←]
lemma HodgeH.map_comp {N : CommAlg k ⥤ AddCommGrpCat} {N' M : AbFunctor (CommAlg k)} (α : M ⟶ N')
    (β : N' ⟶ N) (x : HodgeH (k := k) N d) :
    x.map (α ≫ β) = (x.map β).map α := .symm (H.map_comp ..).symm

@[simp]
lemma HodgeH.map_zero {N : AbFunctor (CommAlg k)} : ξ.map (N' := N) 0 = 0 :=
  ((H.mapHom ..).flip ξ).map_zero

/-! ### Local multiplicities and the class of a point -/

end PointClass

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor groups, Weyl elements and the Bessel subgroup of a split unitary group

We study the unitary group of the form `T.splitGram` over a commutative ring with involution. This
form has `𝔰.ϱ` hyperbolic planes and a middle block `T`. We define the floor groups `H_l`, `𝒩_l`,
`Q_l` and Weyl elements exchanging `e_a` and `e*_a`. These serve a descent through the hyperbolic
pairs, one pair at a time. We then study the Bessel subgroup `S` (`New.Shape.Form.besselS`),
generated by the block unitriangular isometries `𝖴` (`New.Shape.Form.besselU`) and the isometries
`H` (`New.Shape.Form.besselH`) that fix all basis vectors outside `κ`.

## Main definitions and results

* `New.Shape.Form.floorGroup`: the fixer `H_l` of the floors below `l`. It decreases from `⊤` at
  `l = 0` to `⊥` for `l ≥ ϱ + 2`.
* `New.Shape.Form.unipotentBelow`, `New.Floors.FloorGroups.floorUnipotent`,
  `New.Shape.Form.partialUnitriangularGroup`: the groups `𝒩_{<l}`, `𝒩_l = H_l ∩ 𝒩_{<l+1}` and `Q_l`.
  The first increases to `New.Shape.Form.besselU` and the third decreases to it.
* `New.Floors.FloorGroups.leadingMinor_frameGram_partialUnitriangularGroup_mul`,
  `New.Filling.leadingMinor_frameGram_besselU_mul`: the leading minors of order at most `l` of the
  matrix of the products `h(f_a, γ f_b)` depend only on the double coset of `γ` under `Q_l`, and all
  of them only on the double coset under `𝖴`.
* `New.besselS_le_normalizer_besselU`: `S` normalises `𝖴`.
* `New.div_mem_unitaryLevel_of_besselU_mul`: the `h` in `H` with `h y` in `𝖴 K`, for a principal
  congruence subgroup `K`, lie in one right coset of `H ∩ K`.
* `New.simpleRootSum`, `New.simpleRootSum_mul`, `New.simpleRootSum_eq_zero_of_mem_besselH`: the sum
  of the entries just above the diagonal on the frame is additive on `S` and zero on `H`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix `J` of ϱ hyperbolic planes and a middle space with
  Gram matrix `T`: identity blocks pair the first and last ϱ indices, `T` is the middle block, all
  else is zero. `T.G` is its unitary group.
* `New.Shape.BesselIndex`: the basis indices. `inl a` is `e_a`, `eStar a` = `inr (inr a)` is `e*_a`;
  the middle indices are those in `κ` and one more, `z`. `𝔰.n` is `ϱ + 1`.
* `New.BesselIndex.level`: `a` at `e_a`, `ϱ` on the middle block, `2ϱ - a` at `e*_a`.
* `New.Shape.besselFrame`: the frame `f = (e_0, …, e_{ϱ-1}, z)`; `𝔰.top` is the position of `z`.
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for the levels.

## Relation to the literature

The file belongs to two known theories: isotropic flags in unitary groups (see
`Lib.DiscreteSeries.Bruhat.ComplexPlace`), and Poincaré series along a Bessel subgroup with their
unfolding, for which it supplies the groups. Sources: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).
-/

noncomputable section

/-!
## Floor groups and Weyl elements over a ring with involution

`New.Floors.FloorGroups.floorOf` is the floor of a basis index: `a` on the pair `e_a, e*_a`, `ϱ` on
`z`, and `ϱ + 1` on `κ`.
-/

namespace New.Floors.FloorGroups

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex _root_.Sum _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Ring _root_.Fintype

/-! ### Floors, the opposite basis vector and the Weyl elements -/

/-! ### The subgroups and their entries -/

export Shape.Form (floorGroup unipotentBelow partialUnitriangularGroup)

attribute [grind .] level_besselFrame

/-! ### Inclusions, monotonicity and extreme cases -/

/-! ### Conjugation and projections -/

/-! ### Leading minors of the products of the frame vectors -/

/-! ### Action on coordinates of vectors -/

end New.Floors.FloorGroups

/-!
## The Bessel subgroup, its unipotent part and the simple root sum

`New.frameMatrix` is the square block of a matrix on the frame.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R}

export Shape.Form (besselH besselS)

variable {Q : Subring R} {g : Rˣ} {h u s : T.G}

/-! ### Elements of `H` and the frame -/

/-! ### `S` normalises `𝖴` -/

/-! ### The additive character on `S` -/

/-! ### Principal congruence subgroups and the factor `H` -/

/-- The sum of the entries just above the diagonal on the frame vanishes on `H`, whose columns at
the frame vectors are those of `1`. -/
lemma simpleRootSum_eq_zero_of_mem_besselH (hh : h ∈ besselH) : simpleRootSum h = 0 :=
  sum_eq_zero (by grind [one_apply_ne])

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
/-- For a level function `b` on the indices, the parahoric subgroup of the `g` in `GL_N(𝒪)` whose
entry `g i j` lies in the maximal ideal (`v (g i j) < 1`) whenever `b j < b i`. -/
def blockParahoric {N : ℕ} (b : ℕ → ℕ) : Subgroup (GL (Fin N) F) :=
  (residuePreimage (fun g : GL (Fin N) F ↦ ∀ i j : Fin N, b j < b i → v (g i j) < 1)
    (parabolic fun i : Fin N ↦ b i.1) (by simp [parabolic, BlockTriangular])).toSubgroup

/-! ### Eigenforms, eigenvectors and characters of the torus -/

/-! ### Membership in the pro-`p` Iwahori subgroup -/

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.ToricTower
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.IsCell end GRHReadable.New.Variety.IsCell
namespace GRHReadable.New.Variety.periodicSeq end GRHReadable.New.Variety.periodicSeq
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

namespace New.Variety

/-!
## Compatible root systems twisted by ε

`New.Period.epsPow` is the chosen homomorphism s ↦ ε^s from ℚ to the tilt O^♭ of O_C. The symbol ♯
is Mathlib's `PreTilt.untilt`.

* `New.Variety.compatibleRoots.atOne`: the value at 1. The twist does not change it, since ε^♯ = 1.
-/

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

section KummerTorsor

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.CommAlgCat _root_.Filter _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset _root_.Pi _root_.CategoryTheory.Pi _root_.Finset.Pi _root_.IsScalarTower _root_.Fin _root_.CategoryTheory.ShortComplex _root_.ModuleCat _root_.PreTilt _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Finset.Nat _root_.AddConstMapClass

variable {p : ℕ} [ThePrime p] (R : Type _) [CommRing R] [Algebra OFlat R]

/-- The `R`-algebra of periodic sequences `ℕ → R`. A sequence has a positive period if and only
if `n !` is a period for all large `n`; the latter form is the one that is visibly closed under
sums and products. -/
def periodicSeq : Subalgebra R (ℕ → R) where
  carrier := {f : ℕ → R | ∀ᶠ n : ℕ in atTop, Periodic f n !}
  mul_mem' hf hg := (hf.and hg).mono fun _ h ↦ h.1.mul h.2
  add_mem' hf hg := (hf.and hg).mono fun _ h ↦ h.1.add h.2
  algebraMap_mem' _ := Eventually.of_forall fun _ _ ↦ rfl

/-- The shift of periodic sequences, `(γ f) k = f (k + 1)`. -/
@[local simp]
def periodicSeq.shift : periodicSeq R →ₐ[OFlat] periodicSeq R where
  toFun f := ⟨f.1 ∘ Nat.succ, f.2.mono (by grind [Periodic])⟩
  map_one' := by aesop
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop
  commutes' := by aesop

open _root_.GRHReadable.New.Variety.periodicSeq _root_.Multiplicative _root_.NeZero _root_.NNRat _root_.GRHReadable.New.Variety.IsCell _root_.Submonoid _root_.Equiv _root_.CategoryTheory.MonoidalCategory _root_.ModuleCat.MonoidalCategory

end KummerTorsor

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.DividedPowerEnvelope
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power envelopes, lifts modulo divided powers, and one divided power variable

For a prime `p` (fixed by the class `New.ThePrime p`) and a `p`-torsion-free, `p`-adically
complete ring `S` (`New.Variety.IsCompleteTorsionFree`), `New.Variety.pdIdeal S` is the ideal of the
`x` with `n ! ∣ x ^ n` for all `n`. The file proves lifting results along `S → S ⧸ pdIdeal S`. It
then constructs the divided power envelope of a subset `J` of `T` and proves its universal property.
Finally it treats one divided power variable `z = t - v`.

## Main definitions and results

* `New.Variety.IsCompleteTorsionFree.monoidHom_lift_bijective`,
  `New.Variety.IsCompleteTorsionFree.existsUnique_witt_lift`: multiplicative maps from a perfect
  monoid, and ring maps from a perfect ring via its Witt vectors, lift uniquely from `S ⧸ pdIdeal S`
  to `S`.
* `New.Variety.IsCompletionBijective.comp_bijective`: maps to a `p`-complete ring extend uniquely
  along a map that is bijective modulo every power of `p` (`New.Variety.IsCompletionBijective`).
* `New.Variety.preEnvelope`, `New.Variety.Envelope`: adjoin the `x ^ n / n !`, `x ∈ J`, inside
  `T ⊗ ℚ`, then complete; `New.Variety.Envelope.existsUnique_lift` is the universal property.
* `New.Variety.exists_preEnvelope_basis`: if `T` has the `B`-basis `u a * v ^ n`, the uncompleted
  envelope of `z = t - v` has the basis `u a * z ^ n / n !`.
* `New.Variety.koszulExact_pd_line`: take an endomorphism `γ` that scales the unit `v` by `1 + q`
  with `p ^ 3 ∣ q`. It must also scale each `u a` with `a ≠ 0` by `1 + η` with `p * η ∣ q`, and
  `u 0 = 1`. Then the sequence `0 → B → E → E → 0` given by `γ - 1` is exact after a base change
  that inverts `q`. The proof uses a shift `S` of the basis such that `(γ - 1) S` is `q * v` times
  `1 - p W` for an endomorphism `W`.

Notions from other files:
* `New.Variety.CrysTest`: the category of `p`-torsion-free, `p`-adically complete `S`-algebras
  (`New.Variety.IsCompleteTorsionFree`); an object `E` is read as its underlying ring.
* `New.Variety.KoszulExact`: for a map `i` and an endomorphism `g`, the map `i` is injective, every
  fixed point of `g` lies in the image of `i`, and `z ↦ g z - z` is onto.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap` for sources.
-/

noncomputable section

/-! ## Lifts modulo divided powers and the divided power envelope -/

section DividedPowerEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Perfection _root_.WittVector _root_.IsScalarTower _root_.nonZeroDivisors _root_.AlgHom _root_.DFunLike

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

/-! ### Lifting modulo the divided power ideal -/

/-- In a `p`-torsion-free, `p`-complete ring `S`, `p` has divided powers: `n !` divides `p ^ n`. -/
lemma IsCompleteTorsionFree.p_mem_pdIdeal (h : IsCompleteTorsionFree S) : ↑p ∈ pdIdeal S := by
  -- Write `n! = p ^ v * m` with `m` prime to `p`. Then `m` is a unit, since `p` lies in the
  -- Jacobson radical of the `p`-complete ring `S`, and `v ≤ n`.
  intro n
  obtain ⟨a, b, hab⟩ := (coprime_ordCompl hp.out n.factorial_ne_zero).cast (R := S)
  have h_unit : IsUnit ((p : S) * -a + 1) :=
    mem_jacobson_bot.mp (h.complete.le_jacobson_bot _ (subset_span rfl)) (-a)
  have h_fact : (n ! : S) ∣ p ^ padicValNat p n ! := by
    refine h_unit.dvd_mul_right.mp ⟨b, ?_⟩
    -- multiply `a * p + b * m = 1` by `p ^ v` and use `p ^ v * m = n !`
    have h_split : ((p ^ (n !).factorization p * (n ! / p ^ (n !).factorization p) : ℕ) : S) =
        (n ! : S) :=
      congrArg (Nat.cast : ℕ → S) (ordProj_mul_ordCompl_eq_self n ! p)
    grind [factorization_def, hp.out]
  exact h_fact.trans (pow_dvd_pow _ (padicValNat_factorial_le p n))

/-- A test object is read as its underlying type. -/
instance instCoeSortCrysTestType : CoeSort (CrysTest S) Type := ⟨(·.obj)⟩

/-! ### The divided power envelope -/

end New.Variety

end DividedPowerEnvelope

/-! ## A basis of the envelope of one element and exactness of γ − 1 -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic families of complex points, jets, uniformisations and theta coordinates

Except in `New.Uniformisation.hasSignature_iff`, where `O` is any commutative ring acting on `A`,
`O` is a valuation ring with fraction field `ℂ` (`New.ValuativeArc`), for example `ℂ` itself. This
file develops calculus for families of complex points of schemes over `O` without an
analytification: holomorphic families, jets and a chain rule. These notions are applied to a
uniformisation `V / L ≅ A(O)` of a commutative group scheme `A`, which yields a count of its torsion
points. The file also treats linear systems whose homogeneous coordinates are theta functions, and
their behaviour under operations on line bundles.

## Main definitions and results

* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: jets exist and are
  unique, and they obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`: on a smooth commutative group scheme, if `n • φ`
  is constant to first order in a direction, for some `n ≠ 0`, then so is `φ`.
* `New.Uniformisation.hasSignature_iff`: the condition `New.HasSignature` on the matrices of the
  action of `O` in algebraic coordinates holds iff the space `V` of a uniformisation has a common
  eigenvector `Y ≠ 0` of the maps `F a`, with eigenvalues `ρ a`, such that `F b - ρ c` maps `V` into
  the line of `Y`.
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: pull-back, power, translation and tensor product.
* `New.HasThetaCoords.riemannForm_eq_of_isFrame`: if `N ⊗ M⁻¹` has a frame, the Riemann forms and
  the multipliers of `N` and `M` agree, and along the family the frame is a constant times
  exp((B − B′)(z, z)/2)·θ′/θ.

Notions from other files:
* `New.PointFn`: a function on the points of a scheme X; it assigns to each point Spec R → X, for
  every ring R, an element of R, with no compatibility required.
* `New.LandsIn`: the point t : Spec R → X lands in the open U when all of Spec R maps into U.
* `New.IsAppellHumbert`: Appell–Humbert data (B, χ) for a lattice L: Re B is symmetric, and on L one
  has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), where E(u, v) = Im(B(u, v) − B(v, u))/(2π) is
  the Riemann form of B (`New.RealComplexForm.riemannForm`).
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with f(z + l) = χ(l)·exp(B(l,
  z) + B(l, l)/2)·f(z) for l in L.
* `New.LineBundle.IsHomogeneousCoords`, `New.LineBundle.IsLinearSystem`: v is a vector of
  homogeneous coordinates of the point t for the line bundle N when t lands in the chart U_j exactly
  when v_j is a unit, and then g_jk(t) = v_k/v_j. N is a linear system when each transition function
  g_ij is regular on U_i and zero at the points outside U_i, and the g_ij(t), j varying, are
  homogeneous coordinates of every point t of U_i.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ArcExtension` for sources.
-/

noncomputable section

namespace New

/-!
## Complex points over a valuation ring, holomorphic families and uniformisations

The analytic vocabulary for schemes over a valuation ring `O` with fraction field `ℂ`
(`New.ValuativeArc`; the case `O = ℂ` is included).
-/

section Uniformisation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.PointFn

/-! ### Valuation rings of `ℂ` and sections over them -/

open _root_.GRHReadable.New.ValuativeArc _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.UniversallyClosed _root_.CategoryTheory.CartesianMonoidalCategory

variable {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

variable (A) [AddObj A] {X : Scheme} {ι P : Type} {T M : Type _} [FinComplexSpace.{0} P]
  (V : Type) [FinComplexSpace.{0} V] [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] (L : Submodule ℤ P) (φ : P → (Spec ⟨ℂ⟩ ⟶ X)) (w₀ : P)

/-! ### Holomorphic families of points and their jets -/

/-! ### Uniformisations and theta coordinates -/

/-- Theta coordinates for a family φ : P → X(ℂ) of complex points and a lattice L in P: the line
bundle N is a linear system (`New.LineBundle.IsLinearSystem`), (B, χ) are Appell–Humbert data
for L, with B a form on P, and θ(z) gives homogeneous coordinates of φ(z), each θ_i being a theta
function of type (B, χ). -/
structure HasThetaCoords (N : LineBundle X ι) (B : ThetaTori.LatticeForm L) (χ : P → ℂ)
    (θ : P → ι → ℂ) where
  /-- `N` is a linear system. -/
  isLinearSystem : N.IsLinearSystem
  /-- `(B, χ)` are Appell–Humbert data for the lattice `L`. -/
  isAppellHumbert : IsAppellHumbert (V := P) (L := L) B χ
  /-- Each coordinate of `θ` is a theta function of type `(B, χ)` for `L`. -/
  mem_thetaSpace (i : ι) : (θ · i) ∈ B.thetaSpace χ
  /-- `θ z` is a vector of homogeneous coordinates of the point `φ z`. -/
  hasFieldCoords (z : P) : N.IsHomogeneousCoords (φ z) (θ z)

end Uniformisation

/-!
## Germs, jets and tangent vectors of families of complex points

Families `φ` of complex points of a scheme are treated without an analytification. Sections over an
open set are functions on ring-valued points (`New.PointFn.ofSection`), and they are pulled back
along `φ`. For `New.HolomorphicAt`, `Q` is analyticity at `w₀`.

* `New.HasGermAt.of_isHomogeneousCoords`, `New.HasGermAt.of_jointly_mono`: on a projective scheme,
  `HasGermAt` can be tested on homogeneous coordinates (`New.LineBundle.IsHomogeneousCoords`) or on
  maps that separate points.
* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: a holomorphic
  family has exactly one jet for each linear map on differentials, and jets obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`, `New.Uniformisation.hasSignature_iff`: on a
  smooth commutative group scheme, if `n • φ` is constant to first order in a direction for some
  `n ≠ 0`, so is `φ`; and the signature condition on the tangent action can be read on the space
  of a uniformisation.
-/

end New

/-!
## Linear lifts, lattice indices and counting torsion points

A uniformisation (`New.Uniformisation`) identifies the sections of A with V modulo its period
lattice `lattice`, the kernel of `expMap`.

* `New.Uniformisation.linear_ext`: a continuous ℂ-linear map into V is determined by its composite
  with the uniformising map.
* `New.relIndex_comap_eq_det_mul_conj_det`: for an injective ℂ-linear F preserving a lattice L, the
  index of L in F⁻¹(L) is |det F|².
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
-/

/-!
## Theta coordinates under operations on line bundles

Line bundles `New.LineBundle` are given by a cover and a cocycle; a section `w` is a family of
functions on points, one for each chart, and a frame is a section that vanishes nowhere.

* `New.Uniformisation.atGeneric_add`, `New.Uniformisation.atGeneric_add_of_mem`: on complex
  points the uniformising map turns addition into translation and is periodic for its lattice.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: theta coordinates under pull-back, powers, translation and tensor
  product.
* `New.HasThetaCoords.exists_theta_of_isSection`: a section of `N ⊗ M⁻¹` is given by a theta
  function of the quotient type.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.LineBundle _root_.Submodule

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V : Type} {V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  {B B' : ThetaTori.LatticeForm L} {χ χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)

/-- On complex points, the uniformising map at `z + a` is its value at `z` followed by the
translation by the section `u.expMap a`. -/
lemma Uniformisation.atGeneric_add (a z : V) :
    atGeneric u.expMap (z + a) = atGeneric u.expMap z ≫ (translation (u.expMap a)).1 := by
  simp [← Over.comp_left, atGeneric, comp_add]

open _root_.CategoryTheory.MonoidalCategory in
/-- If the additive map `s` from `V` to the sections of `X` kills `l`, then on complex points
`s` takes the same value at `z + l` and at `z`. -/
lemma atGeneric_add_of_map_eq_zero
    (s : V →+ (𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of O))) ⟶ X)) {l : V} (hl : s l = 0)
    (z : V) : atGeneric s (z + l) = atGeneric s z := by simp [hl, atGeneric]

/-- On complex points the uniformising map is periodic for its lattice `u.lattice`. -/
lemma Uniformisation.atGeneric_add_of_mem (l : V) (hl : l ∈ u.lattice) (z : V) :
    atGeneric u.expMap (z + l) = atGeneric u.expMap z :=
  atGeneric_add_of_map_eq_zero u.expMap ((u.eq_zero_iff l).mp hl) z

lemma Uniformisation.holomorphicAt (z : V) : HolomorphicAt (atGeneric u.expMap) z :=
  (u.immersive z).1

namespace HasThetaCoords

/-- If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
θ give theta coordinates of type (mB, χ^m) for the m-th power of N. -/
lemma pow (h : HasThetaCoords L e N B χ θ) (m : ℕ) :
    HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun (z : V) (i : Fin m → ι) ↦
      ∏ a : Fin m, θ z (i a) := by
  have θ_diff (i : ι) : Differentiable ℂ fun z : V ↦ θ z i := (h.mem_thetaSpace i).1
  have θ_add (i : ι) (l : V) (hl : l ∈ L) (z : V) :
      θ (z + l) i = χ l * exp (B l z + B l l / 2) * θ z i := (h.mem_thetaSpace i).2 l hl z
  refine
    { isLinearSystem := by simp [IsLinearSystem.pi, LineBundle.pow, h.isLinearSystem]
      isAppellHumbert := h.isAppellHumbert.nsmul m
      mem_thetaSpace := fun i ↦ ⟨by fun_prop, ?_⟩
      hasFieldCoords := ?_ }
  · -- The rule under `L` of a product of `m` coordinates is the `m`-th power of the rule.
    simp +contextual [θ_add, prod_mul_distrib, ← exp_nsmul, mul_div, mul_pow]
  · -- The monomials are homogeneous coordinates of the point in the power of `N`.
    simp +contextual [landsIn_iInf, LineBundle.pow, prod_eq_zero_iff, h.hasFieldCoords ..,
      IsHomogeneousCoords, prod_mul_distrib]

/-- Let `f : S ⟶ S` act along `e` as translation by `a`. Then the twisted translates
`thetaShift B a` of the coordinates `θ`, z ↦ exp(−(B(a, z) + B(a, a)/2))·θ(z + a), are theta
coordinates for the pull-back of `N` along `f`; the form `B` stays, and `χ l` is multiplied by
`exp (2 π i E(l, a))`, with `E` the Riemann form of `B`. -/
lemma pull_translate (h : HasThetaCoords L e N B χ θ) {f : S ⟶ S} {a : V}
    (he : ∀ z : V, e (z + a) = e z ≫ f) :
    HasThetaCoords L e (N.pull f) B (fun l : V ↦ χ l * B.riemannPhase l a)
      fun (z : V) (i : ι) ↦ B.thetaShift a (fun x : V ↦ θ x i) z where
  isLinearSystem := h.isLinearSystem.pull f
  isAppellHumbert := h.isAppellHumbert.mul_riemannPhase a
  mem_thetaSpace i := h.isAppellHumbert.thetaShift_mem (h.mem_thetaSpace i) a
  hasFieldCoords z := by
    -- The new coordinates at `z` are those at `z + a` times a nonzero exponential.
    show N.IsHomogeneousCoords (e z ≫ f) (exp (-(B a z + B a a / 2)) • θ (z + a))
    rw [← he z]
    exact (h.hasFieldCoords (z + a)).smul (exp_ne_zero _).isUnit

/-- Let `N` and `M` have theta coordinates `θ` and `θ'` along a family `e` of complex points,
holomorphic everywhere, for the lattice `L`, with Appell–Humbert data `(B, χ)` and `(B', χ')`
respectively. Let `w` be a section of `N ⊗ M⁻¹` whose values along `e` are unchanged by translation
by `L`. Then there is a theta function `G` of type `(B - B', χ * χ'⁻¹)` such that `w (i, a)` at
`e z` equals `G z * θ' z a / θ z i` whenever `θ z i` and `θ' z a` are both nonzero. -/
lemma exists_theta_of_isSection (h : HasThetaCoords L e N B χ θ)
    (h' : HasThetaCoords L e M B' χ' θ') {w : ι × κ → PointFn S}
    (hw : (N.mul M.inv).IsSection w) (he : ∀ z : V, HolomorphicAt e z)
    (hL : ∀ l ∈ L, ∀ (z : V) (q : ι × κ),
      w q (CommRingCat.of ℂ) (e (z + l)) = w q (CommRingCat.of ℂ) (e z)) :
    ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ (i : ι) (a : κ) (z : V), θ z i ≠ 0 → θ' z a ≠ 0 →
      w (i, a) (CommRingCat.of ℂ) (e z) = G z * θ' z a / θ z i := by
  -- Put `G z = w q (e z) * θ z q.1 / θ' z q.2` for a chart `q` that contains `e z`. The cocycle
  -- rule for `w` makes this independent of `q`, so `G` is holomorphic; its transformation rule
  -- under `L` is the quotient of the rules for `θ` and `θ'`.
  have h_landsIn_iff (q : ι × κ) (z : V) :
      LandsIn (e z) ((N.mul M.inv).opens q) ↔ θ z q.1 ≠ 0 ∧ θ' z q.2 ≠ 0 := by
    simp [(h.hasFieldCoords z q.1).left, (h'.hasFieldCoords z q.2).left]
  obtain ⟨hw_regular, hw_cocycle⟩ := hw
  choose p hp using fun z : V ↦ (N.mul M.inv).exists_landsIn (e z)
  let G (z : V) : ℂ := w (p z) (CommRingCat.of ℂ) (e z) * θ z (p z).1 / θ' z (p z).2
  have G_eq (q : ι × κ) (z : V) (hq : LandsIn (e z) ((N.mul M.inv).opens q)) :
      G z = w q (CommRingCat.of ℂ) (e z) * θ z q.1 / θ' z q.2 := by
    obtain ⟨θp_ne, θ'p_ne⟩ := (h_landsIn_iff (p z) z).mp (hp z)
    obtain ⟨-, θ'q_ne⟩ := (h_landsIn_iff q z).mp hq
    -- The transition function is `θ z q.1 / θ z (p z).1 * (θ' z (p z).2 / θ' z q.2)`.
    simp [G, hw_cocycle (p z) q _ (e z) (hp z) hq,
      (h.hasFieldCoords z (p z).1).right q.1 θp_ne.isUnit,
      (h'.hasFieldCoords z q.2).right (p z).2 θ'q_ne.isUnit, field]
  have θ_add (i : ι) (l : V) (hl : l ∈ L) (z : V) :
      θ (z + l) i = χ l * exp (B l z + B l l / 2) * θ z i := (h.mem_thetaSpace i).2 l hl z
  have θ'_add (a : κ) (l : V) (hl : l ∈ L) (z : V) :
      θ' (z + l) a = χ' l * exp (B' l z + B' l l / 2) * θ' z a := (h'.mem_thetaSpace a).2 l hl z
  refine ⟨G, ⟨fun z ↦ ?_, fun l hl z ↦ ?_⟩, fun i a z hi ha ↦ ?_⟩
  · -- Near `z` the chart `p z` serves for all points.
    obtain ⟨h_near, h_analytic⟩ := he z (hw_regular (p z)) (hp z)
    obtain ⟨-, θ'p_ne⟩ := (h_landsIn_iff (p z) z).mp (hp z)
    have h_diff : DifferentiableAt ℂ
        (fun x : V ↦ w (p z) (CommRingCat.of ℂ) (e x) * θ x (p z).1 / θ' x (p z).2) z :=
      (h_analytic.differentiableAt.mul ((h.mem_thetaSpace (p z).1).1 z)).mul
        (((h'.mem_thetaSpace (p z).2).1 z).inv θ'p_ne)
    exact h_diff.congr_of_eventuallyEq (h_near.mono (G_eq (p z)))
  · -- The chart `p (z + l)` also contains `e z`, as `θ (z + l)` is a multiple of `θ z`.
    have h_chart : LandsIn (e z) ((N.mul M.inv).opens (p (z + l))) := by
      have h_ne : θ (z + l) (p (z + l)).1 ≠ 0 ∧ θ' (z + l) (p (z + l)).2 ≠ 0 :=
        (h_landsIn_iff _ _).mp (hp (z + l))
      rw [θ_add _ l hl, θ'_add _ l hl] at h_ne
      exact (h_landsIn_iff _ z).mpr (h_ne.imp right_ne_zero_of_mul right_ne_zero_of_mul)
    have h_factor : exp ((B + -B') l z + (B + -B') l l / 2) =
        exp (B l z + B l l / 2) / exp (B' l z + B' l l / 2) := by
      simp only [← exp_sub, _root_.add_apply, _root_.neg_apply]
      ring_nf
    rw [G_eq _ _ (hp (z + l)), G_eq _ z h_chart, hL l hl, θ_add _ l hl, θ'_add _ l hl, h_factor,
      Pi.mul_apply, Pi.inv_apply]
    ring
  · simp [G_eq (i, a) z ((h_landsIn_iff (i, a) z).mpr ⟨hi, ha⟩), hi, ha]

/-- Let `N` and `M` have theta coordinates `θ` and `θ'` along a holomorphic family of points `e`
that is periodic for `L`, and let `w` be a frame of `N ⊗ M⁻¹`. Then the two Riemann forms agree,
the two multipliers agree on `L`, and along `e` the frame is `c * exp ((B - B') z z / 2) * θ' / θ`
for a constant `c`. -/
lemma riemannForm_eq_of_isFrame (h : HasThetaCoords L e N B χ θ)
    (h' : HasThetaCoords L e M B' χ' θ') [IsFullRankLattice L] {w : ι × κ → PointFn S}
    (hw : (N.mul M.inv).IsFrame w) (he : ∀ z : V, HolomorphicAt e z)
    (hL : ∀ l ∈ L, ∀ z : V, e (z + l) = e z) :
    B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l = χ' l) ∧
    ∃ c : ℂ, ∀ (i : ι) (a : κ) (z : V), θ z i ≠ 0 → θ' z a ≠ 0 →
      w (i, a) (CommRingCat.of ℂ) (e z) = c * exp ((B z z - B' z z) / 2) * θ' z a / θ z i := by
  -- `w` is `G * θ' / θ` for a theta function `G` of type `(B - B', χ / χ')`. As `w` is a frame,
  -- `G` has no zero, so by `IsAppellHumbert.eq_exp_of_ne_zero` its Riemann form vanishes,
  -- `χ / χ' = 1` on `L`, and `G z = G 0 * exp ((B - B') z z / 2)`.
  obtain ⟨hw_section, hw_unit⟩ := hw
  obtain ⟨G, hG, hwG⟩ :=
    h.exists_theta_of_isSection h' hw_section he fun l hl z q ↦ by rw [hL l hl z]
  have hG_ne (z : V) : G z ≠ 0 := by
    -- In a chart containing `e z` both coordinates are nonzero, so the unit `w` would vanish.
    intro hz
    obtain ⟨⟨i, a⟩, hp⟩ := exists_landsIn (N.mul M.inv) (e z)
    obtain ⟨hi, ha⟩ : θ z i ≠ 0 ∧ θ' z a ≠ 0 := by
      simpa [(h.hasFieldCoords z i).left, (h'.hasFieldCoords z a).left] using hp
    exact (hw_unit (i, a) (CommRingCat.of ℂ) (e z) hp).ne_zero (by simp [hwG i a z hi ha, hz])
  obtain ⟨h_riem, h_χ, h_exp⟩ :=
    (h.isAppellHumbert.add h'.isAppellHumbert.neg).eq_exp_of_ne_zero hG hG_ne
  refine ⟨?_, fun l hl ↦ eq_of_div_eq_one ?_, G 0, fun i a z hi ha ↦ ?_⟩
  · simpa [add_neg_eq_zero] using h_riem
  · simpa [div_eq_mul_inv] using h_χ l hl
  · simp [hwG i a z hi ha, h_exp z, sub_eq_add_neg, mul_comm (G 0)]

end HasThetaCoords

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ArcExtension
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps

Let `A` be an abelian scheme over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction
field `ℂ`). Let `u : V / Λ ≅ A(O)` be a uniformisation (`New.Uniformisation`) with `Λ = u.lattice`,
and let `L` be a linear system whose coordinates are theta functions (`New.HasThetaCoords`).
Sections of `L` are read as functions on `V`. Lifts of translations then act by twisted
translations, and their commutators are given by the Weil pairing. With these tools, an additive map
`s' : V → A'(O)` that kills `Λ` and has theta coordinates is shown to come from a morphism `A ⟶ A'`
over `O`, not only over `ℂ`.

## Main definitions and results

* `New.Variety.isSeparatingFamily_atGeneric_of_surjective`: the complex points `New.atGeneric` of
  the sections are dense in `A`.
* `New.Variety.thetaEval`, `New.Variety.exists_theta_evaluation`: `H⁰(L)` embeds in the
  functions on `V`, and lifts of translations (`New.Variety.IsTranslationLift`) act by multiples
  of the twisted translations `New.RealComplexForm.thetaShift`.
* `New.Variety.lift_commutator_iff_weil_pairing`: the commutator of two lifts is given by the
  Riemann phase `New.RealComplexForm.riemannPhase`.
* `New.Variety.exists_sections_of_translation_stable`: one scalar puts a finite family of theta
  functions in a stable `O`-module. No orbit of the dual lattice consists only of common zeros.
* `New.Variety.exists_section_of_hasThetaCoords`: a section of `π : A' ⟶ A` through the points
  `s' z`.
* `New.Variety.exists_hom_of_hasThetaCoords`: a homomorphism `A ⟶ A'`, obtained from its graph in
  `A × A'`.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.H0`: The R-module of global sections of L, for a scheme X over R; a section `r`
  has a component `r.val i` (a `New.PointFn`) in each chart `i`.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Variety.IsTranslationLift`: The R-linear endomorphism Φ of H⁰(L) is pull-back along the
  translation t_z by the section z followed by some isomorphism t_z^*L ≅ L.

## Relation to the literature

Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre. Here
only maps of complex tori that multiply a theta polarisation by an integer are treated, where the
kernel of the polarisation is killed by a unit of the ring, over any valuation ring of the complex
numbers (not noetherian, any rank). The map and the identity of line bundle classes extend together,
and points extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990),
1.2/8 and 4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L.
Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

See also `Lib.Shimura.IntegralModel.UniversalFamily` and `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

namespace New.Variety

section SectionComponents

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {R : Type} [CommRing R]
  [X.Over (Spec ⟨R⟩)]

lemma _root_.GRHReadable.New.LineBundle.H0.isSection_val (r : L.H0 R) : L.IsSection r.val :=
  r.prop.left

/-- At a point that lands in the charts `i` and `j`, the components of a global section `r`
differ by the transition function: `r i = g_ij · r j`. -/
lemma _root_.GRHReadable.New.LineBundle.H0.val_eq_transition_mul (r : L.H0 R) (i j : ι)
    (A : CommRingCat) (t : Spec A ⟶ X) (hi : LandsIn t (L.opens i)) (hj : LandsIn t (L.opens j)) :
    r.val i A t = L.transition i j A t * r.val j A t :=
  (LineBundle.H0.isSection_val r).right i j A t hi hj

end SectionComponents

/-! ## Sections along a uniformisation as theta functions -/

section ComplexComparison

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Over _root_.GRHReadable.New.ValuativeArc _root_.Function _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant

variable {V ι κ : Type} [FinComplexSpace V]
  {O : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

/-- Let A be a smooth proper scheme over a valuation ring O with fraction field ℂ, and let
s : Z → (sections of A over O) be surjective. Then A is reduced and the complex points
`atGeneric s z` (the sections restricted to the generic point `Spec ℂ` of `Spec O`) are dense in
A. -/
lemma isSeparatingFamily_atGeneric_of_surjective [Smooth A.hom] [IsProper A.hom] {Z : Type}
    {s : Z → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
    (hs_surj : Function.Surjective s) :
    IsSeparatingFamily (atGeneric s) := by
  -- `A` is reduced because its generic fibre is reduced and scheme-theoretically dominant
  refine ⟨isReduced (Limits.pullback.fst A.hom genericPt), ?_⟩
  -- the generic point is dense in `Spec O`; `Spec ℂ` has a single point
  have h_dense :
      IsDenseFamily fun _ : Spec (.of ℂ) ↦ (genericPt : Spec (.of ℂ) ⟶ Spec (.of O)) := by
    -- `convert`: the two sides differ only in the point of the one-point space `Spec ℂ`
    convert (ValuativeArc.genericPt (O := O)).denseRange
    exact congrArg _ (by subsingleton)
  refine h_dense.of_fibres A.hom fun _ y hy ↦ ?_
  -- by the valuative criterion every complex point over `genericPt` comes from a section
  obtain ⟨z, hz⟩ := bijective_restrict_genericPt.surjective.comp hs_surj (homMk y hy)
  exact ⟨z, congrArg (fun g ↦ g.left) hz⟩

section ThetaEval

variable {L : LineBundle A.left κ} {χ : V → ℂ} {θ : V → κ → ℂ} {Λ : Submodule ℤ V}
  {s : V → (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A)}
  {B : ThetaTori.LatticeForm Λ}

/-- For theta coordinates `θ` of `L` along `s`, a chart in which `θ z` does not vanish. -/
noncomputable def thetaChart (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (z : V) : κ :=
  (h.hasFieldCoords z).exists_ne_zero.choose

/-- The theta function `θ z` does not vanish in the chart `thetaChart h z`. -/
lemma apply_thetaChart_ne_zero (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (z : V) :
    θ z (thetaChart h z) ≠ 0 :=
  (h.hasFieldCoords z).exists_ne_zero.choose_spec

/-- Sections of `L` read as functions on `V`, for theta coordinates `θ` of `L` along `s`: a
section `r` goes to `z ↦ θ z i * r_i (s z)` for a chart `i` with `θ z i ≠ 0`. The value does not
depend on the chart (`New.Variety.thetaEval_eq_iff`). -/
noncomputable def thetaEval (h : HasThetaCoords Λ (atGeneric s) L B χ θ) : L.H0 O →ₗ[O] V → ℂ :=
  .pi fun z ↦ θ z (thetaChart h z) •
    { toFun r := r.val (thetaChart h z) (CommRingCat.of ℂ) (atGeneric s z)
      map_add' := by simp
      map_smul' := by simp [H0_smul, atGeneric, ValuativeArc.genericPt_eq, Algebra.smul_def] }

/-- `thetaEval h r` is the function `g` exactly when `r_i = g / θ_i` at each point `s z`, in each
chart `i` with `θ z i ≠ 0`. -/
lemma thetaEval_eq_iff (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (r : L.H0 O) (g : V → ℂ) :
    thetaEval h r = g ↔ ∀ (i : κ) (z : V),
      θ z i ≠ 0 → r.val i (CommRingCat.of ℂ) (atGeneric s z) = g z / θ z i := by
  -- the chart does not matter: `θ z i * r i = θ z j * r j` if `θ z i` and `θ z j` are not zero
  constructor
  · rintro rfl i z hi
    simp [thetaEval, LineBundle.H0.val_eq_transition_mul r i (thetaChart h z),
      h.hasFieldCoords .., field, apply_thetaChart_ne_zero h, hi]
  · -- at each `z` the value of `thetaEval h r` is read in the chart `thetaChart h z`
    intro h_val
    funext z
    simp [thetaEval, h_val _ z (apply_thetaChart_ne_zero h z), mul_div_cancel₀,
      apply_thetaChart_ne_zero h]

/-- `thetaEval h` sends the coordinate sections to the theta functions. -/
lemma thetaEval_coordSection (h : HasThetaCoords Λ (atGeneric s) L B χ θ) (i : κ) :
    thetaEval h (coordSection h.isLinearSystem i) = fun z : V ↦ θ z i := by
  simp +contextual [thetaEval_eq_iff, coordSection, h.hasFieldCoords .., field]

end ThetaEval

variable [IsAbelianScheme A]
  {L : LineBundle A.left κ} (u : Uniformisation A V) {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ} {θ : V → κ → ℂ} (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)

/-- Along a uniformisation, `thetaEval h` is injective: the points `atGeneric u.expMap z` are
dense, so sections that agree there are equal. -/
lemma thetaEval_injective (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ) :
    Function.Injective (thetaEval h) := by
  intro r r' hr
  -- in each chart `i` with `θ z i ≠ 0`, a section `s` has the value `thetaEval h s z / θ z i`
  have h_val (s : L.H0 O) : ∀ (i : κ) (z : V), θ z i ≠ 0 →
      s.val i (CommRingCat.of ℂ) (atGeneric u.expMap z) = thetaEval h s z / θ z i :=
    (thetaEval_eq_iff h s (thetaEval h s)).mp rfl
  refine H0_ext fun hi hi' ↦ (isSeparatingFamily_atGeneric_of_surjective u.surjective).pointFn_ext
    hi hi' ?_
  simp +contextual [h.hasFieldCoords .., h_val, hr]

/-- Along a uniformisation, a lift `Φ` of the translation by `u.expMap a` acts through
`thetaEval h` as a multiple of the shift `B.thetaShift a`. -/
lemma exists_thetaEval_eq_smul_thetaShift
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    (a : V) (Φ : Module.End O ↥(L.H0 O)) (hΦ : IsTranslationLift L (u.expMap a) Φ) :
    ∃ c : ℂ, ∀ r : ↥(L.H0 O), thetaEval h (Φ r) = c • B.thetaShift a (thetaEval h r) := by
  -- the frame `w` compares the coordinates `θ` of `L` with the shifted ones of its translate:
  -- by `riemannForm_eq_of_isFrame` it is a constant `c` times their quotient and an exponential
  -- factor, the one in `thetaShift`
  obtain ⟨w, hw, h_pull⟩ := hΦ
  obtain ⟨-, -, c, hc⟩ := h.riemannForm_eq_of_isFrame (h.pull_translate (u.atGeneric_add a)) hw
    u.holomorphicAt u.atGeneric_add_of_mem
  refine ⟨c, fun r ↦ (thetaEval_eq_iff h _ _).mpr fun i z hi ↦ ?_⟩
  simp [h_pull _ _ (thetaChart h (z + a)), hc, apply_thetaChart_ne_zero h, hi, ← u.atGeneric_add,
    thetaShift_apply, h.hasFieldCoords .., thetaEval, field]

include h

/-- Weil pairing: let L have theta coordinates for B, and let Φ, Ψ lift to L^m the translations
by the images of a, b. Then ΦΨ = c·ΨΦ on all coordinates if and only if
c = exp(2πi m E(a,b)), E the Riemann form of B. -/
lemma lift_commutator_iff_weil_pairing {m : ℕ} {a b : V} {c : O}
    {Φ Ψ : Module.End O ↥((L.pow m).H0 O)}
    (hΦ : IsTranslationLift (L.pow m) (u.expMap a) Φ)
    (hΨ : IsTranslationLift (L.pow m) (u.expMap b) Ψ) :
    (∀ (l : (L.pow m).IsLinearSystem) (i : Fin m → κ),
        Φ (Ψ (coordSection l i)) = c • Ψ (Φ (coordSection l i))) ↔
      algebraMap O ℂ c = (m • B).riemannPhase a b := by
  -- Under the embedding `T` of sections into functions, `Φ` and `Ψ` act as multiples of the shifts
  -- by `a` and `b`, which commute up to the factor given by the Riemann form.
  let T : (L.pow m).H0 O →ₗ[O] V → ℂ := thetaEval (h.pow m)
  have hT_inj : Function.Injective T := thetaEval_injective u (h.pow m)
  obtain ⟨α, hα⟩ : ∃ α : ℂ, ∀ s : (L.pow m).H0 O, T (Φ s) = α • (m • B).thetaShift a (T s) :=
    exists_thetaEval_eq_smul_thetaShift u (h.pow m) a Φ hΦ
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ s : (L.pow m).H0 O, T (Ψ s) = β • (m • B).thetaShift b (T s) :=
    exists_thetaEval_eq_smul_thetaShift u (h.pow m) b Ψ hΨ
  have h_comm_T (s : (L.pow m).H0 O) : T (Φ (Ψ s)) = (m • B).riemannPhase a b • T (Ψ (Φ s)) := by
    simp [T, hα, hβ, (h.pow m).isAppellHumbert.thetaShift_comm a, funext_iff, field]
  constructor
  · intro h_comm
    -- compare the two factors on a coordinate `i` whose theta function does not vanish at `0`
    obtain ⟨i, hi⟩ := ((h.pow m).hasFieldCoords 0).exists_ne_zero
    set x : (L.pow m).H0 O := coordSection (h.pow m).isLinearSystem i
    have hx : T x ≠ 0 := (thetaEval_coordSection (h.pow m) i).trans_ne (ne_iff.mpr ⟨0, hi⟩)
    have h_ne : T (Ψ (Φ x)) ≠ 0 := by
      simpa [map_eq_zero_iff, hT_inj, hΨ.injective, hΦ.injective] using ne_zero_of_map hx
    have h_eq : algebraMap O ℂ c • T (Ψ (Φ x)) = T (Φ (Ψ x)) := by simp [x, h_comm]
    exact smul_left_injective ℂ h_ne (h_eq.trans (h_comm_T _))
  · -- if `c` is the Riemann phase, both sides agree after the injective `T`
    intro hc
    simp [← hT_inj.eq_iff, h_comm_T, ← hc]

end ComplexComparison

/-!
## Extension of linear maps to sections and homomorphisms over an arc

`New.HasThetaCoords` says that the coordinates of a linear system at the complex points
`New.atGeneric` are theta functions of type `(B, χ)`. Standing hypotheses: `N` has such coordinates
along `u.expMap`, and the Riemann form of `B` is positive (an instance `IsPosRiemann B`). Further,
`n` is a unit of `O`, and every `a` in the dual lattice of `B` has `n • a ∈ u.lattice`, and the
translation by `u.expMap a` lifts to `N`. Also `s'` kills `u.lattice`, `A'` is proper over `O`, and
`M` is a projective embedding of `A'`.
-/

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNonarchimedeanGroupUnits𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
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

/-- Under each embedding of the CM type, `ξ` lies on the positive imaginary axis. -/
lemma xi_im_pos_and_re_eq_zero (v : InfinitePlace E) : 0 < (Φ v D.ξ).im ∧ (Φ v D.ξ).re = 0 :=
  ⟨D.xi_im_pos v, D.xi_re_eq_zero v⟩

/-- The laws of a class `c` in the Picard group of `A`, for all points `x`, `y` of `A` with values
in a scheme `T` over `S`: (a) the parallelogram law `New.Pic.ParallelogramLaw`; (b)
`⟨β x, y⟩ = ⟨x, (1 - β) y⟩` for the pairing `New.Pic.pairing`, where `1 - β = star β`; (c) the
pull-back of `c` along `y` is `⟨β y, y⟩` plus its pull-back along `0` (`x` plays no part here). The
three laws are read with `HasClassLaws.parallelogramLaw`, `pairing_smul_beta` and `atPoint_eq`. -/
def HasClassLaws {S : AlgebraicGeometry.Scheme} {A : CategoryTheory.Over S} [AddObj (S := S) A]
    [ModuleObj (𝓞 E) A] (c : Pic A.left) : Prop :=
  -- (a) the parallelogram law
  c.ParallelogramLaw ∧
  ∀ ⦃T : CategoryTheory.Over S⦄ (x y : T ⟶ A),
    -- (b) `1 - β`, the conjugate of `β`, is adjoint to `β`
    c.pairing (D.β • x) y = c.pairing x ((1 - D.β) • y) ∧
    -- (c) the pairing determines the class up to its value at `0`
    c.atPoint y = c.pairing (D.β • y) y + c.atPoint 0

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

variable (D g ℓ V) in
/-- A theta torus is a polarised period map in which ℓ is a reflection and multiplication by c̄ is
adjoint to multiplication by c for B. Also, some isomorphism V ≅ `New.Variety.BallFibre` makes each
a ∈ O_E act by Φ_{v₀}(a) on the line, by its conjugate on the complement, and by Φ_w(a) at each
place w ≠ v₀. -/
structure ThetaTorus extends PeriodMap D g ℓ V where
  /-- The matrix `ℓ` is a reflection. -/
  reflection : IsReflection ℓ
  /-- The adjoint for `automorphyForm` of multiplication by `c ∈ 𝓞 E` is multiplication by
  `star c`. -/
  adjoint (c : 𝓞 E) (y z : V) :
      automorphyForm (toPeriodMap.intAction c y) z = automorphyForm y
        (toPeriodMap.intAction (star c) z)
  /-- In suitable coordinates `a ∈ 𝓞 E` acts diagonally: at `v₀` by `Φ v₀ a` on the line and by its
  conjugate on the complement, and by `Φ w a` at each place `w ≠ v₀`. -/
  exists_std_equiv : ∃ e : V ≃ₗ[ℂ] BallFibre E D.Index, ∀ a : 𝓞 E,
    e.1 ∘ₗ toPeriodMap.intAction a ∘ₗ e.symm.1 =
      .prodMap (.prodMap (Φ v₀ a.val • 1) (star (Φ v₀ a.val) • 1)) (.piMap (Φ ·.1 a • 1))

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.TameGaussSum
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`, used here). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-! ## First facts on tame local characters -/

namespace New.TameLocalChar

open _root_.GRHReadable.New.SemilocalField

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

/-- For a tame character χ and s in O, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero
elsewhere) is unchanged by adding ϖ s: it is invariant under translation by ϖ O. -/
lemma invOnUnits_uniformizer_mul_add {s : F} (hs : s ∈ O) (x : F) :
    invOnUnits χ ((ϖ : Fˣ) * s + x) = invOnUnits χ x := by
  have h_mem : ((ϖ : Fˣ) : F) * s ∈ O := mul_mem ϖ_mem hs
  by_cases hx : x ∈ O
  · -- On `O` the function factors through the reduction `h.reduction`, which kills `ϖ * s`.
    have h_zero : h.reduction ⟨(ϖ : Fˣ) * s, h_mem⟩ = 0 :=
      (h.reduction_surjective_and_eq_zero_iff.right _).mpr (by simpa using hs)
    have h_factor : ∀ z : O, invOnUnits χ (z : F) = h.resChar (h.reduction z) :=
      h.isPrimitive_resChar_and_invOnUnits_eq.right
    calc
      _ = h.resChar (h.reduction (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)) :=
        h_factor (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)
      _ = invOnUnits χ x := by rw [map_add, h_zero, zero_add, ← h_factor]
  · -- Off `O` both sides vanish, since `ϖ * s + x` is not in `O` either.
    simp [invOnUnits, IsIntegralUnit, add_mem_cancel_left h_mem, hx]

/-- For a tame character χ, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero elsewhere) is
locally constant. -/
lemma isLocallyConstant_invOnUnits : IsLocallyConstant (invOnUnits χ) := by
  -- The function is unchanged by adding an element of `ϖ * O`, a neighbourhood of zero.
  have h_nhds : {y : F | ((ϖ⁻¹ : Fˣ) : F) * y ∈ O} ∈ nhds 0 :=
    (isOpen_O.preimage_of_continuous (f := fun y ↦ ((ϖ⁻¹ : Fˣ) : F) * y)).mem_nhds (by simp)
  refine isLocallyConstant_of_eventually_add (.mono h_nhds fun y hy x ↦ ?_)
  simpa [add_comm] using h.invOnUnits_uniformizer_mul_add hy x

end New.TameLocalChar

/-! ## Integral frames and the local Gauss sum -/

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/
end GRHReadable
end


