-- Prove2me | Definitions.hex_08.hex_9d.Def_GRHReadableT087
-- name    : GRHReadableT087
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:28:04.887219+00:00
-- url     : https://prove2.me/theorems/089d3ce0-d6cf-5491-a538-9034b9239cbd
-- title:
--   Definitions bundle GRHReadableT087 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 30 declarations of that development: 8 definitions, 1 instance and 21 theorems. The definitions and types are `GRHReadable.New.HasSimpleZero`, `GRHReadable.New.OddPart.principalUnits`, `GRHReadable.New.Variety.HodgeTatePair.tensorContractionCocycle`, `GRHReadable.New.Variety.HodgeTatePair.toGeneric`, `GRHReadable.New.Variety.HodgeTatePair.wedgePairing`, `GRHReadable.New.Variety.PairRestrictBijective`, `GRHReadable.New.Variety.restrictToPairs`, `GRHReadable.New.Variety.thickeningOver.oneSubMu`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.TestFunction`, `Lib.ClassField.LocalDuality.CrystallineDuality`, `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.Cohomology.PointClass.LinearIndependence`, `Lib.Cohomology.PointClass.ProjectiveNonvanishing`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.PadicComparison.HodgeTate.Map`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT071`, `GRHReadableT072` and `GRHReadableT073` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT101`, `GRHReadableT102`, `GRHReadableT103`, `GRHReadableT105` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_70.hex_95.Def_GRHReadableT066
import Definitions.hex_9f.hex_b9.Def_GRHReadableT071
import Definitions.hex_ef.hex_4a.Def_GRHReadableT072
import Definitions.hex_32.hex_73.Def_GRHReadableT073

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Multiplicative

namespace New

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

/-- The matrix `g` has entries in `O_w`, and `0` is a simple root of its characteristic polynomial
modulo `w`. -/
def HasSimpleZero (g : GL n (LocField w)) : Prop :=
  (∀ i j : n, Valued.v (g i j) ≤ 1) ∧ (g.1.map residueOrZero).charpoly.rootMultiplicity 0 = 1

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

instance instFinitePadicIntCarrier : Module.Finite ℤ_[p] L := .trans O _

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeffActionPadicTestGenericCoeff _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.isSeparatedFunctor_algPointsOf _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reduced coincidences and the fixed point formula in Hodge cohomology

Let `W`, `X` be functors from `k`-algebras to sets (`New.Variety.CommAlg k ⥤ Type 1`), standing for
schemes, and let `u c : W ⟶ X` be two maps. A coincidence is a point `x` of `W` with `c x = u x`.
The file proves the fixed point formula in Hodge cohomology `Hdg^d(W)`, that is
`HodgeH (freeAb.obj W) d`, computed on square-zero extensions `A ⊕ M`: a pulled-back diagonal class
is a sum of point classes `New.Variety.pointClass d w` over the coincidences, weighted by Jacobian
determinants. If `k` is algebraically closed, `X` is separated, every `k[ε]`-valued coincidence is
constant and finitely many charts of `W` contain all field-valued coincidences, then the
coincidences form a finite set of rational points, which carry these local terms.

## Main definitions and results

* `New.Variety.ConstIfCoincident`, `New.Variety.IsCoincidenceSet`: reduced coincidences, and a
  finite set of rational points that lists them all.
* `New.Variety.HasJacobianRatio`: the local term, the determinant of `(t du - dc) (du - dc)⁻¹`.
* `New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`: a tangent polynomial `P` with `P 1 ≠ 0`
  gives this term as `P t / P 1`; by `New.Variety.IsTangentPoly.constIfCoincident` the coincidences
  at that point are then reduced.
* `New.Variety.scaledGraph`: the graph of `(u, c)` twisted by the scaling of `M` by `t` in the first
  factor.
* `New.Variety.exists_diagonal_local_terms`: the class `δ` of the diagonal, pulled back along this
  twisted graph, is `∑ n w • pointClass d w` over the coincidences `w` of `u` and `c`, where `n w`
  is the determinant of a matrix `N` with `t du - dc = N (du - dc)` at `w`
  (`New.Variety.HasJacobianRatio`).
* `New.Variety.IsPointSum.cup_pointClass`: the external product of the class of a point of `X` and
  the class of a point of a curve is the class of the product point.

Notions from other files:
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.
* `New.Variety.symbolClass`: The Grothendieck symbol [dT/T] in Hdg^d(𝔸^d, 𝔸^d ∖ 0); its pull-back
  along a tuple f of functions is the symbol [df/f].
* `New.Variety.IsPointSum`: A relative class has multiplicity n z at each z in s: on some chart
  containing z it restricts to n z times the symbol [dg / g] of functions g that cut out z.
* `New.Variety.IsTangentPoly`: at a point `y ∈ W(k)`, the tangent map `dc` on the tangent space of
  dimension `d` is injective, `du = dc ∘ B`, and `P t = P 0 * det (1 - t B)`.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.offPoints`: for a set s of k-points of X, the subfunctor of the points none of whose
  values in fields comes from s.
* `New.Variety.exteriorAlg`, `CategoryTheory.Functor.mulPairing`: the exterior algebra ⋀_A M of a
  pair (A, M), and the pairing given by its multiplication (the wedge product of coefficients in the
  cup product).
* `New.Variety.freeAb.prod`: for set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y], [(x,
  y)] ↦ [x] ⊗ [y].

## Relation to the literature

Known result: the fixed point formula in Hodge cohomology, with local terms computed by
Grothendieck symbols. Here the setting is characteristic 0 and smooth separated varieties with a
finite atlas, with cohomology taken as Ext of functors. The class of the diagonal and Künneth
surjectivity for X×X are not proved here; they come from `exists_diagonal_class` and `kunneth` in
other files. Here the point classes are multiplied for a product with a curve, and the pull-back of
the diagonal class along reduced coincidences is given as a weighted sum of point classes. Source:
Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K. Rülling, Higher
direct images of the structure sheaf in positive characteristic, Algebra & Number Theory 5 (2011)
693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge cohomology, Proc. Indian
Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality (1966) III.9 for the
symbol.

See also `Lib.Cohomology.WoodsHole` and `Lib.Cohomology.PointClass.LinearIndependence`.
-/

namespace New.Variety

/-!
## Reduced coincidences and their Jacobian determinants

A chart `New.Variety.EtaleChart d X` is an affine open of `X` with `d` étale coordinates, given by a
ring `R` and a point of `X` in `R`; its locus `New.Variety.EtaleChart.locus` is the open subfunctor
of the points that come from `R`. Tangent vectors are `k[ε]`-points; `New.Variety.SqZeroExt.fst` is
the map `k ⊕ M → k` (so `k[ε] → k`) and `New.Variety.structureMap` the structure map of a
`k`-algebra.
-/

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

section FixedPointFormula

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.CommAlgCat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.HodgeTest _root_.Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

/-- The fixed point formula. If `X` has an atlas of dimension `d`, some `δ` in `Hdg^d(X × X)` pulls
back, as `δ.baseChange` (`δ` read on `E`-algebras through `restrictAlg k E`), along
`scaledGraph t u c` to `∑ w ∈ s, n w • pointClass d w` whenever the coincidences of `u`, `c` are
reduced and form `s`, with Jacobian ratio `n w` at `w ∈ s`. -/
lemma exists_diagonal_map_scaledGraph_eq_sum_pointClass (hX : HasAtlas d X) :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d,
      ∀ {E : Type} [Field E] [CharZero E] [Algebra k E] {W : CommAlg E ⥤ Type 1}
        [IsSeparatedFunctor W] [IsChartCovered d W] (u c : W ⟶ restrictAlg k E ⋙ X)
        (s : Finset (W.obj (of E E))) (t : E) (n : W.obj (of E E) → E),
        IsCoincidenceSet u c s → (∀ w ∈ s, HasJacobianRatio u c d t (n w) w) →
          H.map hodgeCoeff (freeAb.map (scaledGraph t u c)) d δ.baseChange =
            ∑ w ∈ s, n w • pointClass d w := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_local_terms hX
  exact ⟨δ, fun u c s t n hs hJ ↦ (hδ u c s t n hs hJ).2⟩

/-- The classes of the `k`-points of `X`, where `X` has an atlas of charts with `d` étale
coordinates (`HasAtlas d X`). There is a degree-`d` Hodge class `δ` on `X × X` such that for every
`k`-point `z`: (a) some class with support `z` has multiplicity `1` at `z`; (b) the class of `z` is
the pull-back of `δ` along `x ↦ (z, x)`; (c) for every separated `W` whose field-valued points lie
in charts with `d` coordinates, and every `u : W ⟶ X` whose coincidences with the constant map at
`z` form the reduced finite set `s`, the pull-back of the class of `z` along `u` is the sum of the
classes of the points of `s`. -/
lemma exists_diagonal_pointClass [hX : HasAtlas d X] :
    ∃ δ : HodgeH (freeAb.obj (X ⊗ X)) d, ∀ z : X.obj (of k k),
      -- (a)
      (∃ ξ : HodgeH (relFreeAb (offPoints {z})) d, IsPointSum {z} 1 ξ) ∧
      -- (b)
      HodgeH.map (freeAb.map (lift (constMap z) (𝟙 X))) δ = pointClass d z ∧
      -- (c)
      ∀ {W : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] (u : W ⟶ X)
        (s : Finset (W.obj (of k k))), IsCoincidenceSet (constMap z) u s →
          HodgeH.map (freeAb.map u) (pointClass d z) = ∑ w ∈ s, pointClass d w := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_local_terms hX
  refine ⟨δ.baseChange, fun z ↦ ?_⟩
  -- The fixed point formula for the constant map `constMap z` with `t = 1`: all ratios are `1`.
  have formula {W : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] (u : W ⟶ X)
      (s : Finset (W.obj (of k k))) (hs : IsCoincidenceSet (constMap z) u s) :
      (∃ ξ : HodgeH (relFreeAb (offPoints s)) d, IsPointSum (X := W) s 1 ξ) ∧
        H.map _ (freeAb.map (scaledGraph 1 (constMap z) u)) d (δ.baseChange (k := k)) =
          ∑ w ∈ s, pointClass d w := by
    -- The identity matrix has determinant `1` and relates `du - dc` to itself.
    have ratio_one (w : W.obj (of k k)) : HasJacobianRatio (E := k) (constMap z) u d 1 1 w :=
      fun A _ ↦ ⟨1, Matrix.det_one, fun v α γ _ _ _ ↦ by rw [one_smul, Matrix.one_mulVec]⟩
    obtain ⟨h_pts, h_sum⟩ := hδ (E := k) (constMap z) u s 1 1 hs fun w _ ↦ ratio_one w
    exact ⟨h_pts, h_sum.trans (Finset.sum_congr rfl fun w _ ↦ one_smul _ _)⟩
  -- For `u = 𝟙 X` the only coincidence is `z`.
  have coin_id : IsCoincidenceSet (constMap z) (𝟙 X) {z} := by
    refine ⟨?_, by simp [constMap]⟩
    rintro _ (rfl : _ = X.map structureMap z)
    exact (map_map_structureMap ..).symm
  obtain ⟨h_pts, h_cl⟩ := formula (𝟙 X) {z} coin_id
  rw [Finset.sum_singleton] at h_cl
  rw [Finset.coe_singleton] at h_pts
  refine ⟨h_pts, h_cl, ?_⟩
  intro W hW_sep hW_cov u s hs
  -- Pull the formula for `𝟙 X` back along `u`.
  have pr_comp : sqZeroExt.whiskerLeft (freeAb.map u) ≫
      freeAb.map (scaledGraph 1 (constMap z) (𝟙 X)) = freeAb.map (scaledGraph 1 (constMap z) u) :=
    freeAb.hom_ext (Y := _ ⋙ _)
  rw [← (formula u s hs).2, ← h_cl, ← pr_comp]
  exact (map_comp ..).symm

/-- If `X` has an atlas of dimension `d`, then for every `k`-point `z` of `X` some class of degree
`d` relative to the complement of `z` has multiplicity `1` at `z`. -/
lemma exists_isPointSum_singleton [HasAtlas d X] (z : X.obj (of k k)) :
    ∃ ξ : HodgeH (relFreeAb (offPoints {z})) d, IsPointSum {z} 1 ξ := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_pointClass (d := d) (X := X)
  exact (hδ z).1

/-- Let `X` have an atlas of dimension `d`, `z` a `k`-point of `X`, and `u : W ⟶ X` a map from a
separated `W` covered by charts of dimension `d` whose fibre over `z` is reduced and is the finite
set `s` (`IsCoincidenceSet (constMap z) u s`). Then `u` pulls the class of `z` back to the sum of
the classes of the points of `s`. -/
lemma map_pointClass_eq_sum_of_isCoincidenceSet [HasAtlas d X] {z : X.obj (of k k)}
    {W : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] (u : W ⟶ X)
    (s : Finset (W.obj (of k k))) (hs : IsCoincidenceSet (constMap z) u s) :
    HodgeH.map (freeAb.map u) (pointClass d z) = ∑ w ∈ s, pointClass d w := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_pointClass (d := d) (X := X)
  exact (hδ z).2.2 u s hs

end FixedPointFormula

end New.Variety

/-!
## The product of a point class with a point class of a curve

`New.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`New.Variety.HodgeH`) the external
product (`New.Variety.cup`) of the classes `New.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`New.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCategory _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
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

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.IsLocalization _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Variety.PadicTest _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.Quot _root_.Algebra.FormallySmooth _root_.RingHom.FormallySmooth _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

namespace thickeningOver

/-! ### The square-zero extension `0 → c.GenericRing → c.Thickening → c.GenericRing → 0` -/

/-- For a `p`-adic test `c` with ring `R`, `proj c : W(R♭)[1/p] / (ker θ)² → R[1/p]` is the map
induced by `θ`, and `mulMu c : R[1/p] → W(R♭)[1/p] / (ker θ)²` sends `θ(x)` to the class of `μx`,
where `μ = [ε] − 1`. The sequence `0 → R[1/p] → W(R♭)[1/p] / (ker θ)² → R[1/p] → 0` given by
`mulMu c` and `proj c` is exact: `proj c` is surjective, `mulMu c` is injective, and the image of
`mulMu c` is the kernel of `proj c`. -/
lemma exact_mulMu_proj :
    Surjective (proj c) ∧ Function.Injective (mulMu c) ∧ Exact (mulMu c) (proj c) := by
  -- `ker thetaGeneric = (ξ)` and `μ = ξ τ` with `t = θ(τ)` a unit of `c.GenericRing`; so `mulMu`
  -- is, up to the unit `t`, the isomorphism `c.GenericRing ≅ (ξ) / (ξ²)`.
  obtain ⟨h_proj_surj, h_ker_eq⟩ := c.thickeningProj_surjective_and_ker_thetaGeneric
  obtain ⟨t, ht⟩ : IsUnit (c.genericStructureMap (theta tau)) :=
    (IsUnit.mk0 ((theta tau : OC) : ℂ_[p]) (by simp)).map c.genericStructureMap
  have h_mulMu_eq_iff (y : Localization.Away (p : WittVector p c.TiltRing)) (a : c.GenericRing) :
      mulMu c a = Ideal.Quotient.mk (ker c.thetaGeneric ^ 2) (algebraMap Ainf _ xi * y) ↔
        t * a = c.thetaGeneric y := by
    obtain ⟨b, rfl⟩ := h_proj_surj a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [mulMu_thickeningProj]
    change Ideal.Quotient.mk _ (algebraMap Ainf _ mu * x) = _ ↔ t * c.thetaGeneric x = _
    rw [Ideal.Quotient.eq, ht, ← thetaGeneric_algebraMap_ainf, ← map_mul]
    -- Both sides say `ξ ∣ τ x - y`, as `ker θ = (ξ)`.
    rw [← sub_mem_ker_iff, h_ker_eq, span_singleton_pow]
    -- Cancel the regular element `ξ` from `ξ² ∣ ξ (τ x - y)`.
    have h_cancel : algebraMap Ainf _ xi * algebraMap Ainf _ xi ∣
          algebraMap Ainf _ xi * (algebraMap Ainf _ tau * x - y) ↔
        algebraMap Ainf _ xi ∣ algebraMap Ainf _ tau * x - y :=
      (isLeftRegular_xi c).dvd_cancel_left
    simpa [← xi_mul_tau, mul_assoc, ← mul_sub, mem_span_singleton, sq, -isUnit_map_iff] using
      h_cancel
  have h_inj : Function.Injective (mulMu c) := by
    -- injectivity is the case `y = 0`; `using!` is needed since the class of `0` and the unit `t`
    -- match the ring `genericOver.obj c` only after unfolding.
    simpa [injective_iff_map_eq_zero'] using! h_mulMu_eq_iff 0
  refine ⟨h_proj_surj, h_inj, ?_⟩
  rintro ⟨x⟩
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- an element `ξ y` of the kernel is the image of `t⁻¹ θ(y)`
    obtain ⟨y, rfl⟩ : algebraMap Ainf (Localization.Away (p : WittVector p c.TiltRing)) xi ∣ x :=
      mem_span_singleton.mp (h_ker_eq.le hx)
    -- The witness `t⁻¹ * θ(y)` is left to unification: written out, its ring `c.GenericRing`
    -- does not match `genericOver.obj c`.
    exact ⟨_, (h_mulMu_eq_iff y _).mpr (t.mul_inv_cancel_left _)⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact proj_mulMu c a

end thickeningOver

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.Map
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.New.Variety.HodgeTatePair end GRHReadable.New.Variety.HodgeTatePair
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate maps λ_h on pairs (S, M): construction, properties and restriction

The field `k` is embedded in `ℚ̄_p`, so it has characteristic zero. For a `p`-adic test `S`, put
`T = S[1/p]`, and let `B_S = W(S^♭)[1/p] / (ker θ)²` be the square-zero extension
`New.Variety.thickeningOver` of `T` by `T`.
Put `B_{S,M} = B_S ×_T (T ⊕ M)`. All groups are `Ext` groups of functors to abelian groups
(`New.Variety.H`). On pairs `(S, M)` with `M = T ^ n`, the Hodge–Tate map `λ_h` restricts a Hodge
class to the pairs. It then composes it with the `h`-th Yoneda power of the class of a contraction
cocycle, followed by the projection to degree zero. So `λ_h` lands in the cohomology of `N(B_{S,M})`
on pairs. This map is natural, turns scaling by `t` into multiplication by `t ^ h`, and satisfies a
binomial product rule.

## Main definitions and results

* `New.Variety.HodgeTatePair`: pairs `(S, M)` with `M = T ^ n`; a map has a semilinear part
  `M → T' × M'`.
* `New.Variety.HodgeTatePair.contractionPow`: the `h`-th Yoneda power of the class of the
  contraction cocycle `New.Variety.HodgeTatePair.contractionCocycle`, followed by the projection to
  degree zero. It is `k`-linear (`New.Variety.HodgeTatePair.act_comp_contractionPow`)
  and has weight `h` (`New.Variety.HodgeTatePair.scaleModule_comp_contractionPow`).
* `New.Variety.hodgeTateMap`: restrict a class of `New.Variety.HodgeH` to these pairs and compose
  with `contractionPow h`. `New.Variety.restrictToPairs` maps the degree-`n` cohomology of `N(T)` on
  `p`-adic tests to the same target `New.Variety.PairH`.
* `New.Variety.PairRestrictBijective`: restriction along `B_{S,M} → T` is bijective on cohomology in
  all degrees.
* `New.Variety.PairRestrictBijective.exists_hodgeTateMap_eq`: under this hypothesis,
  `hodgeTateMap h x` for `x` of degree `q` comes from a class of degree `q + h`.
* `New.Variety.IsChartCovered.pairRestrictBijective`: `PairRestrictBijective` holds for `ℤ[X]` if
  `X` is covered by étale charts. The map `B_{S,M} → T` is a square-zero extension
  (`New.Variety.HodgeTatePair.isSquareZero_toGeneric`), so the lifts of a point of a chart of
  dimension `n` are represented by one pair `(S, T ^ n)`.

Notions from other files:
* `New.Variety.PadicTest`: a p-adic test, a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.Cocycle`: a 1-cocycle from F to G, homomorphisms D(f): F(c) → G(d) for f: c → d, with
  D(gf) = G(g)D(f) + D(g)F(f); `D.cohomClass` is its class in Ext¹(F, G).
* `New.Variety.contraction`: for semilinear φ = (φ₀, φ₁): M → T' × M', the map ⋀M → ⋀M' that
  contracts with φ₀ and applies φ₁.
* `New.Variety.TotalH`: the total Ext group, the direct sum of the Ext^n(N,F) over all n ≥ 0;
  `comp x y` is the Yoneda product, `x` followed by `y`.
* `New.Variety.HodgeH`: Hodge cohomology of a functor N on k-algebras, Ext^q from (A, M) ↦ N(A ⊕ M)
  to (A, M) ↦ ⋀_A M on pairs of a k-algebra A and a free module M = A^ι.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## The site of Hodge–Tate pairs and powers of the contraction class

* `New.Variety.HodgeTatePair.pairAlg`: the ring `B_{S,M} = B_S ×_T (T ⊕ M)`, with its projections
  `New.Variety.HodgeTatePair.toSqZero` to `T ⊕ M` and `New.Variety.HodgeTatePair.toGeneric` to `T`.
* `New.Variety.HodgeTatePair.contractionCocycle`: contraction with the component `M → T'` is a
  1-cocycle from `Λ = ⋀_T M` to `Λ`.
-/

section HodgeTatePairs

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Variety.HodgeTest _root_.TrivSqZeroExt _root_.ExteriorAlgebra _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.CliffordAlgebra

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-! ### The category of pairs -/

variable (X : HodgeTatePair)

namespace HodgeTatePair

/-! ### The rings `B_{S,M}` -/

/-- The natural map of k-algebras B_S ×_T (T ⊕ M) → T: `toSqZero` followed by the projection
T ⊕ M → T, (s, m) ↦ s. -/
def toGeneric : pairAlg ⟶ toTest ⋙ genericOver := toSqZero ≫ {app _ := baseProj _}

/-! ### Coefficients, the contraction cocycle and its powers -/

/-- The natural map Λ ⊗ Λ → Λ given by the wedge product in ⋀_T M. -/
abbrev wedgePairing : abTensor formCoeff formCoeff ⟶ formCoeff :=
  toHodgeTest.whiskerLeft exteriorAlg.mulPairing

seal PadicTest.genericAlg in
/-- On pairs `(S, M)` of a `p`-adic test `S` and a free module `M = T^n` over `T = S[1/p]`, let `Λ`
be `(S, M) ↦ ⋀_T M`. `contractionPow h` is the class in total Ext from `Λ` to `(S, M) ↦ T` given by
the `h`-th Yoneda power of the contraction class in `Ext¹(Λ, Λ)`, followed by the projection of
`⋀ M` onto degree zero. This class has weight `h`: for `t : k`, precomposing it with the
endomorphism of `Λ` induced by `m ↦ t • m` (`HodgeTest.scaleModule`, which multiplies forms of
degree `d` by `t ^ d`) gives `t ^ h • contractionPow h`. -/
lemma scaleModule_comp_contractionPow (t : k) (h : ℕ) :
    pullbackAlong (toHodgeTest.whiskerLeft (scaleModule t hodgeCoeff)) (contractionPow h) =
      t ^ h • contractionPow h := by
  induction h with
  | zero =>
    -- scaling the module by `t` leaves the degree-zero component unchanged
    simp only [contractionPow, ← homClass_comp, pow_zero, one_smul]
    congr with c x
    have h_deg_zero (y : ExteriorAlgebra c.GenericRing (Fin c.rank → c.GenericRing)) :
        algebraMapInv (exteriorMap (t • LinearMap.id) y) = algebraMapInv y :=
      algebraMapInv_exteriorMap _ y
    exact congrArg ULift.up (h_deg_zero x.down)
  | succ h ih =>
    -- moving the scaling `s` past the cocycle `contractionCocycle` costs one factor `t`
    set s : formCoeff ⟶ formCoeff := toHodgeTest.whiskerLeft (scaleModule t hodgeCoeff)
    set m : formCoeff ⟶ formCoeff := toHodgeTest.whiskerLeft (CoeffAction.act t).asHom
    have h_comm : comp contractionCocycle.cohomClass (.homClass (s ≫ m)) =
        pullbackAlong s contractionCocycle.cohomClass := by
      refine contractionCocycle.cohomClass_naturality contractionCocycle s (s ≫ m)
        fun (c d : HodgeTatePair) (f : c ⟶ d) ↦ ext fun x ↦ ?_
      have h_smul (v : Fin c.rank → c.GenericRing) : f.snd (t • v) = t • f.snd v := by
        simpa using f.snd.map_smulₛₗ (t • 1) v
      -- `exteriorMapSnd` keeps the form degree, so it commutes with the scaling. In both inductions
      -- `LinearMap.map_smul_of_tower` is left out: it would pull `t` out of `ι (t • v)`, so that
      -- `h_smul` and the induction hypothesis no longer match.
      have h_snd_scale (y : ExteriorAlgebra c.GenericRing (Fin c.rank → c.GenericRing)) :
          exteriorMapSnd f.snd (exteriorMap (t • LinearMap.id) y) =
            exteriorMap (t • LinearMap.id) (exteriorMapSnd f.snd y) := by
        induction y using left_induction <;>
          simp [*, Algebra.algebraMap_eq_smul_one, -LinearMap.map_smul_of_tower]
      -- contraction lowers the form degree by one, which costs one factor `t`
      have h_contraction_scale (y : ExteriorAlgebra c.GenericRing (Fin c.rank → c.GenericRing)) :
          contraction f.snd (exteriorMap (t • LinearMap.id) y) =
            t • exteriorMap (t • LinearMap.id) (contraction f.snd y) := by
        induction y using left_induction with
        | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
        | add y y' hy hy' => simp [hy, hy']
        | ι_mul y v hy =>
          simp [hy, h_snd_scale, h_smul, -LinearMap.map_smul_of_tower]
          module
      exact congrArg ULift.up (h_contraction_scale x.down)
    calc pullbackAlong s (comp contractionCocycle.cohomClass (contractionPow h))
        = comp contractionCocycle.cohomClass (pullbackAlong s (t • contractionPow h)) := by
          rw [← comp_assoc_of_sq h_comm, ← pullbackAlong_pullbackAlong, act_comp_contractionPow]
      _ = t ^ (h + 1) • contractionPow (h + 1) := by
          rw [comp_smul, ih, smul_smul, comp_smul, pow_succ', contractionPow]

end HodgeTatePair

end HodgeTatePairs

/-! ## The Hodge–Tate maps λ_h: naturality, scaling and the product rule -/

section HodgeTateMap

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.HodgeTatePair _root_.GRHReadable.Finset _root_.Finset _root_.ExteriorAlgebra

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] {N N' : AbFunctor (CommAlg k)}

/-- The `k`-linear map from the degree-`n` cohomology on `p`-adic tests `S` of `S ↦ N(T)`,
`T = S[1/p]` (`genericOver`), with coefficients `genericCoeff` (`S ↦ T`), to `PairH N`: pull back
along `B_{S,M} → T` and include as the degree-`n` summand. -/
def restrictToPairs {n : ℕ} : H (genericOver ⋙ N) genericCoeff n →ₗ[k] PairH N where
  toFun := Ext.toTotalH ∘
    (Comparison.restrict toTest genericCoeff).pull (Functor.whiskerRight toGeneric N) n
  map_add' := by simp
  map_smul' t x := by
    -- both scalar actions are composition with the action of `t` on the coefficients
    simp [smul_eq_comp, of_comp_homClass, Comparison.pull, H.map, H.push, Functor.mapExtAddHom,
      H.smul_eq_push, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rfl

/-- The Hodge–Tate map is natural in the functor `N` from `k`-algebras to abelian groups: for
`α : N' ⟶ N` and a Hodge class `x` on `N`, `λ_h` of the pull-back of `x` along `α` is `PairH.map α`
of `λ_h x`. -/
lemma hodgeTateMap_map {q h : ℕ} (α : N' ⟶ N) (x : HodgeH N q) :
    hodgeTateMap h (HodgeH.map α x) = PairH.map α (hodgeTateMap h x) := by
  -- restriction to pairs commutes with precomposition by the class of `α`; then compose with
  -- `contractionPow h`
  have h_nat :
      comp ((Ext.mk₀ α).mapExactFunctor (restrictAlong pairAlg)).toTotalH
          (comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull
            (Functor.whiskerRight toSqZero N) q x).toTotalH (contractionPow h)) =
        comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull (Functor.whiskerRight toSqZero N') q
          (((Ext.mk₀ α).mapExactFunctor (restrictAlong HodgeTest.sqZeroExt)).comp x
            (zero_add q))).toTotalH (contractionPow h) :=
    comp_assoc_of_eq (Comparison.pull_comp_restrictAlong (.mk₀ α) x (zero_add q)) (contractionPow h)
  -- both sides, written as precompositions with the classes of `α`
  show comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull (Functor.whiskerRight toSqZero N') q
        ((Ext.mk₀ (HodgeTest.sqZeroExt.whiskerLeft α)).comp x (zero_add q))).toTotalH
      (contractionPow h) =
    comp (Ext.mk₀ (pairAlg.whiskerLeft α)).toTotalH
      (comp ((Comparison.restrict toHodgeTest hodgeCoeff).pull (Functor.whiskerRight toSqZero N) q
        x).toTotalH (contractionPow h))
  simpa [Ext.mapExactFunctor_mk₀] using h_nat.symm

/-- The map `λ_h` has weight `h`: for `t : k` it turns `HodgeH.scale t`, the endomorphism of Hodge
cohomology induced by `(a, m) ↦ (a, t m)` on `A ⊕ M`, into multiplication by `t ^ h`. -/
lemma hodgeTateMap_scale {q h : ℕ} (t : k) (x : HodgeH N q) :
    hodgeTateMap h (HodgeH.scale t x) = t ^ h • hodgeTateMap h x := by
  -- By `scaleModule_comp_contractionPow` the right side is the class of `x` pushed along the
  -- scaling by `t` of the coefficients, followed by `contractionPow h`.
  erw [← comp_smul, ← scaleModule_comp_contractionPow]
  -- Naturality for the scaling of the site: pulling `x` back along the scaling of the space is the
  -- same as pushing it along the scaling of the coefficients.
  erw [← (x.mapExactFunctor_restrictAlong_id ▸
    mapExactFunctor_naturality ((Functor.whiskeringLeft ..).map _) x :)]
  simp [hodgeTateMap, comp_assoc_of_eq, of_comp_homClass, Comparison.pull, H.map, H.push,
    Functor.mapExtAddHom, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rfl

set_option backward.isDefEq.respectTransparency false

/-- The cocycle on `formCoeff ⊗ formCoeff` (`Λ ⊗ Λ`, `Λ = ⋀ M`) with values in two copies of it.
At a morphism `f`, its `true` component is `D(f) ⊗ Λ(f)` and its `false` component is
`Λ(f) ⊗ D(f)`, where `D` is `contractionCocycle`. -/
def HodgeTatePair.tensorContractionCocycle :
    Cocycle (abTensor formCoeff formCoeff)
      (piAbFunctor fun _ : Bool ↦ abTensor formCoeff formCoeff) where
  component f :=
    ofHom <|
      .pi fun b ↦
        (cond b (abTensorMap (contractionCocycle.component f) (formCoeff.map f))
          (abTensorMap (formCoeff.map f) (contractionCocycle.component f))).hom
  cocycle_comp f g :=
    addCommGrp_tensor_hom_ext <| by
      simp [funext_iff, contractionCocycle.cocycle_comp, add_tmul, tmul_add, piAbFunctor,
        abTensor, Functor.curryObj]

/-- Let `M`, `L` be functors on pairs, `M` with flat values, `x` a class of degree `a` on `M` and
`y` a total class on `L`, both with coefficients `formCoeff` (`Λ = ⋀ M`). The `true` component
(`piAbFunctor.π _ true`) of the class of `tensorContractionCocycle`, after the external product of
`x` and `y`, is the class of `contractionCocycle` applied to the first factor `x`. -/
lemma HodgeTatePair.cup_comp_tensorContractionCocycle_π_true {a : ℕ}
    {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContractionCocycle.cohomClass).comp
        (.homClass (piAbFunctor.π _ true)) =
      .cup (x.toTotalH.comp contractionCocycle.cohomClass) y := by
  -- `σ` splits the extension of `contractionCocycle` objectwise; tensored with the identity, its
  -- failure to be natural is the `true` component (`Cocycle.cohomClass_comp_eq_extClass`).
  let σ (c : HodgeTatePair) :
      contractionCocycle.extension.X₃.obj c ⟶ contractionCocycle.extension.X₂.obj c :=
    ofHom (.inr _ (formCoeff c))
  simp_rw [TotalH.cup, TotalH.map_comp, comp_assoc]
  -- `erw`: `cohomClass` is the class of the extension only after unfolding its definition.
  erw [map_extClass contractionCocycle.shortExact_extension]
  refine congrArg (_ ∘ _) <| .trans (tensorContractionCocycle.cohomClass_comp_eq_extClass
    (S := ⟨_, _, _⟩) _ (𝟙 _) (piAbFunctor.π _ true)
      (fun c ↦ by exact abTensorMap (σ c) (𝟙 _)) ?_ ?_)
    pullbackAlong_id
  · -- `σ ⊗ 𝟙` lifts the identity
    exact fun c ↦ addCommGrp_tensor_hom_ext <| by
      simp [Cocycle.extension, abTensor, σ, Functor.curryObj]
  · -- its failure to be natural is the `true` component
    exact fun c d f ↦ addCommGrp_tensor_hom_ext <| by
      simp [Cocycle.extension, abTensor, piAbFunctor, tensorContractionCocycle, σ, piAbFunctor.π,
        ← add_tmul, Functor.curryObj]

/-- Let `M`, `L` be functors on pairs, `M` with flat values, `x` a class of degree `a` on `M` and
`y` a total class on `L`, both with coefficients `formCoeff` (`Λ = ⋀ M`). The `false` component
(`piAbFunctor.π _ false`) of the class of `tensorContractionCocycle`, after the external product of
`x` and `y`, is the class of `contractionCocycle` applied to the second factor `y`, times the sign
`(-1) ^ a` for moving it past `x`. -/
lemma HodgeTatePair.cup_comp_tensorContractionCocycle_π_false {a : ℕ}
    {M L : AbFunctor HodgeTatePair} [HasFlatValues M] (x : H M formCoeff a)
    (y : TotalH L formCoeff) :
    (comp (.cup x.toTotalH y) tensorContractionCocycle.cohomClass).comp
        (.homClass (piAbFunctor.π _ false)) =
      (-1) ^ a • .cup x.toTotalH (y.comp contractionCocycle.cohomClass) := by
  -- as for the `true` component, with `σ` on the second factor
  let σ (c : HodgeTatePair) :
      contractionCocycle.extension.X₃.obj c ⟶ contractionCocycle.extension.X₂.obj c :=
    ofHom (.inr _ (formCoeff c))
  simp_rw [TotalH.cup, TotalH.map_comp, comp_assoc]
  -- `erw`: `cohomClass` is the class of the extension only after unfolding its definition.
  erw [← map_zsmul, map_extClass contractionCocycle.shortExact_extension,
    ← extClass_sign_comm (abTensor_shortExact contractionCocycle.shortExact_extension)]
  refine congrArg (_ ∘ _) <| .trans (tensorContractionCocycle.cohomClass_comp_eq_extClass
    (S := ⟨_, _, _⟩) _ (𝟙 _) (piAbFunctor.π _ false)
      (fun c ↦ by exact abTensorMap (𝟙 _) (σ c)) ?_ ?_)
    pullbackAlong_id
  · -- `𝟙 ⊗ σ` lifts the identity
    exact fun c ↦ addCommGrp_tensor_hom_ext <| by
      simp [abTensor, σ, Functor.curryObj]
  · -- its failure to be natural is the `false` component
    exact fun c d f ↦ addCommGrp_tensor_hom_ext <| by
      simp [abTensor, piAbFunctor, tensorContractionCocycle, σ, piAbFunctor.π,
        ← tmul_add, Functor.curryObj]

/-- The Leibniz rule for the contraction (`contraction_mul`) on classes. The `false` component of
`tensorContractionCocycle`, followed by the grade involution (scaling by `-1`) on the first
factor, plus its `true` component, followed by the wedge product, is the class of
`contractionCocycle` pulled back along the wedge product. -/
lemma HodgeTatePair.tensorContractionCocycle_comp_wedgePairing :
    (tensorContractionCocycle (p := p) (k := k)).cohomClass.comp (.homClass
        ((piAbFunctor.π _ false ≫
              abTensor.map (toHodgeTest.whiskerLeft (HodgeTest.scaleModule (-1 : k) _)) _ +
            piAbFunctor.π _ true) ≫ wedgePairing)) =
      pullbackAlong wedgePairing contractionCocycle.cohomClass :=
  tensorContractionCocycle.cohomClass_naturality contractionCocycle wedgePairing _
    fun (c d : HodgeTatePair) (_ : c ⟶ d) ↦ addCommGrp_tensor_hom_ext fun v w ↦
      congrArg _ (contraction_mul _ (neg_one_smul k) v.down w.down)

end HodgeTateMap

/-!
## Bijectivity of restriction along B_{S,M} → S[1/p] for chart-covered functors

`New.Variety.Comparison.pull` is the pull-back of classes between two sites, and
`New.Variety.genericCoeff` is the functor `S ↦ T`.
-/

section HodgeTateRestriction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.TrivSqZeroExt _root_.Pi _root_.CategoryTheory.Pi _root_.GRHReadable.New.Variety.thickeningOver _root_.GRHReadable.New.Variety.EtaleChart _root_.GRHReadable.New.Variety.HodgeTatePair _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.DirectSum _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- For a functor `N` from `k`-algebras to abelian groups: pull-back along `B_{S,M} → T`, from the
cohomology of `S ↦ N(T)` on `p`-adic tests `S` to that of `(S, M) ↦ N(B_{S,M})` on pairs `(S, M)`,
both with coefficients `T = S[1/p]`, is bijective in every degree. -/
def PairRestrictBijective (N : CommAlg k ⥤ AddCommGrpCat) : Prop :=
  (Comparison.restrict HodgeTatePair.toTest genericCoeff).IsBijective (N := genericOver ⋙ N)
    (Functor.whiskerRight toGeneric N)

/-- Under `New.Variety.PairRestrictBijective` the map `New.Variety.restrictToPairs` from degree `n`
to total cohomology on pairs is injective, for every `n`. -/
lemma PairRestrictBijective.injective_restrictToPairs {N : CommAlg k ⥤ AddCommGrpCat} {n : ℕ}
    (hN : PairRestrictBijective N) :
    Function.Injective (restrictToPairs (p := p) (k := k) (N := N) (n := n)) :=
  (DirectSum.of_injective n).comp (hN n).injective

/-- The class `contractionPow h` is homogeneous of degree `h`: it is the image under `DirectSum.of`
of a class of degree `h`. -/
lemma HodgeTatePair.exists_contractionPow_eq_directSum_of (h : ℕ) :
    ∃ y : H formCoeff scalarCoeff h, contractionPow (p := p) (k := k) h = DirectSum.of _ h y := by
  induction h with
  | zero => exact ⟨_, rfl⟩
  | succ h ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨contractionCocycle.shortExact_extension.extClass.comp y (add_comm 1 h), ?_⟩
    erw [contractionPow, hy, comp_of _ _ (add_comm 1 h)]
    rfl

/-- If restriction along B_{S,M} → T = S[1/p] is bijective on the cohomology of N
(`New.Variety.PairRestrictBijective`), then for `x : HodgeH N q` the class `hodgeTateMap h x` is the
restriction (`New.Variety.restrictToPairs`) of a class of degree q + h on p-adic tests. -/
lemma PairRestrictBijective.exists_hodgeTateMap_eq {N : CommAlg k ⥤ AddCommGrpCat} {q : ℕ}
    (hN : PairRestrictBijective N) (h : ℕ) (x : HodgeH N q) :
    ∃ ξ : H (genericOver ⋙ N) genericCoeff (q + h),
      hodgeTateMap h x = restrictToPairs (n := q + h) ξ := by
  -- `contractionPow h` is homogeneous of degree `h`, so `hodgeTateMap h x` lies in degree `q + h`,
  -- where restriction is onto.
  obtain ⟨y, hy⟩ := HodgeTatePair.exists_contractionPow_eq_directSum_of (p := p) (k := k) h
  obtain ⟨ξ, hξ⟩ := (hN (q + h)).surjective
    (((Comparison.restrict toHodgeTest _).pull (Functor.whiskerRight toSqZero N) q x).comp y rfl)
  exact ⟨ξ, by simp [hodgeTateMap, restrictToPairs, comp_of, hy, hξ]⟩

/-- For a pair `A = (S, M)`, the map `toGeneric : B_{S,M} → T = S[1/p]` is a square-zero extension:
it is surjective and its kernel has square zero. -/
lemma HodgeTatePair.isSquareZero_toGeneric (A : HodgeTatePair) : IsSquareZero (toGeneric A) := by
  obtain ⟨h_proj_surj, -, -⟩ := exact_mulMu_proj A.test
  refine ⟨fun t ↦ ?_, ?_⟩
  · -- lift `t` along `thickeningOver.proj` to `b`; the pair `(b, (t, 0))` lies in the fibre product
    obtain ⟨b, hb⟩ := h_proj_surj t
    exact ⟨⟨(b, t, 0), hb⟩, rfl⟩
  · -- elements of the kernel are pairs `(a, (0, m))` with `a` in the kernel of
    -- `thickeningOver.proj`, whose square is zero
    rw [pow_two, eq_bot_iff, mul_le]
    rintro ⟨⟨a, _, m⟩, ha⟩ ⟨⟩ ⟨⟨b, _, m'⟩, hb⟩ ⟨⟩
    -- `a * b` lies in the square of the kernel of `thickeningProj`, which is zero
    have h_fst : a * b = 0 :=
      (pow_two _).ge.trans A.test.ker_thickeningProj_sq.le (mul_mem_mul ha hb)
    exact Subtype.ext (Prod.ext h_fst (inr_mul_inr _ m m'))

/-- The coefficients `genericCoeff` (`S ↦ T = S[1/p]`) are additive on `p`-adic tests
(`HasPartitions`): a decomposition of the ring of a test by idempotents gives one of the group. -/
lemma hasPartitions_genericCoeff : HasPartitions PadicTest.ringFunctor (genericCoeff (p := p)) :=
  hasPartitions_periodAlg _ (exists_periodAlg_iso_genericAlg (p := p)).choose

/-- The coefficients `scalarCoeff` (`(S, M) ↦ T`) on pairs are additive (`HasPartitions`, for the
rings of the underlying tests): a pair is cut along an idempotent by cutting its test and keeping
its rank. -/
lemma HodgeTatePair.hasPartitions_scalarCoeff :
    HasPartitions (HodgeTatePair.toTest ⋙ PadicTest.ringFunctor)
      (scalarCoeff (p := p) (k := k)) := by
  have h_generic := hasPartitions_genericCoeff (p := p)
  refine ⟨fun A e he he' ↦ ?_, fun _ _ ↦ h_generic.bijective_prod _ _⟩
  -- cut the test of `A` along `e`: `f` kills `e`, every map killing `e` factors through `f`, and
  -- `f` is onto with kernel in `(e)`
  obtain ⟨d, f, h_kill, h_factor, h_surj_ker⟩ := h_generic.exists_quotient _ e he he'
  obtain ⟨l, hl, rfl⟩ := (A.existsUnique_hom ⟨d, A.rank⟩ f fun i ↦ (0, single i 1)).exists
  refine ⟨_, l, h_kill, fun D g hg ↦ ?_, h_surj_ker⟩
  -- A map out of the cut pair is given by a map of tests and the images of the basis.
  obtain ⟨g₀, hg₀, hg₀_unique⟩ := h_factor _ _ hg
  refine (existsUnique_congr fun s ↦ ⟨fun hs ↦ ?_, ?_⟩).1
    (existsUnique_hom ⟨d, A.rank⟩ D g₀ fun i ↦ g.2 (single i 1))
  · -- `l ≫ s` and `g` have the same map of tests and send the basis to the same elements.
    -- `simpa [*]`: `hg₀` is stated between `toTest.obj` objects, the goal between `.test` objects,
    -- and a named simp set fails to match them.
    have h_comp : (∀ i : Fin A.rank, (l ≫ s).snd (single i 1) = g.snd (single i 1)) ∧
        (l ≫ s).fst = g.fst := by
      simpa [*]
    exact (A.existsUnique_hom D g.fst fun i ↦ g.snd (single i 1)).unique h_comp ⟨fun i ↦ rfl, rfl⟩
  · rintro rfl
    exact ⟨by simp [hl], hg₀_unique _ rfl⟩

/-- Let `X` be a functor from `k`-algebras to types such that every field-valued point of `X` lies
in an étale chart with `n` coordinates (`IsChartCovered n X`). Then `freeAb X`, the functor
`A ↦ ℤ[X(A)]`, satisfies `New.Variety.PairRestrictBijective`. With `T = S[1/p]`, this means that
pull-back along `B_{S,M} → T` is bijective in every degree, from the cohomology of `S ↦ ℤ[X(T)]` on
`p`-adic tests `S` to that of `(S, M) ↦ ℤ[X(B_{S,M})]` on pairs `(S, M)`, both with coefficients
`T`. -/
lemma IsChartCovered.pairRestrictBijective {n : ℕ} {X : CommAlg k ⥤ Type 1}
    [h : IsChartCovered n X] :
    PairRestrictBijective (freeAb X) := by
  -- Points in charts form a subfunctor `V` that is dense on tests and on pairs, so one may
  -- compare `V(T)` with its preimage in `X(B_{S,M})`. Over each point of `V(T)` the lifts are
  -- represented by one pair `(S, T ^ n)`, whose coefficients are `T` again (`HasUniversalPoints`).
  let V : Subfunctor X := ⨆ a : EtaleChart n X, a.locus
  have V_loc : IsZariskiLocallyTop (𝟭 _ ⋙ forget₂ ..) (V.whisker (𝟭 _)) :=
    isZariskiLocallyTop_of_open_cover fun K hK x ↦ by
      obtain ⟨a, ha⟩ := IsChartCovered.exists_chart K hK x
      exact ⟨a.locus, a.isOpenSubfunctor, ha, le_iSup locus a⟩
  -- The coefficients are additive on tests and on pairs, which gives Zariski descent; so `V`,
  -- being locally everything, is dense.
  have dense_T : IsCohomDense genericCoeff (V.whisker genericOver) :=
    hasZariskiDescent_genericOver (𝟭 _) hasPartitions_genericCoeff (V_loc.whisker _)
  let ρ : pairAlg ⋙ X ⟶ (HodgeTatePair.toTest ⋙ genericOver) ⋙ X := Functor.whiskerRight toGeneric X
  let V' : Subfunctor ((HodgeTatePair.toTest ⋙ genericOver) ⋙ X) :=
    V.whisker (HodgeTatePair.toTest ⋙ genericOver)
  have dense_B : IsCohomDense scalarCoeff (V'.preimage ρ) :=
    (hasZariskiDescent_genericOver _ hasPartitions_scalarCoeff (V_loc.whisker _)).preimage ρ
  refine ((Comparison.of ..).isBijective_congr (p := (V.whisker genericOver).ι)
      (V'.fromPreimage_ι ρ).symm dense_T.isCohomEquiv dense_B.isCohomEquiv).2
    (HasUniversalPoints.isBijective ?_)
  -- A point of `V(T)` is `X.map ζ a.point` for a chart `a`. Lift the values of its coordinates to
  -- `b i` in `B_S`; as `a` is étale, `ζ` lifts to `s : a.coordRing ⟶ B_{S, T ^ n}` with
  -- `a.coordinate i ↦ b i + e_i` (`etale_polyEval_iff`).
  rintro c ⟨_, _, ⟨_, ⟨a, ⟨⟩⟩, ⟨⟩⟩, ⟨ζ : a.coordRing ⟶ genericOver.obj c⟩, ⟨⟩⟩
  obtain ⟨h_proj_surj, -, -⟩ := exact_mulMu_proj c
  choose b hb using fun i : Fin n ↦ h_proj_surj (ζ (a.coordinate i))
  obtain ⟨s, rfl, hs⟩ := (etale_polyEval_iff.1 a.etale _ (isSquareZero_toGeneric ⟨c, n⟩) ζ
    (fun i ↦ ⟨⟨b i, _, single i 1⟩, hb i⟩) fun _ ↦ rfl).exists
  -- `s` is universal: a lift `ψ` over `f` comes from exactly one map of pairs `g` over `f`.
  have h_existsUnique_hom_of_lift (D : HodgeTatePair) (f : c ⟶ D.test)
    (ψ : a.coordRing ⟶ pairAlg.obj D)
      (hψ : (s ≫ toGeneric.app _) ≫ genericOver.map f = ψ ≫ toGeneric.app D) :
      ∃! g : (⟨c, n⟩ : HodgeTatePair) ⟶ D, s ≫ pairAlg.map g = ψ ∧ g.1 = f := by
    -- In `B_{S'}`, `ψ r` and the image of `s r` differ by some `mulMu D.test t`.
    obtain ⟨-, h_mulMu_inj, h_exact⟩ := exact_mulMu_proj D.test
    have h_exists_mulMu_eq (r : a.coordRing) :
        ∃ t, mulMu D.test t = (ψ r).val.fst - thickeningOver.map f (s r).val.fst := by
      refine (h_exact _).1 ?_
      erw [map_sub, proj.naturality_apply, (s _).2, (ψ _).2, ConcreteCategory.congr_hom hψ r,
        sub_self]
    choose t ht using h_exists_mulMu_eq
    -- `g` must send `e_i` to `(t (a.coordinate i), M'-part of ψ (a.coordinate i))`, and coordinates
    -- determine lifts.
    refine (existsUnique_congr fun g ↦ and_congr_left ?_).1
      (existsUnique_hom ⟨c, n⟩ D f fun i ↦ (t (a.coordinate i), (ψ (a.coordinate i)).val.snd.snd))
    rintro rfl
    refine (forall_congr' fun i ↦ ?_).trans ⟨a.lift_unique D.isSquareZero_toGeneric hψ, by tauto⟩
    -- compare components; `mulMu` is injective, and `g` acts on `b + e` by `f b + mulMu (g e).1`
    erw [Prod.ext_iff, ← h_mulMu_inj.eq_iff, ht, eq_sub_iff_add_eq', Subtype.ext_iff,
      Prod.ext_iff, Prod.ext_iff, and_iff_right (ConcreteCategory.congr_hom hψ _),
      AlgHom.comp_apply, hs]
    rfl
  have h_map_comp_point {A A' : CommAlg k} (φ : a.coordRing ⟶ A) (φ' : A ⟶ A') :
      X.map (φ ≫ φ') a.point = X.map φ' (X.map φ a.point) := X.map_comp_apply ..
  -- `using!`: the first and last goals hold only up to unfolding `toTest` and the subfunctor maps.
  refine ⟨⟨c, n⟩, ⟨X.map s a.point, le_iSup locus a _ ⟨⟨s ≫ _⟩, h_map_comp_point ..⟩⟩, 𝟙 c,
    by simpa using! Subtype.ext (h_map_comp_point ..).symm, fun D ⟨x, _⟩ f hx ↦ ?_,
    by simpa using! bijective_id⟩
  -- A point `x` of `X(B_D)` that reduces into the chart lies in it, the chart being open.
  replace hx :
      X.map ((s ≫ toGeneric.app _) ≫ genericOver.map f) a.point = X.map (toGeneric.app D) x :=
    (h_map_comp_point ..).trans (congrArg Subtype.val hx.symm)
  obtain ⟨⟨ψ : _ ⟶ _⟩, ⟨⟩⟩ := a.isOpenSubfunctor.mem_of_isSquareZero _ D.isSquareZero_toGeneric x
    ⟨_, hx⟩
  refine (existsUnique_congr fun g ↦ and_congr ?_ (by simp [HodgeTatePair.toTest])).1
    (h_existsUnique_hom_of_lift D f ψ (a.eq_comp_of_map_point_eq _ hx))
  erw [Subtype.ext_iff, ← (h_map_comp_point ..).congr_left, (a.injective _).eq_iff]

end HodgeTateRestriction

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveNonvanishing
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map does not kill point classes of the projective line and space

Let `k` be a field with an embedding in `ℚ̄_p`, and let `λ_h = New.Variety.hodgeTateMap h` be the
Hodge–Tate map of weight `h`, from Hodge cohomology to `p`-adic cohomology. We compute `λ₁` of the
symbol `[dT / T]` of the pair `(𝔸¹, 𝔸¹ ∖ 0)` through the extension `0 → T → Bˣ → Tˣ → 0`.

## Main definitions and results

* `New.Variety.thickeningOver.oneSubMu`, `New.Variety.thickeningOver.shortExact_oneSubMu`: the short
  exact sequence `0 → T → Bˣ → Tˣ → 0` whose first map is `t ↦ 1 - μ t`.
* `New.Variety.hodgeTateMap_symbolClass`: the image of `[dT / T]` comes from the product of the
  boundary class of the pair with the class of this extension.
* `New.Variety.projSpace.exists_hodgeTateMap_pointClass_line`: `λ₁` of the class of `[1 : 0]` in
  `ℙ¹` comes from a degree-two class `η` on `p`-adic tests such that `x ↦ x × η` is injective on
  functors with flat values.
* `New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`: the class of a point of `ℙ^d` has a
  nonzero image under the Hodge–Tate map of weight `d`.

Notions from other files:
* `New.Variety.PadicTest`: a `p`-adic test, a non-empty family of cells (`New.Variety.IsCell`) with
  a ring map from `O_C` to their product; `R` denotes its ring.
* `New.Variety.thickeningOver`: the functor sending a `p`-adic test with ring `R` to the `k`-algebra
  `B = W(R♭)[1/p] / (ker θ)²`. `New.Variety.genericOver` sends it to `T = R[1/p]`, and
  `New.Variety.thickeningOver.proj : B → T` is the projection; its kernel is `μ T`, `μ = [ε] - 1`.
* `New.Variety.hodgeTateMap`: `λ_h` sends a Hodge class to a class on Hodge–Tate pairs (a `p`-adic
  test with a finite free module `M` over `T`). It restricts along `B ×_T (T ⊕ M) → T ⊕ M`, applies
  the `h`-th power of the contraction class, and projects `⋀M` to degree zero.
  `New.Variety.restrictToPairs` maps cohomology on `p`-adic tests to the same target.
* `New.Variety.symbolClass`: the class `[dT / T]` in the Hodge cohomology of the pair
  `(𝔸^d, 𝔸^d ∖ 0)`.
* `New.Variety.pointClass`: the class of a `k`-point `z` in Hodge cohomology of degree `d`, the
  image of a chosen class with support `z` and multiplicity `1` at `z`. Projective space
  `New.Variety.projSpace k d` sends `A` to the unimodular vectors in `A ^ (d + 1)` modulo units.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-!
## The Hodge–Tate map of the symbol [dT/T]

For a `p`-adic test with ring `R`, `T = R[1/p]` is `New.Variety.genericOver`, with additive group
`New.Variety.genericCoeff`.
-/

section KummerSymbol

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.thickeningOver

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- On `p`-adic tests with ring `R`, the morphism `t ↦ 1 - μ t` from the additive group of
`T = R[1/p]` (`New.Variety.genericCoeff`) to the units of `B = W(R♭)[1/p] / (ker θ)²`. Here `μ t` is
`New.Variety.thickeningOver.mulMu`, the product with `μ = [ε] - 1`. As `(μ s) * (μ t) = 0`, the
map sends sums to products, so its values are units. -/
def thickeningOver.oneSubMu :
    genericCoeff ⟶ thickeningOver ⋙ forget₂ (CommAlg k) CommRingCat ⋙ Gm where
  app c :=
    uliftFunctor.map <| ofHom <| MonoidHom.toAdditiveRight <| MonoidHom.toHomUnits
      { toFun t := 1 - mulMu c t.toAdd
        map_one' := by simp
        -- `(1 - mulMu s) * (1 - mulMu t) = 1 - mulMu (s + t)`, as
        -- `mulMu s * mulMu t = mulMu (proj (mulMu s) * t) = 0`.
        map_mul' := by simp [mul_sub, ← mulMu_proj_mul, proj_mulMu, sub_sub] }
  naturality c d f := by
    refine ext fun t ↦ Gm.ext.2 (.symm ?_)
    change thickeningOver.map f (1 - mulMu c t.1) = 1 - mulMu d (genericOver.map f t.1)
    rw [map_sub, map_one, map_mulMu]

end New.Variety

end KummerSymbol

/-!
## The point class of the projective line

`New.Variety.hodgeTateMap h` is the Hodge–Tate map `λ_h` on Hodge cohomology.
`New.Variety.pointClass d z` is the class of a `k`-point `z`, and `New.Variety.cup` is the external
product of classes.
-/

section LinePointClass

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.MvPolynomial _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PerfectLine _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.WittVector _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.freeAb _root_.NNRat

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- For a `p`-adic test `c` with ring `R`, in `B = W(R♭)[1/p] / (ker θ)²` the Teichmüller lift of
`ε` (`Period.epsTilt`, mapped to the tilt `R♭`) is `1 + μ`, where `μ = mulMu c 1` is the image of
`[ε] - 1`. -/
lemma thickeningOver.teichmullerLift_epsTilt (c : PadicTest) :
    teichmullerLift c (algebraMap OFlat (tilt.obj c) Period.epsTilt) = 1 + mulMu c 1 := by
  -- `mulMu c 1` is the image of `mu = [ε] - 1`, so it remains to compare the two lifts of `ε`.
  -- The lift `[·]` commutes with the map `O♭ → R♭`, and `W(O♭) → B` is `W(O♭) → W(R♭) → B`.
  have h_lift : teichmullerLift (k := k) c (algebraMap OFlat (tilt.obj c) epsTilt) =
      algebraMap (WittVector p OFlat) c.Thickening (teichmuller p epsTilt) :=
    congrArg (algebraMap (WittVector p c.TiltRing) c.Thickening) (map_teichmuller ..).symm
  rw [h_lift, ← map_one c.thickeningProj, mulMu_thickeningProj]
  simp [mu]

end New.Variety

end LinePointClass

/-! ## Point classes of projective space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.LinearIndependence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.CommAlg end GRHReadable.New.Variety.CommAlg
namespace GRHReadable.New.Variety.CutsOutLocus end GRHReadable.New.Variety.CutsOutLocus
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.New.Variety.IsCoordsWithUnit end GRHReadable.New.Variety.IsCoordsWithUnit
namespace GRHReadable.New.Variety.projSpace end GRHReadable.New.Variety.projSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map keeps classes of points on a projective variety linearly independent

Let `k` be an algebraically closed field with a map to `Q̄_p`, and let `Y` be a projectively
embedded scheme whose points over `k`-algebras (`New.Variety.algPointsOf`; `PointsIn Y A` is the set
of points of `Y` with values in a `k`-algebra `A`, and `structureMap` is the map `k ⟶ A`) are
covered by charts with `d` étale coordinates (`New.Variety.HasAtlas`). The Hodge–Tate map
`New.Variety.hodgeTateMap d` sends the distinct classes of `k`-points of `Y` to linearly independent
elements.

* `New.Variety.linearIndepOn_hodgeTateMap_pointClass`: the main result.
* `New.Variety.exists_map_separating_class`: for a `k`-point `z₀` and finitely many other points, a
  map `j` to `Y` whose pull-back kills the classes that differ from that of `z₀` and keeps the
  Hodge–Tate image of the class of `z₀` non-zero.

The map `j` is an open part of the graph of a linear projection of the component of `z₀` to
projective space, chosen by Noether normalisation (`New.Variety.exists_generic_chart`,
`New.Variety.exists_etale_projection`). Over a suitable `k`-point `Q` of projective space the
projection is étale and its fibre consists of points with the class of `z₀`. Pull-back along the
projection is injective and the Hodge–Tate image of the class of `Q` is non-zero, so the Hodge–Tate
image of the class of `z₀` is non-zero too.

Notions from other files:
* `New.Variety.pointClass d z`: the class of the `k`-point `z` in the Hodge cohomology of degree
  `d`.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates of the point `x`
  for the embedding `L`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`, that is, `v` lies on the cone cut out at `g`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values `evalForms Λ g` of the linear
  forms `Λ j` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.EtaleChart d X`: a `k`-algebra `c.coordRing` with `d` étale coordinates and a point
  `c.point` of `X` with values in `c.coordRing`, whose images `c.locus` (the points
  `X.map φ c.point`) make its spectrum an open subfunctor of `X`.

## Relation to the literature

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
This file proves only that the Hodge–Tate images of the distinct point classes are linearly
independent, without duality or a trace map. Non-vanishing on projective space is imported
(`New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`) and carried to a smooth projective variety
by transfer along a finite linear projection. Source: Faltings, p-adic Hodge theory, JAMS 1 (1988)
(compatibility with traces and cycle classes); for transfer, Suslin–Voevodsky, Singular homology of
abstract algebraic varieties, Invent. Math. 123 (1996), §§4–6.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CommAlgCat _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.CutsOutLocus _root_.GRHReadable.New.Variety.IsCoordsWithUnit _root_.GRHReadable.New.Variety.projSpace _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.Fin _root_.GRHReadable.New.Variety.CommAlg _root_.IsLocalization _root_.IsLocalization.Away _root_.Field _root_.Submodule _root_.Algebra _root_.CategoryTheory.Algebra _root_.Field.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.EtaleChart _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

/-- Let `k` have characteristic zero and let `Y` over Spec `R` be embedded in projective space by
`L`. Let `c` be an étale chart of `Y` (a `k`-algebra `c.coordRing` with `d` étale coordinates and a
point of `Y` with values in it that embeds Spec `c.coordRing` as an open subfunctor). Let `κ` embed
`c.coordRing` in a field, let `w` be homogeneous coordinates for `L` of the chart's point with some
entry a unit, and let `Λ` be a Noether normalisation of `κ ∘ w` with `Λ 0` equal to `1` at `w`. Then
`n = d`, and there is an `n`-dimensional chart `U` whose étale coordinates are the values of `Λ 1`,
…, `Λ n` (at coordinates `w'` of its point) and which contains the field points of the cone of
`κ ∘ w` over some point `[1 : q]` (`IsEtaleProjection`). -/
lemma New.Variety.exists_etale_projection {k : Type} [Field k] [CharZero k] {R : CommRingCat}
    [Algebra R k] {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} {ι : Type} [Finite ι]
    {L : LineBundle Y.left ι} [Fact (L.IsProjEmbedding Y.hom)]
    (c : EtaleChart d (algPointsOf k R Y)) {F : Type} [Field F] [Algebra k F]
    {κ : c.coordRing ⟶ of k F}
    {w : ι → c.coordRing} {n : ℕ} {Λ : Fin (n + 1) → homogeneousSubmodule ι k 1}
    (hκ : Function.Injective κ) (hw : IsCoordsWithUnit L c.point w) (hw₁ : evalForms Λ w 0 = 1)
    (hΛ : IsNoetherNormalization Λ (κ ∘ w)) :
    n = d ∧ ∃ (U : EtaleChart n (algPointsOf k R Y)) (w' : ι → U.coordRing) (q : Fin n → k),
      IsEtaleProjection L (κ ∘ w) Λ U w' q := by
  have h_domain : IsDomain c.coordRing := hκ.isDomain κ.hom'.toRingHom
  -- Make `c.coordRing` an algebra over the polynomial ring `S` by the values of `Λ 1`, …, `Λ n`,
  -- and make `F` an algebra over `c.coordRing` and `S` by `κ`.
  let S : Type := MvPolynomial (Fin n) k
  let y : MvPolynomial (Fin n) k →ₐ[k] c.coordRing := aeval (evalForms Λ w ∘ succ)
  algebraize [y.toRingHom, (κ.hom.comp y).toRingHom, κ.hom'.toRingHom,
    κ.hom'.toRingHom.comp y.toRingHom]
  have h_faithful : FaithfulSMul S c.coordRing :=
    (faithfulSMul_iff_algebraMap_injective S c.coordRing).mpr
      (injective_aeval_of_isNoetherNormalization κ.hom' hw₁ hΛ)
  obtain ⟨-, h_integral⟩ := hΛ
  -- The coordinates are integral over `S`, so `c.coordRing` lands in the algebraic closure `M` of
  -- `S`.
  let M : IntermediateField k F :=
    { (Subalgebra.algebraicClosure S F).restrictScalars k with inv_mem' := fun _ h ↦ h.inv }
  have h_forms : evalForms Λ (κ ∘ w) = (κ.hom.comp y) ∘ cons 1 X := by
    simp [funext_iff, forall_fin_succ, y, hw₁]
  have h_mem (i : ι) : κ (w i) ∈ M := IsIntegral.isAlgebraic (h_integral _ _ _ .refl h_forms i)
  have h_alg : Algebra.IsAlgebraic S c.coordRing :=
    ⟨fun r ↦ (isAlgebraic_algebraMap_iff hκ).mp (c.apply_mem_of_coords_mem hw M h_mem r)⟩
  -- In characteristic zero `c.coordRing` is generically étale over `S`, so it becomes étale after
  -- inverting some `δ ≠ 0`.
  have h_fp : Algebra.FinitePresentation S c.coordRing :=
    .of_restrict_scalars_finitePresentation k ..
  have h_etaleAt : IsEtaleAt S (⊥ : Ideal c.coordRing) := by
    -- The localisation at `⊥` is the fraction field, which is separable over that of `S`.
    change Algebra.FormallyEtale S (Localization (⊥ : Ideal c.coordRing).primeCompl)
    rw [primeCompl_bot]
    exact .comp S (FractionRing S) (FractionRing c.coordRing)
  obtain ⟨δ, hδ, h_etale⟩ : ∃ δ ∉ (⊥ : Ideal c.coordRing), Algebra.Etale S (Localization.Away δ) :=
    exists_etale_of_isEtaleAt ⊥
  let w' : ι → Localization.Away δ := (toAway δ).hom' ∘ w
  have h_etale' : (aeval (R := k) (evalForms Λ w' ∘ succ)).toRingHom.Etale := by
    rw [evalForms_map, Function.comp_assoc, Function.comp_def, ← comp_aeval]
    exact etale_algebraMap.mpr h_etale
  let U : EtaleChart n (algPointsOf k R Y) :=
    { c.away δ with coordinate := evalForms Λ w' ∘ succ, etale := h_etale' }
  obtain ⟨⟨χ⟩, hχ⟩ : PointsIn.map κ c.point ∈ (c.away δ).locus.obj (of k F) :=
    (c.mem_locus_away δ κ).mpr (by simpa using hκ.ne (a₂ := 0) hδ)
  have h_nontrivial : Nontrivial (c.away δ).coordRing := χ.hom'.domain_nontrivial
  -- Both families of coordinates give a basis of the differentials, so `n = d`.
  obtain ⟨b_U⟩ := U.nonempty_basis_kaehler
  obtain ⟨b_c⟩ := (c.away δ).nonempty_basis_kaehler
  have h_dim : n = d := equiv_iff_eq.mp ⟨b_U.indexEquiv b_c⟩
  -- Algebraicity over `S` puts the fibre over a general point `[1 : q]` into `U`.
  have h_root (r : c.coordRing) (hr : r ≠ 0) : ∃ P : Polynomial S, P.coeff 0 ≠ 0 ∧ P.aeval r = 0 :=
    (h_alg.isAlgebraic r).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hr)
  have h_memU : PointsIn.map κ c.point ∈ U.locus.obj (of k F) := ⟨⟨χ⟩, hχ⟩
  obtain ⟨q, h_fibre⟩ :=
    exists_fibre_mem_of_isOpenSubfunctor hκ hw₁ h_root (hw.comp κ) U.isOpenSubfunctor h_memU
  -- As `κ` is injective, `w` satisfies the equations of `κ ∘ w`.
  have hw_hom : IsHomogeneousSolution k (κ ∘ w) w :=
    .of_ker κ.hom' 1 (fun r hr ↦ (map_eq_zero_iff κ.hom' hκ).mp hr) .refl
  have hw'₁ : evalForms Λ w' 0 = 1 := by rw [evalForms_map, Function.comp_apply, hw₁, map_one]
  exact ⟨h_dim, U, w', q, hw.comp _, hw_hom.map _, hw'₁, rfl, h_fibre⟩

/-- Let `W` be separated and covered by charts of dimension `d`. If `s` is the finite reduced fibre
of `u : W ⟶ X` over the `k`-point `x` (`IsCoincidenceSet` of `u` and the constant map at `x`: the
points of `s` lie over `x`, every field point over `x` comes from `s`, and every `k[ε]`-point over
`x` comes from its `k`-point), then `u` pulls the class of `x` back to the sum of the classes of the
points of `s`. -/
lemma New.Variety.map_pointClass_eq_sum {k : Type} [Field k] [CharZero k] {d : ℕ}
    {W X : CommAlg k ⥤ Type 1} [IsSeparatedFunctor W] [IsChartCovered d W] [HasAtlas d X]
    (x : X.obj (of k k)) (u : W ⟶ X) (s : Finset (W.obj (of k k)))
    (hs : IsCoincidenceSet (constMap x) u s) :
    HodgeH.map (freeAb.map u) (pointClass d x) = ∑ y ∈ s, pointClass d y :=
  map_pointClass_eq_sum_of_isCoincidenceSet u s hs
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Lib.Cyclotomic.OddSha`, `Lib.ClassField.Global.CMSplittingCharacters`,
`Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New.OddPart

/-!
## Locally constant cocycles and the components for `Υ = cyc ^ e * ψ`

* `New.OddPart.inertiaOff N l T`: inertia over `ℚ(μ_N)` at the places above neither `l` nor a prime
  of `T`.
-/

/-!
## Places of ℚ̄ above a rational prime

Places are valuation subrings `B`, and `B.valuation q < 1` says that `B` lies above `q`.
-/

section LocalBasics

/-- The principal units of the valuation subring B of ℚ̄ (elements congruent to 1 modulo its
maximal ideal), as a subgroup of ℚ̄^× written additively. -/
noncomputable def principalUnits (B : ClosurePlace) : AddSubgroup (DiscreteUnits Ω) :=
  B.principalUnitGroup.toAddSubgroup

end LocalBasics

end New.OddPart

end
end GRHReadable
end


