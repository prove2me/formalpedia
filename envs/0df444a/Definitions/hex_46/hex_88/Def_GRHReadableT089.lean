-- Prove2me | Definitions.hex_46.hex_88.Def_GRHReadableT089
-- name    : GRHReadableT089
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:27:53.475974+00:00
-- url     : https://prove2.me/theorems/468855af-d67f-5cf0-9964-84a37dd8ea0e
-- title:
--   Definitions bundle GRHReadableT089 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 93 declarations of that development: 23 definitions, 4 inductive types or structures, 2 instances and 64 theorems. The definitions and types are `GRHReadable.New.IsLargeLevel.SplitPlaces.FrobeniiDetectRoots`, `GRHReadable.New.IsLargeLevel.SplitPlaces.liftToSubgroup`, `GRHReadable.New.IsSlice`, `GRHReadable.New.KeepsLineMod`, `GRHReadable.New.Lift.GalLattice.tateDual`, `GRHReadable.New.Lift.GalLattice.tensor`, `GRHReadable.New.Lift.HasCupExponent`, `GRHReadable.New.Lift.KummerChart.galMonoid`, `GRHReadable.New.Lift.KummerChart.zTau`, `GRHReadable.New.Lift.KummerChart.zTauUnit`, `GRHReadable.New.Lift.Pairing`, `GRHReadable.New.Lift.Pairing.IsCupCoboundary`, `GRHReadable.New.Lift.Pairing.extensionForm`, `GRHReadable.New.Lift.Pairing.modPairing`, `GRHReadable.New.Lift.cupOrthogonal`, `GRHReadable.New.Lift.dualDefect`, `GRHReadable.New.OddPart.IsTrivialAbove`, `GRHReadable.New.OddPart.derivativeSum`, `GRHReadable.New.OddPart.floorDiff`, `GRHReadable.New.OddPart.inertiaOff`, `GRHReadable.New.Patching.firstEntry`, `GRHReadable.New.Period.cupModPow`, `GRHReadable.New.Period.zmodPowToUnits`, `GRHReadable.New.RelationSetting.Avoids`, `GRHReadable.New.RelationSetting.localCocycles`, `GRHReadable.New.RelationSetting.reductions`, `GRHReadable.New.twistRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.FibreIntegral`, `Lib.Adelic.TraceFormula.LineStabiliser`, `Lib.ClassField.Global.ExistenceTheorem`, `Lib.ClassField.GreenbergWiles.Relations`, `Lib.ClassField.GreenbergWiles.RelationsModL`, `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.ClassField.LocalDuality.CrystallineDuality`, `Lib.Cyclotomic.Kolyvagin.DerivativeCocycles`, `Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`, `Lib.Cyclotomic.OddSha`, `Lib.Cyclotomic.Stickelberger`, `Lib.GaloisRep.Main.SelmerModules`, `Lib.PadicHodge.BlochKato`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Kisin.KummerChartDeRham`, `New.Congruences.FirstOrder.OnePrime`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT065`, `GRHReadableT066`, `GRHReadableT067`, `GRHReadableT068`, `GRHReadableT071`, `GRHReadableT074` and `GRHReadableT075` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT100`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`; the statements `GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialisedCocycles_eq_of_isHigmanProjective`, `GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective`, `GRHReadable.New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots`, `GRHReadable.New.Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd`, `GRHReadable.New.RelationSetting.exists_hasFewCocycles_torsion` and `GRHReadable.New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`; the proofs of `GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialisedCocycles_eq_of_isHigmanProjective` and `GRHReadable.New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_70.hex_95.Def_GRHReadableT066
import Definitions.hex_f9.hex_6b.Def_GRHReadableT067
import Definitions.hex_20.hex_53.Def_GRHReadableT068
import Definitions.hex_9f.hex_b9.Def_GRHReadableT071
import Definitions.hex_4a.hex_9b.Def_GRHReadableT074
import Definitions.hex_c9.hex_ca.Def_GRHReadableT075

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.FibreIntegral
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open _root_.GRHReadable.Set _root_.Set _root_.Topology _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.1 :=
  f.2.1

end Space

/-! ### Invariant distributions -/
open _root_.GRHReadable.New.TestFunction

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

/-! ### Step 1: slices and images -/

/-- `X` is a slice of the closed set `C ⊆ G` for conjugation by `Γ` through `j`: the map
`(g, y) ↦ g y g⁻¹` takes `Γ × X` onto `C`, its fibres are the orbits `{(g h, h⁻¹ y h) | h ∈ H}` of
the closed subgroup `H`, and it is open in the sense of `eventually_exists_conj_mem`. -/
structure IsSlice (j : Γ →ₜ* G) (H : Subgroup Γ) (C X : Set G) : Prop where
  /-- `H` is closed. -/
  isClosed_subgroup : IsClosed (H : Set Γ)
  /-- `C` is closed. -/
  isClosed : IsClosed C
  /-- `C` is the set of the conjugates of the elements of `X`. -/
  mem_iff : ∀ x : G, x ∈ C ↔ ∃ g : Γ, (j g)⁻¹ * x * j g ∈ X
  /-- A conjugate of an element of `X` lies in `X` exactly if the conjugating element is in `H`. -/
  conj_mem_iff : ∀ y ∈ X, ∀ g : Γ, (j g)⁻¹ * y * j g ∈ X ↔ g ∈ H
  /-- For every neighbourhood `O` of `1` in `Γ`, the points of `C` near a point of `X` are conjugate
  into `X` by elements of `O`. -/
  eventually_exists_conj_mem :
    ∀ O ∈ 𝓝 (1 : Γ), ∀ y ∈ X, ∀ᶠ x : G in 𝓝[C] y, ∃ o ∈ O, (j o)⁻¹ * x * j o ∈ X

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineStabiliser
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The stabiliser of a line at a finite place

Let `w` be a finite place of the number field `E`, with local field `LocField w` (the `E_w` of
`GL_n(E_w)`), valuation `v`, ring of integers `𝒪`, uniformiser `ϖ` and residue field of `q`
elements. In the formulas, `n` also stands for the cardinality of the index type `n`, and the
exponent `n - 2` is an integer. Let `J_line ⊂ GL_n(𝒪)` be the stabiliser of the line of a basis
vector `e_i` modulo `w`. We write `diag (ϖ, 1, …, 1)` for the diagonal matrix with `ϖ` at the index
`i` and `1` elsewhere. Let `T⁺`, `T⁻` be the operators of the double cosets of this matrix and of
its inverse, and let `e_sph` be the mean over chosen lifts to `GL_n(𝒪)` of the elements of `GL_n` of
the residue field, which on vectors fixed by the kernel of the reduction modulo `w` is the mean over
`GL_n(𝒪)`. On the vectors fixed by `J_line`, `T⁻` is the adjoint of `T⁺` in a unitary representation
(`inner_lineRaise`), and `T⁺ T⁻ = q ^ (n - 2) (1 + (q ^ n - 1) e_sph)` (`lineRaise_lineLower`). The
positive powers of `lineHecke`, the element of the group algebra that acts as `T⁺`, are supported on
integral matrices whose characteristic polynomial has the simple root `0` modulo `w`
(`lineHecke_pow_mem_spanOn`).

Notions from other files:
* `localIntGL n w` is `GL_n(𝒪)`, and `reduceGL` is its reduction to `GL_n` of the residue field
  `ResField w`.
* `parabolic lev` is the subgroup of invertible matrices that are block upper triangular for the
  level function `lev`.
* `levelSpace ρ J` is the space of vectors fixed by `J` in the representation `ρ`.
* `heckeCoset ρ J t` is the sum of `ρ g` over chosen representatives `g` of the cosets in
  `J t J / J`.

## Relation to the literature

A relation in the Hecke algebra of a parahoric subgroup of `GL_n`, proved by a direct count of
cosets.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.MonoidAlgebra _root_.GRHReadable.New.Variety _root_.InnerProductSpace _root_.DoubleCoset

/-! ### Double cosets -/

/-! ### The operators -/

section LineOperators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}

/-! ### The support of the powers of `lineHecke` -/

variable {g h : GL n (LocField w)}

/-- The matrix `g` is integral and keeps the line of `e_i` modulo `w`, with an invertible action on
the quotient by that line. -/
structure KeepsLineMod (i : n) (g : GL n (LocField w)) : Prop where
  /-- The entries are integral. -/
  v_le_one : ∀ a b : n, v (g a b) ≤ 1
  /-- The reduction has the block shape `(∗ ∗; 0 g')` with `g'` invertible. -/
  keepsLine : KeepsLine i (g.1.map residueOrZero)

end LineOperators
end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ExistenceTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer characters, power indices and the existence theorem for totally complex fields

This file proves the existence theorem of class field theory for a totally complex number field `K`:
a continuous homomorphism from the finite ideles of `K` to a `T₁` group that is trivial on `Kˣ`
factors through the Artin map. The proof uses Kummer theory when `K` contains the `n`-th roots of
unity; otherwise it passes to a cyclic extension of `K` inside `K(μ_n)` and composes with the norm.

`Γ` is the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`.
`New.idelesPowAt S n` is the group of finite ideles that are `n`-th powers at the places of `S`.

* `New.exists_comp_artinMap`: the existence theorem.
* `New.exists_kummer_chars`: Kummer characters, and the ideles killed by those of the `S`-units.
* `New.index_pow_local_le`, `New.index_idelesPowAt_ne_zero_and_le`: bounds on the index of local
  `n`-th powers.
* `New.QZChar.eq_zero_of_unramified_off`, `New.sum_ord_smul_frob_eq_zero`: consequences of the
  product formula for `New.artinMap`.
* `New.OddPart.exists_detecting_points_hom`: finitely many points of `Γ` that detect the characters
  killed by `m` and unramified off `S`.

Notions from other files:
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the topological
  abelianisation of `Γ`.
* `New.QZChar.abelianLift`: the homomorphism that a character χ of Γ induces on Γ^ab, with values in
  ℚ/ℤ written multiplicatively.
* `New.idelesUnitOff S`: the finite ideles whose components at the finite places outside `S` are
  units.
* `New.cyclotomicCharMod`: the cyclotomic character Γ → (ℤ/n)^×; it is trivial iff Γ fixes μ_n.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Pi _root_.Fact

attribute [local instance low] Fintype.ofFinite

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The image under the
Artin map of the group generated by `Kˣ` and the ideles that are `m`-th powers at the places of `S`
and units elsewhere has an index that divides the class number of `K` times the index of the ideles
that are `m`-th powers at `S`. -/
lemma index_map_artinMap_dvd_classNumber_mul_index (m : ℕ) :
    ((principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S).map (artinMap Γ)).index ∣
      classNumber K * (idelesPowAt S m).index := by
  set N : Subgroup (𝔸f K)ˣ := idelesPowAt S m
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ N ⊓ idelesUnitOff S
  -- `A ⊔ idelesUnitOff S` contains the kernel of the map `c` to the class group, which is
  -- generated by the principal ideles and the ideles that are units everywhere.
  have h_class : (A ⊔ idelesUnitOff S).index ∣ classNumber K := by
    obtain ⟨c, hc⟩ : ∃ c : (𝔸f K)ˣ →* ClassGroup (𝓞 K),
        c.ker = principalIdele.range ⊔ idelesUnitOff ∅ := exists_idele_classGroup_hom
    have h_ker_le : c.ker ≤ A ⊔ idelesUnitOff S :=
      hc.trans_le (sup_le_sup le_sup_left (idelesUnitOff_mono (Set.empty_subset S)))
    calc (A ⊔ idelesUnitOff S).index ∣ c.ker.index := index_dvd_of_le h_ker_le
      _ = Nat.card c.range := index_ker c
      _ ∣ Nat.card (ClassGroup (𝓞 K)) := card_subgroup_dvd_card c.range
      _ = classNumber K := Nat.card_eq_fintype_card
  have h_rel : A.relIndex (idelesUnitOff S) ∣ N.relIndex (idelesUnitOff S) := by
    rw [← inf_relIndex_right N]
    exact relIndex_dvd_of_le_left _ le_sup_right
  calc (A.map (artinMap Γ)).index ∣ A.index := index_map_dvd _ (artinMap_surjective Γ)
    _ = (A ⊔ idelesUnitOff S).index * A.relIndex (idelesUnitOff S) := by
      rw [← relIndex_mul_index le_sup_left, relIndex_sup_left, mul_comm]
    _ ∣ classNumber K * N.index :=
      mul_dvd_mul h_class (h_rel.trans (relIndex_dvd_index_of_normal N _))

/-- Let `K` be totally complex, `Γ` the Galois group of `Ω/K` and `S` a set of finite places of `K`,
and let the group of finite ideles that are `m`-th powers at the places of `S` have finite index.
There are finitely many points `p i ∈ Γ` and integers `n i ≥ 2`, with `∏ n i` dividing the class
number of `K` times this index, such that every locally constant homomorphism `x` on `Γ` that is
killed by `m` and unramified off `S` (`New.OddPart.IsUnramifiedTorsionHom`) has `n i • x (p i) = 0`,
and is zero if it vanishes at all `p i`. -/
lemma OddPart.exists_detecting_points_hom [IsTotallyComplex K] (m : ℕ)
    (h_finite : (idelesPowAt S m).index ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Γ) (n : ι → ℕ),
      -- (a) the orders `n i` are at least `2`
      (∀ i : ι, 2 ≤ n i) ∧
      -- (b) their product is bounded
      ∏ i : ι, n i ∣ classNumber K * (idelesPowAt S m).index ∧
      -- (c) a locally constant homomorphism `x`, killed by `m` and unramified off `S`, has
      -- `n i • x (p i) = 0` and is determined by its values at the `p i`
      ∀ {B : Type*} [AddCommGroup B] {x : Γ → B}, IsUnramifiedTorsionHom S m x →
        (∀ i : ι, n i • x (p i) = 0) ∧ ((∀ i : ι, x (p i) = 0) → x = 0) := by
  classical
  -- Let `A` be generated by the principal ideles and the ideles that are `m`-th powers at `S` and
  -- units off `S`, and `H` its image under the Artin map. The quotient of `Γ^ab` by `H` is finite,
  -- so a product of cyclic groups of orders `n i`. For every `f : B →+ ℚ/ℤ` the character `f ∘ x`
  -- factors through the quotient, and these `f` separate the points of `B`.
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S
  set H : Subgroup (TopologicalAbelianization Γ) := A.map (artinMap Γ)
  have h_index : H.index ∣ classNumber K * (idelesPowAt S m).index :=
    index_map_artinMap_dvd_classNumber_mul_index Γ S m
  have hQ_fin : Finite (TopologicalAbelianization Γ ⧸ H) := finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (mul_ne_zero (classNumber_pos K).ne' h_finite) h_index)
  obtain ⟨ι, hι, n, hn, ⟨ε⟩⟩ : ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i : ι, 1 < n i) ∧
      Nonempty ((TopologicalAbelianization Γ ⧸ H) ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite _
  -- `p i` is a representative in `Γ` of a representative in `Γ^ab` of the generator of factor `i`
  let p (i : ι) : Γ := (ε.symm (mulSingle i (.ofAdd 1))).out.out
  have hn_ne (i : ι) : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
  have h_card : H.index = ∏ i : ι, n i :=
    calc H.index = Nat.card ((i : ι) → Multiplicative (ZMod (n i))) := Nat.card_congr ε.toEquiv
      _ = ∏ i : ι, n i := by simp
  refine ⟨ι, hι, p, n, hn, by rwa [← h_card], fun {B} hB x hx ↦ ?_⟩
  -- The character `f ∘ x` kills `H`: by Artin reciprocity, `χ ∘ artinMap` kills `A` as soon as `χ`
  -- kills complex conjugations (`K` has none), is killed by `m` and is unramified off `S`.
  let χ (f : B →+ QZ) : QZChar Γ :=
    ⟨f ∘ x, (hx.isLocallyConstant.comp f).continuous, by simp [hx.map_mul]⟩
  have h_ker (f : B →+ QZ) {a : TopologicalAbelianization Γ} (ha : ε (mk a) = 1) :
      abelianLift (χ f) a = 1 := by
    have h_conj (c : Γ) (hc : IsComplexConj c) : (χ f).val c = 0 :=
      (hc.false_of_isTotallyComplex (K := K)).elim
    have h_decomp (w : FinPlace K) (_hw : w ∈ S) (g : Γ) (_hg : g ∈ decompGroup Γ (placeOver w)) :
        m • (χ f).val g = 0 := by simp [χ, ← map_nsmul, hx.nsmul_eq_zero]
    have h_inertia (w : FinPlace K) (hw : w ∉ S) (g : Γ) (hg : g ∈ inertiaGroup Γ (placeOver w)) :
        (χ f).val g = 0 := by simp [χ, hx.unramified w hw g hg]
    have h_le : H ≤ (abelianLift (χ f)).ker := map_le_iff_le_comap.mpr
      (sup_le_ker_abelianLift_artinMap S m (χ f) h_conj h_decomp h_inertia)
    exact h_le ((QuotientGroup.eq_one_iff a).mp (ε.map_eq_one_iff.mp ha))
  refine ⟨fun i ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_,
    fun h_zero ↦ funext fun g ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_⟩
  · -- `p i ^ n i` lies in `H`
    have h_pow : ε (mk (mk (p i) ^ n i)) = 1 := by
      simp [p, ← mulSingle_pow, ← ofAdd_nsmul, ZMod.natCast_self]
    simpa [χ, ← ofAdd_nsmul, ← map_nsmul] using h_ker f h_pow
  · -- modulo `H`, `g` is a product of powers of the `p i`
    have h_prod : ε (mk (mk g / ∏ i, mk (p i) ^ (ε (mk g) i).toAdd.valMinAbs)) = 1 := by
      ext
      simp [p, mulSingle, update]
    simpa [χ, h_zero] using h_ker f h_prod

end ExistenceTheorem

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

variable (G) in
/-- Let the profinite group `G` act on `Ω` as the Galois group of `Ω/K`, and let the valuation
subring `B` of `Ω` lie over the prime `v` of `K`. Then, for every `m ≠ 0`, some `γ ∈ G` is a tame
generator of order `m` at `B`. That is, `γ` lies in the inertia group of `B`, and for some
uniformiser `π` of `K` for `B` and some `m`-th root `y` of `π`, the quotient `γ y / y` is the fixed
primitive `m`-th root of unity `rootPowHom Ω m 1`. -/
lemma exists_isTameGeneratorFor (h : IsPlaceOver B v) : ∃ γ : G, IsTameGeneratorFor m B γ := by
  -- Take a uniformiser `π` of `K` that stays one in the decomposition field, and `y ^ m = π`.
  obtain ⟨π, hπ, hπ_local⟩ := h.exists_uniformiser G
  obtain ⟨y, hy⟩ := (DiscreteUnits.ofBase G Ω (.ofMul π)).val.exists_nsmul (n := m) out
  let ζ : DiscreteUnits Ω := (rootPowHom Ω m).val 1
  have hy_pow : (y.toMul : Ω) ^ m = algebraMap K Ω π := congrArg (·.toMul.val) hy
  -- With `ζ` the fixed `m`-th root of unity, `ζ * y` is another `m`-th root of `π`, and inertia
  -- is transitive on these roots.
  have same_pow : ((ζ + y).toMul : Ω) ^ m = (y.toMul : Ω) ^ m :=
    mod_cast by simp [ζ, mul_pow, (isPrimitiveRoot_rootPowHom_one ..).pow_eq_one]
  obtain ⟨h_galois, -, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser G
  -- so some `γ` in inertia carries `y` to `ζ * y`
  obtain ⟨γ, hγ, hγy⟩ := h_galois.exists_inertia_smul_eq_of_pow_eq hπ_local (pos m) hy_pow same_pow
  have h_act : unitsRep (γ : G) y = ζ + y := Additive.toMul.injective (Units.ext hγy)
  exact ⟨γ, hγ, π, y, h.isUniformiser_iff.2 hπ, hy, by rw [h_act, add_sub_cancel_right]⟩

instance instMulActionPlaceAboveLevel : MulAction G (PlaceAboveLevel N) :=
  @Sum.instMulAction G {B : ClosurePlace // B N < 1} (InfinitePlace Ω) _
    -- the places above `N` form a set that is stable under `G`, as `G` fixes `N`
    (SubMulAction.mk _ fun g _ hB ↦ by simpa using! (smul_apply_smul_lt_one_iff g).mpr hB).mulAction
    -- on the infinite places `G` acts through the automorphisms of `Ω` over `ℚ`
    (.compHom _ (toAlgAut G ℚ Ω))

/-! ### Selmer cocycles, `N`-units and split places -/

/-- Let `G` be a Galois group of `Ω` over a number field `K`, for instance an open subgroup of
another such group, and `S` a finite set of primes of `K`. For a finite discrete `G`-module, only
finitely many continuous cocycles vanish on the inertia group of every valuation subring of `Ω`
that lies over a prime outside `S` (`New.IsPlaceOver`). This is usually deduced from the
Hermite–Minkowski theorem; the proof here uses class field theory. -/
theorem finite_cocycles_unramified_outside (V : DiscreteModule R G) [Finite V]
    {S : Set (FinPlace K)} (hS : S.Finite) :
    {z ∈ Z1 V.ρ | ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g ∈ inertiaGroup G A, z g = 0}.Finite := by
  -- On an open subgroup `U` that acts trivially and contains no complex conjugation, a cocycle is
  -- a homomorphism; if unramified outside `S`, it is determined by its restrictions to the
  -- decomposition groups at a finite set `T` of primes. So a cocycle is determined by these and
  -- its values at representatives modulo `U`.
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup G, ∀ u ∈ N, ∀ y : V, V.ρ u y = V.ρ 1 y :=
    exists_openNormalSubgroup_apply_eq V.continuous
  -- `U`: the elements of `N` that fix the cube roots of unity.
  let U : Subgroup G :=
    (N.toOpenSubgroup ⊓ ⟨(cyclotomicCharMod Ω 3).ker, isOpen_ker_cyclotomicCharMod.out⟩).toSubgroup
  have h_act (u : U) (y : V) : V.ρ u y = y := by simpa using hN u u.property.left y
  have h_cyc (u : U) : cyclotomicCharMod Ω 3 (u : G) = 1 := u.property.right
  have h_fin_above : (FinPlace.below K ⁻¹' S : Set (FinPlace (fixedFieldOf U))).Finite := by
    simpa [preimage_compl] using
      tendsto_place_comap_cofinite (algebraMap K (fixedFieldOf U)) hS.compl_mem_cofinite
  -- `T`: a finite set of primes of the fixed field of `U` that contains those above `S`, such that
  -- principal ideles and ideles that are units outside `T` generate all finite ideles.
  obtain ⟨T, hT_fin : Finite T, hST : FinPlace.below K ⁻¹' S ⊆ T,
    hT_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤⟩ :=
      exists_superset_sup_idelesUnitOff_eq_top h_fin_above
  -- `res z`: the values of `z` at representatives modulo `U` and on the decomposition groups at
  -- the places in `T`.
  let res : (G → V) →+ (G ⧸ U → V) × ∀ w : T, decompGroup U (placeOver w.1) → V :=
    .mk' (fun z ↦ (fun q ↦ z q.out⁻¹, fun _ g ↦ z g)) fun _ _ ↦ rfl
  -- The decomposition group at each `w ∈ T` has finitely many continuous cocycles.
  have h_local (w : T) :
      Finite (Z1 ((V.restrictTo U).restrictTo (decompGroup U (placeOver w.1))).ρ) :=
    (w.1.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformiser U).1.finite_Z1 _
  -- `res` maps the unramified cocycles into a finite set, and is injective on them.
  refine (finite_univ.prod (.pi' h_local)).of_injOn (f := res) ?_ ?_
  · exact fun z ⟨⟨hz_cont, hz_mul⟩, _⟩ ↦
      ⟨mem_univ _, fun w ↦ ⟨hz_cont.comp (by fun_prop), fun g h ↦ hz_mul g h⟩⟩
  intro z₁ ⟨hz₁, h_unr₁⟩ z₂ ⟨hz₂, h_unr₂⟩ h_eq
  let z : G → V := z₁ - z₂
  obtain ⟨hz_cont, hz_mul⟩ : z ∈ Z1 V.ρ := sub_mem hz₁ hz₂
  have h_res : res z = 0 := by rw [map_sub, h_eq, sub_self]
  have h_coset (q : G ⧸ U) : z q.out⁻¹ = 0 := congrFun (congrArg Prod.fst h_res) q
  have h_dec (w : T) (u : decompGroup U (placeOver w.1)) : z u = 0 :=
    congrFun (congrFun (congrArg Prod.snd h_res) w) u
  have h_hom : (fun u : U ↦ z u) ∈ Z1 (.trivial ℤ U V) :=
    ⟨hz_cont.comp continuous_subtype_val, fun u u' ↦ by simp [hz_mul, h_act]⟩
  -- A continuous homomorphism on `U` that kills complex conjugations, the decomposition groups at
  -- `T` and the inertia groups outside `T` is zero.
  have h_zero : ∀ u : U, z u = 0 := by
    refine QZChar.eq_zero_of_unramified_off T hT_gen ⟨_, h_hom⟩ (fun c hc ↦ ?_)
      (fun w hw u hu ↦ h_dec ⟨w, hw⟩ ⟨u, hu⟩) fun w hw u hu ↦ ?_
    · -- A complex conjugation inverts the cube roots of unity, which `U` fixes.
      have h_sign : (1 : (ZMod 3)ˣ) = -1 := (h_cyc c).symm.trans hc.cyclotomicCharMod_eq_neg_one
      exact absurd h_sign (by decide)
    · -- A place outside `T` lies over a place outside `S`, where `z₁` and `z₂` are unramified.
      have h_below : w.below K ∉ S := fun h_mem ↦ hw (hST h_mem)
      have h_over : IsPlaceOver (placeOver w) (w.below K) :=
        w.isPlaceOver_placeOver.isPlaceOver_below
      simp [z, h_unr₁ _ h_below _ h_over u hu, h_unr₂ _ h_below _ h_over u hu]
  -- `z` vanishes at `r⁻¹`, for `r` the representative of `g`, and at `r⁻¹ * g ∈ U`; its zeros
  -- form a subgroup.
  refine sub_eq_zero.1 (funext fun g ↦ ?_)
  have h_prod : z ((g : G ⧸ U).out⁻¹ * g) = 0 := h_zero ⟨_, by simp [← QuotientGroup.eq]⟩
  exact ((cocycleKer V.ρ hz_mul).mul_mem_cancel_left (h_coset g)).1 h_prod

/-- For a finite discrete module `V` of `Gal(Ω/K)` and a finite set `S` of primes of `K`, only
finitely many continuous 1-cocycles with values in `V` vanish on all inertia groups above the primes
outside `S`. This is the case `G = Gal(Ω/K)` of `finite_cocycles_unramified_outside`.

Compare the finiteness of Galois cohomology with restricted ramification in Milne's Arithmetic
Duality Theorems. Here only degree one is treated, for cocycles rather than classes, and `V` itself
need not be unramified outside `S`. -/
lemma selmerZ1.finite_unramified_cocycles (V : DiscreteModule R Gal(Ω/K)) [Finite V]
    {S : Set (FinPlace K)} (hS : S.Finite) :
    (Z1 V.ρ ⊓ Submodule.pi (inertiaAbove Sᶜ) ⊥).carrier.Finite :=
  (finite_cocycles_unramified_outside V hS).subset fun _ ⟨hz, h_ine⟩ ↦
    ⟨hz, fun v hv A hA g hg ↦ h_ine g ⟨v, hv, A, hA, hg⟩⟩

namespace IsLargeLevel

variable {m N I U} {ι : Type} (s : SplitPlaces m N I U ι)

/-! ### `N`-units of `K` and split primes -/

/-- The property that the Frobenius elements `s.φ i` detect `m`-th roots: every `y` in `Ωˣ` whose
`m`-th power is an `N`-unit of the fixed field of `U`, and which every `s.φ i` fixes, is fixed by
all of `U`. -/
abbrev SplitPlaces.FrobeniiDetectRoots : Prop :=
  ∀ y : DiscreteUnits Ω, m • y ∈ fixedSUnits N U →
    (∀ i : ι, unitsRep (s.φ i) y = y) → ∀ g ∈ U, unitsRep g y = y

/-- Given split places `s : SplitPlaces m N I U ι`, with chosen primes indexed by a type `ι`, pass
to an open subgroup `B` that contains `U`. Let `Q` be an open normal subgroup of `B` that contains
`U` and fixes the `m`-th roots of unity. Let `σ` pick a representative of each coset of `B`. Take
the places `(σ x)⁻¹ • s.valuationSubring i`, the primes below them in the fixed field of `B`, and
the conjugated Frobenius elements. They form split places for `Q`, indexed by `ι × G ⧸ B`. Their
inertia set is the preimage of `I` in `B`. -/
def SplitPlaces.liftToSubgroup (B : OpenSubgroup G) (Q : OpenNormalSubgroup B.1) (hUB : U.1.1 ≤ B)
    (hUQ : U.1.1.subgroupOf B ≤ Q) (h_fix : ∀ g ∈ Q, cyclotomicCharMod Ω m g = 1) (σ : G ⧸ B.1 → G)
    (hσ : ∀ x : G ⧸ (B : Subgroup G), σ x = x) :
    SplitPlaces m N ((↑) ⁻¹' I) Q (ι × G ⧸ B.1) := by
  -- The place of index `(i, x)` is the translate of `s.valuationSubring i` by `(σ x)⁻¹`; it lies
  -- over `s.v i`, and over a prime `w (i, x)` of the field of `B`.
  have h_over (θ : ι × G ⧸ B.1) : IsPlaceOver ((σ θ.2)⁻¹ • s.valuationSubring θ.1) (s.v θ.1) :=
    (s.isPlaceOver θ.1).smul (σ θ.2)⁻¹
  -- `w (i, x)`: the prime of the field of `B` below the translate, and its prime in `K`.
  choose w hw h_below using fun θ ↦ (h_over θ).exists_above (L := fixedFieldOf B.1)
  have h_conj (θ : ι × G ⧸ B.1) : (σ θ.2)⁻¹ * s.φ θ.1 * (σ θ.2)⁻¹⁻¹ ∈ U := U.2.1 _ (s.isFrob _).2 _
  refine
    { cyclotomicCharMod_eq_one := h_fix
      dvd_level := s.dvd_level
      v := w
      v_injective := fun ⟨i, x⟩ ⟨j, y⟩ h_eq ↦ ?_
      level_notMem θ := s.level_notMem θ.1 ∘ by simp [← h_below]
      valuationSubring θ := (σ θ.2)⁻¹ • s.valuationSubring θ.1
      isPlaceOver := hw
      φ θ := ⟨_, hUB (h_conj θ)⟩
      isFrob θ := ⟨?_, hUQ (h_conj θ)⟩
      mem_inertia_iff g := (s.mem_inertia_iff g).trans ⟨?_, ?_⟩
      inertiaGroup_le hN hC _ hg := hUQ (s.inertiaGroup_le (by simpa) hC.isPlaceOver_below hg)
      principal_sup_idelesUnitOff F hF h_le :=
        have : NumberField (F.restrictScalars K) := hF
        s.principal_sup_idelesUnitOff (F.restrictScalars K) fun _ ha ⟨g, hg⟩ ↦
          h_le ha ⟨⟨g, hUB hg⟩, hUQ hg⟩ }
  · -- Equal primes lie over the same `s.v i`, and their two places differ by some `t ∈ B`. The
    -- decomposition groups over `s.v i` are in `U ≤ B`, so the two cosets agree.
    obtain rfl : i = j :=
      s.v_injective (by simpa [h_below] using congrArg (FinPlace.below K) h_eq)
    obtain ⟨t, ht⟩ := (h_eq ▸ hw (i, x) : IsPlaceOver _ (w (i, y))).exists_smul B.1 (hw (i, y))
    have h_dec : t * ((σ x)⁻¹ * σ y) ∈ decompGroup G ((σ y)⁻¹ • s.valuationSubring i) := by
      simpa [mul_smul]
    rw [← hσ x, ← hσ y, QuotientGroup.eq.2
      ((mul_mem_cancel_left t.2).1 (hUB (s.decompGroup_le (h_over (i, y)) h_dec)))]
  · -- The decomposition group lies in `B`, so the residue field does not grow.
    have h_card : (w θ).q = (s.v θ.1).q :=
      (((h_over θ).ramification_in_tower _ (hw θ)).1 ((s.decompGroup_le (h_over θ)).trans hUB)).1
    exact h_card ▸ (s.isFrob _).1.conj _
  · -- A prime above an unchosen prime is unchosen.
    rintro ⟨v, hN, hv, C, hC, hg⟩
    obtain ⟨v', hC', rfl⟩ := hC.exists_above (L := fixedFieldOf B.1)
    exact ⟨v', hN ∘ by simp, fun ⟨θ, hθ⟩ ↦ hv (by simp [← hθ, h_below]), C, hC', hg⟩
  · -- Every prime above `s.v i` is chosen: if `a` carries `C` to `s.valuationSubring i`, it is
    -- `w (i, a)`.
    rintro ⟨v, hN, hv, C, hC, hg⟩
    refine ⟨_, by simpa, fun ⟨i, hi⟩ ↦ ?_, C, hC.isPlaceOver_below, hg⟩
    obtain ⟨a, ha⟩ := hC.isPlaceOver_below.exists_smul G (hi ▸ s.isPlaceOver i)
    -- The place of index `(i, a)` is the translate of `C` by `(σ a)⁻¹ * a ∈ B`.
    exact hv ⟨(i, a), (hw _).unique
      (by simpa [smul_smul, ← ha] using! hC.smul (⟨_, QuotientGroup.eq.1 (hσ a)⟩ : B.1))⟩

end IsLargeLevel

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.Relations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- The group `A_v` of the local cocycles that are allowed at `v`. -/
abbrev localCocycles (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (D.place v) → M) :=
  D.allowed v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (D.place v))).ρ

/-- The natural number `p` can be avoided: it is prime to `m`, no prime of `S` divides it, and the
primes dividing it are unramified in the field of `U`. -/
structure Avoids (p : ℕ) : Prop where
  /-- `p` is prime to the modulus. -/
  coprime : m.Coprime p
  /-- No prime of `S` divides `p`. -/
  notMem : ∀ v ∈ D.localPrimes, ↑p ∉ v.asIdeal
  /-- The primes dividing `p` are unramified in the field of `U`. -/
  inertiaGroup_le (v : FinPlace K) (hv : ↑p ∈ v.asIdeal) (B : ClosurePlace)
    (hB : IsPlaceOver B v) : inertiaGroup Gal(Ω/K) B ≤ D.subgroup

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.RelationsModL
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations modulo ℓ

A lower bound for the number of reductions modulo `ℓ` of the relations off a finite set `T` of
primes, for a module whose submodule of points killed by `ℓ` has order `ℓ`. Here the forms on the
points killed by `ℓ` are lifted to relations, and the cocycles killed by `ℓ` are bounded by the
count for `M[ℓ]`.

* `New.RelationSetting.reductions`: the reductions modulo `ℓ` of the relations off `T`.
* `New.RelationSetting.exists_pow_le_card_reductions`: the lower bound for their number.

Notions from other files:
* `New.RelationSetting`: a module `M` over `Gal(Ω/K)`, where `Ω` is the fixed algebraic closure in
  which the number field `K` is embedded (`EmbeddedNumberField K`), unramified outside a finite set
  `S` of primes and with trivial complex conjugations, with a chosen place `D.place v` above each
  prime `v`, with local conditions at `S` on its decomposition group that contain the coboundaries,
  and an open normal subgroup `U` that fixes `M` and the `m`-th roots of unity;
* `New.RelationSetting.cocycles`: the cocycles that satisfy the local conditions, vanish at complex
  conjugations and are unramified outside `S` and a given set of primes;
* `New.RelationSetting.relations`: the functions, supported on `U`, with values in the characters of
  `M`, that have the properties of restrictions of dual cocycles; those off `T` satisfy the
  reciprocity law with the cocycles ramified at finitely many split primes outside `T`;
* `New.IsLargeLevel.SplitPlaces`: a family of primes prime to the level that split in the field of
  an open normal subgroup, with places above them and Frobenius elements.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.IsLargeLevel

namespace RelationSetting

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

/-- The reductions modulo `ℓ` of the relations off `T`, with values in `M* / ℓ M*`. -/
def reductions (ℓ : ℕ) (T : Finset (FinPlace K)) :
    Submodule R (Gal(Ω/K) → QuotSMulTop (ℓ : R) (CharacterModule M)) :=
  (D.relations T).map ((Submodule.mkQ _).compLeft Gal(Ω/K))

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period.hodgeTateMaps _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-! ### Pull-back of forms, base change and twists -/

variable [Module.Finite R T]

/-! ### Bounds, duals and cyclotomic twists -/

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

/-- Let R be algebraic over Z_p, `toGp` have open image, and T be finite free and potentially
crystalline (`hρ`). Let b: T' → Hom_R(T,R) be bijective with b(gx,gy) = χ(g)^c b(x,y). Then the
jump u of T' at γ has the multiplicity of the jump −u−c of T. This is the rule for Hodge–Tate
weights under a perfect pairing into a cyclotomic twist. -/
lemma jump_eq_of_pairing [Module R T'] {σ : Representation R Γ T'} (hρ : IsPotentiallyCrystalline ρ)
    (b : T' ≃ₗ[R] T →ₗ[R] R) (c : ℤ)
    (h_equiv : ∀ (g : Γ) (x : T') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    jump σ γ u = jump ρ γ (-u - c) := by
  let v : Basis (Free.ChooseBasisIndex R T) R T := Free.chooseBasis R T
  let w : Basis (Free.ChooseBasisIndex R T) R T' := v.dualBasis.map b.symm
  -- An invertible `P` whose columns are Hodge–Tate vectors of weights `k i`, the jumps of `T`.
  obtain ⟨P, k, h_frame, h_jumps, -⟩ := hρ.exists_isHodgeTateFrame v γ
  -- In the basis `w` of `T'` dual to `v`, the rows of `Pᵀ` are forms of weights `-c - k i`.
  have h_rows : ∀ᶠ g : Γ in nearOne Γ, ∀ i l : Free.ChooseBasisIndex R T,
      (P.valᵀ * ((σ g).toMatrix w w).map γ) i l =
        (χ g ^ (-(-c - k i))).val • toGp g • P.valᵀ i l := by
    filter_upwards [h_frame] with g hg i l
    -- `M` is the transpose of the matrix of `σ g`, and inverts that of `ρ g` up to `χ(g) ^ c`.
    set M := toMatrix₂ w v (b.toLinearMap ∘ₗ σ g) with hM
    have h_transpose : (σ g).toMatrix w w = Mᵀ := by
      ext m j
      simp [hM, w, toMatrix_apply]
    have h_mul : M * (ρ g).toMatrix v v = (χ g ^ c).val • 1 := by
      ext m j
      simp [hM, ← toMatrix₂_compl₂, h_equiv, w, one_apply, Finsupp.single_apply, eq_comm]
    -- Apply `M` to the frame relation for the column `i` of `P`.
    have h_paired : ((cyclotomicGp (toGp g) ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) •
          (M.map γ *ᵥ P.val.col i) l =
        (χ g ^ c).val • toGp g • P.val l i := by
      rw [← Pi.smul_apply, ← Matrix.mulVec_smul, ← hg i, mulVec_mulVec, ← Matrix.map_mul, h_mul]
      simp [mulVec_apply_eq_sum, one_apply, apply_ite]
    have h_entry : (P.valᵀ * ((σ g).toMatrix w w).map γ) i l = (M.map γ *ᵥ P.val.col i) l := by
      rw [h_transpose, transpose_map, ← transpose_mul]
      rfl
    calc (P.valᵀ * ((σ g).toMatrix w w).map γ) i l
        = (χ g ^ k i).val • (χ g ^ (-k i)).val • (M.map γ *ᵥ P.val.col i) l := by
          simp [h_entry, smul_smul]
      _ = (χ g ^ k i).val • (χ g ^ c).val • toGp g • P.val l i :=
          congrArg ((χ g ^ k i).val • ·) h_paired
      _ = (χ g ^ (-(-c - k i))).val • toGp g • P.valᵀ i l := by
          simp [smul_smul, sub_eq_add_neg, _root_.zpow_add, mul_comm]
  have h_dual : HasJumps σ γ (univ.val.map fun i ↦ -c - k i) :=
    (hasJumps_of_rows w (unitOfInvertible P.valᵀ) _ h_rows).left
  -- Count the `i` with `u = -c - k i`, that is `-u - c = k i`.
  rw [h_jumps, h_dual, Multiset.count_map, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr fun i _ ↦ by omega)

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.BlochKato
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bloch–Kato crystalline cocycles: reduction modulo p^m, rank and vanishing

Let `T` be a finite free `ℤ_[p]`-module of rank d with an action `ρ` of a group Γ, and let
j = `𝒥.toGp`, given by the structure `𝒥 : New.Period.OverGp Γ p`, map Γ with open image of index n
to the absolute Galois group `New.Gp` of ℚ_p. The Bloch–Kato cocycles
Z_f(T) = `New.Period.crysCocycles ρ` are the maps Γ → T that become coboundaries over the period
ring B = `New.Period.Bmax`. χ = `New.Period.χ` is the cyclotomic character `New.cyclotomicGp`
composed with j. The file proves basic properties of Z_f(T), builds admissible extensions from
crystalline cocycles of potentially crystalline representations, studies reduction modulo p^m, and
computes the rank of Z_f(T) and its vanishing.

## Main definitions and results

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: for potentially crystalline T, in a
  ℤ_p-basis of T, an automorphism of B_dR^ι that makes the action of Γ coordinatewise and carries
  (B_dR^+)^ι to the lattice given by the jumps of T.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`: the extension of a trivial
  module by T given by cocycles in `New.Period.crysCocycles` is admissible along the same filter as
  T (`New.Period.IsAdmissible`).
* `New.Period.IsPotentiallyCrystalline.reducedCocycle`: for an equivariant additive map `q` from `T`
  to a discrete module `V` with kernel `p ^ m T`, the map sending a crystalline cocycle `c` to the
  continuous cocycle `q ∘ c`.
* `New.Period.crysCocycles.finrank_eq`: for potentially crystalline T, Z_f(T) is finitely generated
  over ℤ_p of rank d + n·(number of negative Hodge–Tate jumps).
* `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`: for potentially crystalline T
  with positive jumps, Z_f(T) is torsion modulo coboundaries.
* `New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`: let Γ act through χ^(−a) with a ≥ 0. Then
  crystalline cocycles vanish where the action is trivial. When a = 0 we also need j(s) to lie in
  inertia.

Notions from other files:
* `New.Period.IsPotentiallyCrystalline`: the elements of Bmax ⊗ T fixed by all g with j(g) near 1
  span Bmax ⊗ T over Bmax.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.DiscreteModule.HoldsCorestrictions`: for a discrete Γ-module V, an open subgroup U of Γ and
  groups of cocycles Y′ ≤ Z¹(U, V) and Y ≤ Z¹(Γ, V), the group Y contains every coboundary and a
  corestriction of each y in Y′: there is a cocycle F with values in the functions Γ/U → V whose
  Shapiro image is y and whose sum over Γ/U lies in Y.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the γ-semilinear f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.

## Relation to the literature

Known result: Bloch–Kato finite local condition, rank formula. Here it is treated on cocycles of a
lattice in a potentially crystalline representation. The rank is counted from the fundamental exact
sequence. Local duality is not treated in this file, only the reduction of crystalline cocycles
modulo p^m. Source: S. Bloch, K. Kato, L-functions and Tamagawa numbers of motives, Grothendieck
Festschrift I (1990), Prop. 3.8, Cor. 3.8.4; J. Bellaïche, An introduction to the conjecture of
Bloch and Kato, Clay Summer School notes (2009), Prop. 2.8, Thm 2.1.
-/

noncomputable section

/-!
## Crystalline cocycles: functoriality, coboundaries and saturation

* `New.Period.crysCocycles.comp_mem`: an equivariant map carries crystalline cocycles to crystalline
  cocycles.
* `New.Period.crysCocycles.coboundary_mem`, `New.Period.crysCocycles.apply_mul`: `crysCocycles ρ`
  contains the coboundaries and, for `T` free over `ℤ_p`, consists of cocycles.
* `New.Period.crysCocycles.mem_of_smul_mem`: `crysCocycles ρ` is saturated in the maps Γ → T.
-/

namespace New.Period

/-!
## Hodge bases and cocycle extensions of potentially crystalline representations

* `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`: a basis of B_dR ⊗ T adapted to the Hodge
  filtration in which the action of Γ is coordinatewise.
* `New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`,
  `New.Period.jump_extensionRep_le`: the extension of a trivial module by T given by crystalline
  cocycles is admissible, and its Hodge–Tate jumps u ≠ 0 are at most those of T.
* `New.Period.crysCocycles.eventually_eq_pow_smul`: a crystalline cocycle is divisible by p^m near
  1, for every m.
-/

section CocycleContinuity

variable {p : ℕ} [ThePrime p]
  {Γ R T C : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup C] [Module R C] [Module ℤ_[p] C]
  [IsScalarTower ℤ_[p] R C] [OverGp Γ p] {ρ : Representation R Γ T}

open _root_.Algebra _root_.Submodule _root_.GRHReadable.Matrix _root_.Matrix _root_.IsScalarTower _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.NonarchimedeanGroup _root_.algebraMap
/-- Hodge basis over B_dR. Let `j = toGp : Γ → Gal(Q̄_p/Q_p)` have open image, and let T be
potentially crystalline with a finite ℤ_p-basis e indexed by ι. There are integers k_i and a
ℤ_p-linear automorphism N of B_dR^ι such that: (a) the k_i, with multiplicity, are the Hodge–Tate
jumps of T over ℤ_p at the inclusion ℤ_p → ℂ_p; (b) N carries the action `coordAction ρ e g` of each
g on B_dR^ι (the matrix `repMatrix ρ e g` of ρ(g) in e, with j(g) acting on the entries), read
through e, to the coordinatewise action of j(g); (c) a vector b is the image under N of a vector
with coordinates in B_dR^+ if and only if each b_i lies in the Hodge filtration step t^(−k_i)
B_dR^+; (d) for some invertible matrix W over B_dR^+, with `hodgeMatrix W k` = W·diag(t^(k_i)) and t
the period `tUnit`, the matrix of ρ(g) in e times j(g) applied to `hodgeMatrix W k` equals
`hodgeMatrix W k`, for all g.

This is a case of the existence of bases adapted to the Hodge filtration (Brinon–Conrad 6.3.7). -/
lemma IsPotentiallyCrystalline.exists_hodge_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsPotentiallyCrystalline ρ) (e : Module.Basis ι ℤ_[p] T) :
    ∃ (k : ι → ℤ) (N : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR),
      -- (a)
      HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) (univ.val.map k) ∧
      -- (b)
      (∀ (g : Γ) (y : ι → BdR), N (coordAction ρ e g y) = toGp g • N y) ∧
      -- (c)
      (∀ b : ι → BdR, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i : ι, b i ∈ hodgeFil (-k i)) ∧
      -- (d)
      ∃ W : (Matrix ι ι BdRPlus)ˣ, ∀ g : Γ,
        (repMatrix ρ e g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k := by
  -- Galois descent turns periods fixed near `1` into an invertible matrix `U` of periods fixed by
  -- all of `Γ`. Its Hodge form `hodgeMatrix W k = W · diag (t ^ k i)`, with `W` invertible over
  -- `BdRPlus`, is again invariant, and `N` is the inverse of multiplication by it.
  have h_descent (v : ι → BdR) (hv : ∀ᶠ g in nearOne Γ, coordAction ρ e g v = v) :
      v ∈ span BdR {v | ∀ g, coordAction ρ e g v = v} := by
    obtain ⟨t, ht_nhds, ht_sub⟩ := Filter.mem_comap.mp hv
    -- `v` is fixed by all `g` with `toGp g` in an open subgroup `V`. Being closed, `V` is the
    -- fixer of its fixed field in `PadicAlgCl p`, over which the descent takes place.
    obtain ⟨V, hV⟩ := is_nonarchimedean t ht_nhds
    have h_semilinear (g : Γ) (a : PadicAlgCl p) (x : ι → BdR) :
        coordAction ρ e g (a • x) = (toGp g • a) • coordAction ρ e g x := by
      simp [coordAction, funext_iff, mulVec_eq_sum, mul_sum, mul_left_comm, Algebra.smul_def]
    exact span_subset_span (PadicAlgCl p) BdR _ (mem_span_fixed toGp _ h_semilinear
      (fun g hg ↦ ht_sub (hV hg)) (InfiniteGalois.fixingSubgroup_fixedField ⟨_, V.isClosed⟩).le)
  have h_span : ⊤ ≤ span BdR {v : ι → BdR | ∀ g, coordAction ρ e g v = v} := by
    refine (top_le_span_fixed (ρ := overZp ρ) e h (ofId ℤ_[p] (PadicAlgCl p))).trans
      (span_le.mpr fun v hv ↦ h_descent v ?_)
    -- The matrix of `ρ g` in `hv` (`toMatrix`) and in `coordAction` (`toMatrixAlgEquiv`) agree only
    -- by unfolding.
    simpa [comp_def, ← algebraMap_apply] using! hv
  obtain ⟨U, hU⟩ : ∃ U : GL ι BdR, ∀ (i : ι) (g : Γ),
      coordAction ρ e g ((U : Matrix ι ι BdR).col i) = (U : Matrix ι ι BdR).col i :=
    exists_GL_col_mem_of_span _ h_span
  -- The filter is `⊤`: the frame is invariant under all of `Γ`.
  obtain ⟨Y, W, k, h_frame⟩ := Period.exists_isHodgeFrame Γ le_top U.isUnit
      (Filter.eventually_top.mpr fun g ↦ ext_col fun i ↦ hU i g)
  have hW : IsUnit W := h_frame.isUnit
  have h_inv (g : Γ) : (repMatrix ρ e g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k :=
    Filter.eventually_top.mp h_frame.eventually_mul_smul_eq g
  have h_unit : IsUnit (hodgeMatrix W k) := ⟨U * Y.toGL.map _, h_frame.mul_map_eq⟩
  let L : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR := DistribMulAction.toLinearEquiv _ _ h_unit.unit
  have hL (b : ι → BdR) : L b = hodgeMatrix W k *ᵥ b := rfl
  -- Reducing `W` by `thetaBdR` gives a Hodge–Tate frame over `ℂ_[p]` of weights `k`.
  have h_jumps : HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) (univ.val.map k) :=
    And.left <| hasJumps_of_rows e (.map _ hW.unit)⁻¹ k (.of_forall fun g ↦
      inv_mul_apply_of_isHodgeTateFrame (isHodgeTateFrame_of_hodgeMatrix (h_inv g)))
  -- In the frame `hodgeMatrix W k` the action is coordinatewise.
  have h_act (g : Γ) (b : ι → BdR) : coordAction ρ e g (L b) = L (toGp g • b) := by
    have h_inv_mulVec :
        ((repMatrix ρ e g).map (↑) * toGp g • hodgeMatrix W k) *ᵥ (toGp g • b) =
          hodgeMatrix W k *ᵥ (toGp g • b) := by rw [h_inv g]
    simpa [hL, funext_iff, coordAction, ← mulVec_mulVec, mulVec_apply_eq_sum, smul_sum]
      using h_inv_mulVec
  refine ⟨k, L.symm, h_jumps, ?_, ?_, hW.unit, h_inv⟩
  · -- Clause (b): it suffices to test on the vectors `L b`.
    exact fun g ↦ L.surjective.forall.mpr fun b ↦ by simp [h_act]
  · -- Clause (c). Since `W` is invertible over `BdRPlus`, the vectors over `BdRPlus` are the
    -- `W x`, and `W x = W t ^ k b` says `b i = x i * t ^ (-k i)`.
    intro b
    refine hW.smul_bijective.surjective.exists.trans ?_
    simp [L.symm_apply_eq, mem_hodgeFil, Classical.skolem, ← funext_iff,
      ← h_unit.smul_left_cancel (y := b)]
    show (∃ x : ι → BdRPlus, (fun i ↦ ((W *ᵥ x) i : BdR)) = L b) ↔
      ∃ f : ι → BdRPlus,
        (hodgeMatrix W k *ᵥ fun i ↦ (f i : BdR) * ((tUnit : BdR) ^ k i)⁻¹) = hodgeMatrix W k *ᵥ b
    simp [hL, funext_iff, hodgeMatrix, mulVec_apply_eq_sum]
    field_simp

open _root_.Filter _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.PadicInt _root_.GRHReadable.New.Period.crysCocycles

variable (a : C →ₗ[R] crysCocycles ρ) [Free ℤ_[p] T]

attribute [local simp] _root_.GRHReadable.New.Period.extensionRep
/-- Let `F` be a filter on `Γ`, and suppose `ρ` is admissible for `F`: the elements of `Bmax ⊗ T`
fixed by `j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. Then the same holds, with
the same `F`, for `extensionRep a`, the representation `g(y, c) = (ρ(g) y + a(c)(g), c)` on `T × C`
given by an `R`-linear family `a` of crystalline cocycles. -/
lemma isAdmissible_extensionRep {F : Filter Γ} (h : IsAdmissible ρ F) :
    IsAdmissible (extensionRep a) F := by
  refine isAdmissible_of_one_tmul_mem_span ?_
  rintro ⟨l, x⟩
  obtain ⟨y, hy⟩ : ∃ y : TensorProduct ℤ_[p] Bmax T,
      ∀ g : Γ, 1 ⊗ₜ (a x : Γ → T) g = tensorAction Bmax (toGp g) (ρ g) y - y :=
    (a x).prop
  -- Let `i` be the equivariant inclusion of `Bmax ⊗ T` in `Bmax ⊗ (T × C)`, and `y` a period
  -- whose coboundary is `1 ⊗ a x`. Then `1 ⊗ (l, x)` is the sum of `i (1 ⊗ l + y)`, which lies in
  -- the span of the invariants because `ρ` is admissible, and an element fixed by all of `Γ`.
  have h_inl (g : Γ) (t : T) : inl ℤ_[p] T C (ρ g t) = extensionRep a g (inl ℤ_[p] T C t) := by
    simp
  let i : TensorProduct ℤ_[p] Bmax T →ₗ[Bmax] TensorProduct ℤ_[p] Bmax (T × C) :=
    periodTensorMap Bmax Bmax (inl ℤ_[p] T C)
  have h_image : i (1 ⊗ₜ l + y) ∈ span Bmax (fixedPeriods (extensionRep a) Bmax F) :=
    h.periodTensorMap_mem_span_fixedPeriods (.of_forall h_inl) _
  have h_fixed : 1 ⊗ₜ (l, x) - i (1 ⊗ₜ l + y) ∈ fixedPeriods (extensionRep a) Bmax F := by
    refine .of_forall fun g ↦ ?_
    -- `g • y = 1 ⊗ a x g + y`, and the term `a x g` cancels the one in `g • (l, x)`.
    rw [map_sub, tensorAction_periodTensorMap (g := ρ g) (h_inl g), map_add,
      ← add_eq_of_eq_sub (hy g)]
    simp [i, tensorAction, periodTensorMap, ← sub_sub, ← TensorProduct.tmul_sub]
  exact (sub_mem_iff_left _ h_image).1 (subset_span h_fixed)

omit [Module ℤ_[p] C] [IsScalarTower ℤ_[p] R C] in
/-- Let T be free over ℤ_p and finite over R, let `a` be an R-linear family of crystalline cocycles,
and let γ : R → ℂ_p be a ℤ_p-algebra map. For every integer u ≠ 0, the multiplicity
`jump (extensionRep a) γ u` of the jump u of the extension of C by T is at most `jump ρ γ u`.

This is one inequality of the additivity of Hodge–Tate weights in exact sequences. -/
lemma jump_extensionRep_le [Module.Finite R T] {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {u : ℤ} (hu : u ≠ 0) :
    jump (extensionRep a) γ u ≤ jump ρ γ u := by
  -- Restriction of forms from `T × C` to `T` is injective in weight `u ≠ 0`.
  let res : hodgeTateMaps (extensionRep a) γ u →ₗ[PadicAlgCl p] hodgeTateMaps ρ γ u :=
    hodgeTateMaps.pull (inl R T C) (by simp)
  refine finrank_le_finrank_of_injective (f := res) ((injective_iff_map_eq_zero _).2 fun f hf ↦ ?_)
  ext y
  -- The map `res f` is `f` composed with `inl`, so `f` vanishes on `T`. The difference `g y - y`
  -- lies in `T`, so `f y = χ(g) ^ (-u) • g • f y` near `1`, and by Tate's theorem `f y = 0`.
  have h_vanish (t : T) : f.val (inl R T C t) = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val hf) t
  have h_fix (g : Γ) : f.val (extensionRep a g y) = f.val y := by
    have h_diff : extensionRep a g y - y = inl R T C (extensionRep a g y - y).fst := by
      ext <;> simp
    rw [← sub_eq_zero, ← map_sub, h_diff, h_vanish]
  -- Near `1`, `f y` is therefore fixed by the twisted Galois action of weight `u`.
  have h_twist : ∀ᶠ g : Γ in nearOne Γ, (cyclotomicGp (toGp g) ^ (-u)).val • toGp g • f.val y =
      f.val y := (f.prop y).mono fun g hg ↦ by simpa using hg.symm.trans (h_fix g)
  exact tate_eq_zero_of_cyclotomicGp_twist (neg_ne_zero.2 hu)
    (nhds_one_le_map_nearOne Γ (h_twist.mono fun g hg ↦ by simpa using hg))

end CocycleContinuity

/-!
## Crystalline cocycles modulo p^m: continuity and corestriction

In the main results of this section, `𝒥.toGp` is an open embedding and `T` is potentially
crystalline.
-/

section CocycleReduction

open _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Period.crysCocycles _root_.PadicInt _root_.LinearMap _root_.LE _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Topology
variable {p : ℕ} [ThePrime p]
  {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

/-- The additive homomorphism from ℤ_p/p^m to the multiplicative group of Q̄_p, written additively,
that sends the class of a to ζ^a, where ζ is the primitive p^m-th root of unity chosen in
`New.rootPowHom`. -/
def zmodPowToUnits (m : ℕ) : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) :=
  (rootPowHom (PadicAlgCl p) (p ^ m)).val.comp
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ m}) (toZModPow m)
      (by simp [← ker_toZModPow])).toAddMonoidHom

end CocycleReduction

end New.Period

/-!
## Bloch–Kato cocycles: rank, finiteness and vanishing

The rank comes from the fundamental exact sequence of p-adic periods.
-/

section BlochKato
namespace New.Period

open _root_.GRHReadable.Function _root_.Function _root_.Module _root_.IsScalarTower _root_.Submodule _root_.Multiset _root_.GRHReadable.New.Period.Bmax _root_.GRHReadable.New.Period.crysCocycles _root_.Algebra _root_.IsScalarTower.Algebra _root_.IsFractionRing _root_.LinearMap _root_.QuotientAddGroup _root_.NeZero _root_.algebraMap _root_.PadicInt _root_.GRHReadable.Matrix _root_.Matrix
variable {p : ℕ} [ThePrime p]
  {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

/-- Rank–nullity for preimages: for a linear map e of modules over a domain and a submodule N of
the target, rk e⁻¹(N) = rk (N ∩ im e) + rk ker e. -/
lemma rank_comap_eq_add [IsDomain R] [Module R T'] {e : T →ₗ[R] T'} {N : Submodule R T'} :
    Module.rank R (N.comap e) = Module.rank R ↥(N ⊓ e.range) + Module.rank R e.ker := by
  rw [← (e.domRestrict _).rank_range_add_rank_ker, range_domRestrict, N.map_comap_eq, inf_comm,
    ker_domRestrict, (comapSubtypeEquivOfLe e.ker_le_comap).rank_eq]

/-- If the submodule A lies in B and every element of B has a nonzero multiple in A, then A and B
have the same rank. -/
lemma rank_eq_of_le_of_torsion [IsDomain R] [Module R T'] {A B : Submodule R T'} (hAB : A ≤ B)
    (h_tors : ∀ y ∈ B, ∃ t ≠ (0 : R), t • y ∈ A) :
    Module.rank R A = Module.rank R B := by
  have h_quot : Module.rank R (B ⧸ A.submoduleOf B) = 0 :=
    rank_eq_zero_iff.mpr <| (mkQ_surjective _).forall.mpr fun ⟨y, hy⟩ ↦
      (h_tors y hy).imp fun t ⟨ht, h_mem⟩ ↦ ⟨ht, (ker_mkQ _).ge h_mem⟩
  simp [← (A.submoduleOf B).rank_quotient_add_rank, h_quot, (submoduleOfEquivOfLe hAB).rank_eq]

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- If the coboundary `coboundaryMap (coordAction ρ ε) x` (g ↦ g x − x, with Γ acting on
`ι → BdRPlus` through the basis `ε` of `T`) of a vector `x` over `BdRPlus` has entries in `ℚ_[p]`,
one power of `p` makes all of them integral. -/
lemma exists_pow_mul_coboundary_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {c : Γ → ι → ℚ_[p]}
    (hc : ∀ (g : Γ) (i : ι), (c g i : BdRPlus) = coboundaryMap (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ‖(p : ℚ_[p]) ^ s * c g i‖ ≤ 1 := by
  -- The map `thetaBdR` to `ℂ_[p]` bounds the entries in terms of `x` alone, as `Γ` acts by
  -- isometries and integral matrices.
  set M : ℝ := ∑ i : ι, ‖thetaBdR (x i)‖ + ‖thetaBdR ∘ x‖
  have hc_norm (g : Γ) (i : ι) : ‖c g i‖ ≤ M := by
    have h_norm : ‖c g i‖ = ‖∑ j : ι, algebraMap ℤ_[p] ℂ_[p] (repMatrix ρ ε g i j) *
        toGp g • thetaBdR (x j) - thetaBdR (x i)‖ := by
      simpa [coordAction, mulVec.eq_unfold, dotProduct] using
        congrArg (fun b : BdRPlus ↦ ‖thetaBdR b‖) (hc g i)
    unfold M
    grw [h_norm, norm_sub_le, norm_sum_le, ← norm_le_pi_norm _ i]
    gcongr
    all_goals simp [mul_le_of_le_one_left, algebraMap_apply _ ℚ_[p] ℂ_[p], norm_le_one]
  obtain ⟨s, hs⟩ : ∃ n : ℕ, M < p ^ n := pow_unbounded_of_one_lt M (p.one_lt_cast.mpr Fact.out)
  exact ⟨s, fun g i ↦ by simpa [field, pos] using (hc_norm g i).trans hs.le⟩

/-- If the crystalline cocycles have rank `n` over ℤ_p, they form a finite ℤ_p-module of finite rank
`n`: the module is separated and torsion free, so a bound on its rank gives finite generation. -/
lemma crysCocycles.finite_and_finrank_eq_of_rank_eq {n : ℕ}
    (h_rank : Module.rank ℤ_[p] (crysCocycles ρ) = n) :
    Module.Finite ℤ_[p] (crysCocycles ρ) ∧ finrank ℤ_[p] (crysCocycles ρ) = n := by
  have h_sep : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (crysCocycles (overZp ρ)) :=
    isHausdorff_of_injective_pi _ _ (crysCocycles (overZp ρ)).injective_subtype
  obtain ⟨-, h_finite⟩ := free_finite_of_rank_le
    (maximalIdeal_eq_span_p.trans span_insert_zero.symm) h_sep (by simp [ne]) _ h_rank.le (by simp)
  exact ⟨h_finite, finrank_eq_of_rank_eq h_rank⟩

/-- The Frobenius `φ` of `Bmax` fixes the `p`-adic integers. -/
lemma frobEnd_algebraMap_padicInt (a : ℤ_[p]) :
    frobEnd (algebraMap ℤ_[p] Bmax a) = algebraMap ℤ_[p] Bmax a := by simp [frobEnd]

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- Bounded denominators. Let `Dy : Γ → ι → Bmax` have entries fixed by `φ` that, read in `BdR`,
are the coboundary of a vector `x` over `BdRPlus`. Then one power `p ^ s` makes all entries of
`Dy` integral `p`-adic numbers. -/
lemma exists_padicInt_eq_pow_smul_of_frobEnd_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {Dy : Γ → ι → Bmax}
    (h_fixed : ∀ (g : Γ) (i : ι), frobEnd (Dy g i) = Dy g i)
    (h_coboundary : ∀ (g : Γ) (i : ι), (Dy g i : BdR) = coboundaryMap (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ∃ t : ℤ_[p], (t : Bmax) = (p : ℤ_[p]) ^ s • Dy g i := by
  -- The entries are `p`-adic numbers `c g i`, with bounded denominators by
  -- `exists_pow_mul_coboundary_integral`.
  have h_padic (g : Γ) (i : ι) : ∃ a : ℚ_[p], (a : Bmax) = Dy g i :=
    exists_padic_eq_of_frobEnd_fixed (h_fixed g i) (h_coboundary g i)
  choose c hc using h_padic
  have hc_coboundary (g : Γ) (i : ι) : (c g i : BdRPlus) = coboundaryMap (coordAction ρ ε) x g i :=
    coe_inj.1 (.trans (by simp [← hc, ← IsScalarTower.algebraMap_apply]) (h_coboundary g i))
  obtain ⟨s, hs⟩ := exists_pow_mul_coboundary_integral hc_coboundary
  refine ⟨s, fun g i ↦ ⟨⟨p ^ s * c g i, hs g i⟩, ?_⟩⟩
  -- `(p ^ s * c g i : ℤ_[p])` and `p ^ s • c g i` agree in `Bmax` through `ℚ_[p]`. `erw` is needed
  -- because the coercion of `ℤ_[p]` into `Bmax` matches the one through `ℚ_[p]` only after
  -- unfolding.
  erw [← hc, ← algebraMap.coe_smul]
  exact algebraMap_apply ..

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in
/-- The side of the coboundaries in the rank count of `New.Period.crysCocycles.finrank_eq`. In the
coordinates of a basis `ε` of `T`, let `D y = (g ↦ g y - y)` be the coboundary map on vectors over
`Bmax` and `incl` the map from functions `Γ → T` to functions `Γ → ι → Bmax`. The vectors `y` whose
coboundary `D y` comes from a function `Γ → T` form a module of rank `rk Z_f(T) + rk ker D`. -/
lemma rank_comap_coboundary_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ε : Basis ι ℤ_[p] T) :
    let D : (ι → Bmax) →ₗ[ℤ_[p]] Γ → ι → Bmax := coboundaryMap (coordAction (B := Bmax) ρ ε)
    let incl : (Γ → T) →ₗ[ℤ_[p]] Γ → ι → Bmax :=
      ((Algebra.linearMap ℤ_[p] Bmax).compLeft ι ∘ₗ ε.equivFun.toLinearMap).compLeft Γ
    Module.rank ℤ_[p] (incl.range.comap D) =
      Module.rank ℤ_[p] (crysCocycles ρ) + Module.rank ℤ_[p] D.ker := by
  intro D incl
  -- `D` maps the module onto `crysCocycles ρ`, read in coordinates, with kernel `ker D`.
  have hZ : (crysCocycles ρ).restrictScalars ℤ_[p] = D.range.comap incl := by
    ext
    simp [crysCocycles, D, incl, reindex_equiv (ε.baseChange _).equivFun, ↓← equivFun_tensorAction,
      (ε.baseChange _).ext_elem_iff, eq_comm, Algebra.smul_def, funext_iff]
  rw [rank_comap_eq_add, ← D.range.map_comap_eq, ← hZ,
    rank_map_eq fun _ ↦ by simp [incl, ε.ext_elem_iff, funext_iff]]
  rfl

/-- The side of the fundamental exact sequence in the rank count of
`New.Period.crysCocycles.finrank_eq`. Let `k : ι → ℤ` and let `N` be a ℤ_p-linear automorphism of
`ι → BdR` that carries the vectors with entries in `BdRPlus` exactly onto the `b` with each `b i` in
`hodgeFil (-k i)`, as in (c) of `New.Period.IsPotentiallyCrystalline.exists_hodge_basis`; let `P` be
this image, `u` the map sending a vector over `Bmax` to `N` of its image in `ι → BdR`, and `w` the
inclusion of vectors over `K = localFieldOf Γ` into `ι → BdR`. For a ℤ_p-submodule `Z` of
`ι → Bmax`, the preimage of `Z × (range of w mod P)` under `Φ y = (φ y - y, u y mod P)`, with `φ`
the Frobenius acting entrywise, has ℤ_p-rank `rk Z + rk (K ^ d⁻) + rk (ℚ_p ^ ι)`, where `d⁻` is the
number of `i` with `k i < 0`. -/
lemma rank_comap_frob_sub_prod_eq {ι : Type} [Fintype ι] [DecidableEq ι] {k : ι → ℤ}
    {N : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR}
    (hP : ∀ b : ι → BdR, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i : ι, b i ∈ hodgeFil (-k i))
    (Z : Submodule ℤ_[p] (ι → Bmax)) :
    let P : Submodule ℤ_[p] (ι → BdR) :=
      (N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] BdRPlus BdR).toLinearMap.compLeft ι).range
    let u : (ι → Bmax) →ₗ[ℤ_[p]] ι → BdR :=
      N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] Bmax BdR).toLinearMap.compLeft ι
    let w : (ι → localFieldOf Γ) →ₗ[ℤ_[p]] ι → BdR :=
      ((toAlgHom ℤ_[p] (PadicAlgCl p) BdR).comp
        ((localFieldOf Γ).val.restrictScalars ℤ_[p])).toLinearMap.compLeft ι
    let Φ : (ι → Bmax) →ₗ[ℤ_[p]] (ι → Bmax) × ((ι → BdR) ⧸ P) :=
      (actionRep ℤ_[p] (ι → Bmax) (.id FrobGal) ⟨.ofAdd 1, 1⟩ - 1).prod (P.mkQ ∘ₗ u)
    Module.rank ℤ_[p] ((Z.prod (P.mkQ ∘ₗ w).range).comap Φ) =
      Module.rank ℤ_[p] Z + Module.rank ℤ_[p] ({i // k i < 0} → localFieldOf Γ) +
        Module.rank ℤ_[p] (ι → ℚ_[p]) := by
  intro P u w Φ
  -- The fundamental exact sequence: `Φ` is onto with kernel `ι → ℚ_[p]`.
  have hΦ_range : Φ.range = ⊤ := by
    refine range_eq_top.2 ?_
    rintro ⟨c, ⟨b⟩⟩
    simpa [Φ, P, u, Classical.skolem, forall_and, range_comp, ↓Quotient.quot_mk_eq_mk,
      Submodule.Quotient.eq,
      N.symm_apply_eq, funext_iff] using! fun i ↦ fundamental_sequence_surjective (c i) (N.symm b i)
  have hΦ_ker : Φ.ker = ((toAlgHom ℤ_[p] ℚ_[p] Bmax).toLinearMap.compLeft ι).range := by
    ext y
    simp [Φ, P, u, range_comp, range_compLeft, ← forall_and, sub_eq_zero, funext_iff]
    refine forall_congr' fun i ↦ ⟨fun ⟨h_phi, x, hx⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · exact exists_padic_eq_of_frobEnd_fixed h_phi hx.symm
    · exact ⟨by simp [← hc], c, by simp [← hc, ← IsScalarTower.algebraMap_apply]⟩
  -- Modulo `P`, the map `w` remembers exactly the coordinates with a negative jump.
  let neg : Z × (ι → localFieldOf Γ) →ₗ[ℤ_[p]] Z × ({i // k i < 0} → localFieldOf Γ) :=
    id.prodMap (funLeft _ _ Subtype.val)
  have h_ker : (Z.subtype.prodMap (P.mkQ ∘ₗ w)).ker = neg.ker := by
    ext
    simpa [neg, P, w, coe_mem_hodgeFil_iff, funext_iff] using! fun _ ↦ hP (w _)
  have h_prod : Module.rank ℤ_[p] (Z.prod (P.mkQ ∘ₗ w).range) =
      Module.rank ℤ_[p] (Z × ({i // k i < 0} → localFieldOf Γ)) := by
    rw [← (neg.quotKerEquivOfSurjective _).rank_eq, ← h_ker, (quotKerEquivRange _).rank_eq,
      range_prodMap, Z.range_subtype]
    simp [neg, surjective_id, coe_prodMap, funLeft_surjective_of_injective]
  rw [rank_comap_eq_add, hΦ_range, inf_top_eq, hΦ_ker,
    rank_range_of_injective _ fun _ ↦ by simp [funext_iff], h_prod,
    rank_eq_of_surjective fst_surjective, ker_fst, rank_range_of_injective _ inr_injective]

/-- Bloch–Kato: for a potentially crystalline lattice `T` with Hodge–Tate jumps `J` (`hJ`: the jumps
with multiplicity of `T` over ℤ_p, `overZp ρ`, at the inclusion `ofId ℤ_[p] ℂ_[p]`), the crystalline
cocycles are finitely generated over ℤ_p of rank `d + n d⁻`. Here `d` is the rank of `T`, `n` is the
index of the image of `𝒥.toGp`, and `d⁻` is the number of negative jumps. -/
lemma crysCocycles.finrank_eq (h : IsPotentiallyCrystalline ρ) {J : Multiset ℤ}
    (hJ : HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) J) :
    Module.Finite ℤ_[p] (crysCocycles ρ) ∧
      finrank ℤ_[p] (crysCocycles ρ) = finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0) := by
  refine finite_and_finrank_eq_of_rank_eq ?_
  -- Hodge coordinates: `k` lists the jumps, `N` turns the action on `ι → BdR` into the plain Galois
  -- action (`hN`) and the vectors over `BdRPlus` into `P = ∏ hodgeFil (-k i)` (`hP`).
  let ι : Type := Fin (finrank ℤ_[p] T)
  let ε : Basis ι ℤ_[p] T := finBasis ℤ_[p] T
  obtain ⟨k, N, hk, hN, hP, -⟩ := h.exists_hodge_basis ε
  have hN_coord : ∀ (g : Γ) (y : ι → BdR) (i : ι),
      N (fun j : ι ↦ ∑ l : ι, algebraMap ℤ_[p] BdR (repMatrix ρ ε g j l) * toGp g • y l) i =
        toGp g • N y i := by
    simpa [coordAction, mulVec.eq_unfold, dotProduct, funext_iff] using hN
  let P : Submodule ℤ_[p] (ι → BdR) :=
    (N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] BdRPlus BdR).toLinearMap.compLeft ι).range
  -- `D` is the coboundary map on `ι → Bmax`, `u` reads a vector in Hodge coordinates, `w` includes
  -- the vectors over `K = localFieldOf Γ`, and `Φ y = (φ y - y, u y mod P)`. We compare `A`, the
  -- `y` with `D y` over `ℤ_[p]`, with `B`, the `y` with `φ y - y` invariant and `u y` over `K`
  -- modulo `P`. They have the same rank; rk A = rk Z_f + rk ker D and rk B = rk ker D + n d⁻ + d.
  let D : (ι → Bmax) →ₗ[ℤ_[p]] Γ → ι → Bmax := coboundaryMap (coordAction (B := Bmax) ρ ε)
  let u : (ι → Bmax) →ₗ[ℤ_[p]] ι → BdR :=
    N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] Bmax BdR).toLinearMap.compLeft ι
  let w : (ι → localFieldOf Γ) →ₗ[ℤ_[p]] ι → BdR :=
    ((toAlgHom _ _ BdR).comp ((localFieldOf Γ).val.restrictScalars ℤ_[p])).toLinearMap.compLeft ι
  let incl : (Γ → T) →ₗ[ℤ_[p]] Γ → ι → Bmax :=
    ((Algebra.linearMap ℤ_[p] Bmax).compLeft ι ∘ₗ ε.equivFun.toLinearMap).compLeft Γ
  let Φ : (ι → Bmax) →ₗ[ℤ_[p]] (ι → Bmax) × ((ι → BdR) ⧸ P) :=
    (actionRep ℤ_[p] (ι → Bmax) (.id FrobGal) ⟨.ofAdd 1, 1⟩ - 1).prod (P.mkQ ∘ₗ u)
  let A : Submodule ℤ_[p] (ι → Bmax) := incl.range.comap D
  let B : Submodule ℤ_[p] (ι → Bmax) := (D.ker.prod (P.mkQ ∘ₗ w).range).comap Φ
  have hu (y : ι → Bmax) (g : Γ) : u (D y g) = toGp g • u y - u y := by
    simp [D, u, LinearMap.compLeft, ← smul_algebraMap_eq_algebraMap_smul, hN_coord, comp_def,
      coordAction, mulVec.eq_unfold, dotProduct, ← IsScalarTower.algebraMap_apply, ← Pi.sub_def,
      funext_iff]
  -- A vector that is invariant modulo `∏ S i` lies over `K` modulo `∏ S i`.
  have h_fil (y : ι → Bmax) (S : ι → Submodule BdRPlus BdR)
      (hy : ∀ (g : Γ) (i : ι), u (D y g) i ∈ S i) :
      ∃ a : ι → localFieldOf Γ, ∀ i : ι, (u y - w a) i ∈ S i :=
    Classical.skolem.1 fun i ↦ BdR.exists_sub_mem_of_smul_sub_mem Γ (S i) fun g ↦ by
      simpa [hu] using hy g i
  -- `D` commutes with `φ`, so `φ y - y` is invariant iff `φ` fixes the entries of `D y`.
  have hφ (y : ι → Bmax) : frobEnd ∘ y - y ∈ D.ker ↔ (fun g ↦ frobEnd ∘ D y g) = D y := by
    -- In coordinates; `φ` fixes the entries of `repMatrix`, which lie in `ℤ_[p]`.
    simp [D, sub_eq_zero, frobEnd_algebraMap_padicInt, coordAction, funext_iff, mulVec.eq_unfold,
      dotProduct]
  have hAB : A ≤ B := by
    -- Entries in `ℤ_[p]` are fixed by `φ` and lie in `BdRPlus`, so `h_fil` applies to `y`.
    rintro y ⟨c, hc⟩
    have h_fixed : (fun g ↦ frobEnd ∘ D y g) = D y := by simp [← hc, incl, frobEnd, funext_iff]
    obtain ⟨a, ha⟩ := h_fil y _ fun g ↦ (hP _).1 ⟨fun i ↦ ε.repr (c g) i, by
      simp [← hc, incl, u, ← IsScalarTower.algebraMap_apply, funext_iff]⟩
    exact ⟨(hφ y).2 h_fixed, a, (eq_iff_sub_mem.2 ((hP _).2 ha)).symm⟩
  -- Conversely `B / A` is torsion, so `A` and `B` have the same rank.
  have h_tors (y : ι → Bmax) (hy : y ∈ B) : ∃ t ≠ (0 : ℤ_[p]), t • y ∈ A := by
    -- Write `u y = w a + N x` with `x` over `BdRPlus`. The entries of `D y` are fixed by `φ` and
    -- lie in `BdRPlus`, so they are `p`-adic numbers with bounded denominators.
    obtain ⟨hy_inv, a, ha⟩ := hy
    obtain ⟨x, hx⟩ := eq_iff_sub_mem.1 ha.symm
    have h_eq (g : Γ) : u (D y g) = N ((↑) ∘ coboundaryMap (coordAction ρ ε) x g) := by
      simpa [D, u, w, hN_coord, ← smul_algebraMap_eq_algebraMap_smul, LinearMap.compLeft,
        mem_localFieldOf.1, comp_def, coordAction, mulVec.eq_unfold, dotProduct,
        ← IsScalarTower.algebraMap_apply, ← Pi.sub_def, funext_iff, smul_sub] using
        (congrArg (fun b : ι → BdR ↦ toGp g • b - b) hx).symm
    have hD (g : Γ) (i : ι) : (D y g i : BdR) = coboundaryMap (coordAction ρ ε) x g i :=
      congrFun (N.injective (h_eq g)) i
    have h_fixed (g : Γ) (i : ι) : frobEnd (D y g i) = D y g i :=
      congrFun (congrFun ((hφ y).1 hy_inv) g) i
    obtain ⟨s, h_int⟩ := exists_padicInt_eq_pow_smul_of_frobEnd_eq h_fixed hD
    exact ⟨p ^ s, NeZero.ne _, by simpa [A, incl, range_compLeft, ↓map_smul] using h_int⟩
  -- `A` contains `D.ker`, and its image under `D` is `crysCocycles ρ` in coordinates.
  have h_rank_A : Module.rank ℤ_[p] A =
      Module.rank ℤ_[p] (crysCocycles ρ) + Module.rank ℤ_[p] D.ker := rank_comap_coboundary_eq ε
  -- `B` is a preimage under `Φ`, whose rank the fundamental exact sequence gives.
  have h_rank_B : Module.rank ℤ_[p] B = Module.rank ℤ_[p] D.ker +
      Module.rank ℤ_[p] ({i // k i < 0} → localFieldOf Γ) + Module.rank ℤ_[p] (ι → ℚ_[p]) :=
    rank_comap_frob_sub_prod_eq hP D.ker
  -- The invariants `D.ker` embed in the image of `w`; their rank is finite and cancels.
  have h_fin : Module.rank ℤ_[p] D.ker < Cardinal.aleph0 := by
    have h_le : D.ker.map u ≤ w.range := by
      rintro _ ⟨y, hy : D y = 0, rfl⟩
      obtain ⟨a, ha⟩ := h_fil y ⊥ (by simp [hy])
      exact ⟨a, funext fun i ↦ (sub_eq_zero.1 (ha i)).symm⟩
    grw [← rank_map_eq (f := u) fun _ ↦ by simp [u, funext_iff],
      (rank_mono h_le).trans (rank_range_le w), ← rank_right_eq _ ℚ_[p], rank_lt_aleph0]
  have hJ_eq : J = Finset.univ.val.map k := ext' fun u ↦ (hJ u).symm.trans (hk u)
  refine Cardinal.eq_of_add_eq_add_right ?_ h_fin
  rw [← h_rank_A, rank_eq_of_le_of_torsion hAB h_tors, h_rank_B]
  -- `localFieldOf Γ` has degree `n = toGp.range.index` over `ℚ_[p]`, and `d⁻` jumps are negative.
  simp [-Fin.univ_val_map, hJ_eq, ι, countP_map, ← rank_right_eq _ ℚ_[p], finrank_fixedFieldOf,
    ← finrank_eq_rank, Fintype.card_subtype, Module.finrank_pi_fintype]
  ring!

end New.Period

end BlochKato

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsLocalGalois end GRHReadable.New.IsLocalGalois
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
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

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

/-- The twisted dual L^∨(1) = Hom_O(L, O(1)) of a lattice L, with Γ acting on O(1) through the
cyclotomic character. -/
abbrev GalLattice.tateDual : GalLattice O Γ := mk (L.Carrier →ₗ[O] O) (L.ρ.linHom (actionRep O O χ))

section Projections

variable {F K U Y}

lemma InClass.isAdmissible (h : InClass F K U Y) : IsAdmissible Y.ρ (nearOne Γ ⊔ F) := h.left

/-- The jumps of a lattice in the class at the embedding `g` lie in `U g`. -/
lemma InClass.mem_of_jump_ne_zero (h : InClass F K U Y) ⦃g : O →ₐ[ℤ_[p]] ℂ_[p]⦄ ⦃u : ℤ⦄
    (hu : jump Y.ρ g u ≠ 0) : u ∈ U g := h.right.left g u hu

/-- If `K s Q` holds and `toGp s` is in inertia, then `Q` kills `s` on a lattice in the class. -/
lemma InClass.isKilledBy_of_isWeilPair (h : InClass F K U Y) ⦃s : Γ⦄ ⦃Q : O[X]⦄ (hK : K s Q)
    (hs : IsWeilPair (toGp s) 0) : IsKilledBy Y.ρ s 0 Q := h.right.right s Q hK hs

end Projections

/-- If the lattice `Y` lies in the class `InClass F K U`, then its representation `Y.ρ` is
potentially crystalline. Lying in the class means its periods are admissible, its Hodge–Tate jumps
lie in `U`, and it satisfies the killing condition `K`. -/
lemma InClass.isPotentiallyCrystalline (h : InClass F K U Y) : IsPotentiallyCrystalline Y.ρ :=
  h.isAdmissible.mono le_sup_left

/-- The tensor product Y ⊗_O L of two lattices, with the diagonal action of Γ. -/
abbrev GalLattice.tensor : GalLattice O Γ := mk (Y.Carrier ⊗[O] L.Carrier) (Y.ρ.tprod L.ρ)

/-- A pairing of Y and L modulo p^m, with m = `exponent`: an O-linear ψ = `integralForm` :
Y ⊗ L → O(1) with gψ − ψ = p^m c(g) for a crystalline cocycle c = `cocycle`, and a Z_p-linear
f = `toZp` : O → Z_p. -/
structure Pairing where
  /-- The exponent `m` of the modulus `p ^ m`. -/
  (exponent : ℕ)
  /-- An `O`-linear form `ψ : Y ⊗ L → O(1)`, an element of `Z = (Y.tensor L).tateDual`. -/
  integralForm : (Y.tensor L).tateDual.Carrier
  /-- A `ℤ_p`-linear map `f : O → ℤ_p`; the pairing is its composite with `ψ`, modulo `p ^ m`. -/
  (toZp : Dual ℤ_[p] O)
  /-- A crystalline cocycle `c` of `Z`; it defines an extension `Z ⊕ O` of `O` by `Z`. -/
  (cocycle : crysCocycles (tateDual (Y.tensor L)).ρ)
  /-- The coboundary of `ψ` is `p ^ m` times the cocycle. -/
  pow_smul_cocycle (g : Γ) :
    p ^ exponent • cocycle.val g = ρ (Y.tensor L).tateDual g integralForm - integralForm

variable {Y L} (P : Pairing Y L)

/-- The Z_p-bilinear pairing Y × L → Z_p/p^m sending (y, l) to f(ψ(y ⊗ l)) modulo p^m, for the
form ψ and the functional f: O → Z_p of P. -/
def Pairing.modPairing : Y.Carrier →ₗ[ℤ_[p]] L.Carrier →ₗ[ℤ_[p]] QuotSpan
  ((p : ℤ_[p]) ^ P.exponent) :=
  ((curry P.integralForm).restrictScalars₁₂ ℤ_[p] ℤ_[p]).compr₂
    (Qₗ := QuotSpan (p ^ P.exponent : ℤ_[p]))
      (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp)

/-- The cup product (g, h) ↦ b(a(g), g·c(h)) for b = `P.modPairing`, with Z/p^m(1) embedded in
Q̄_p^×, is the coboundary of a continuous cochain Γ → Q̄_p^×. -/
def Pairing.IsCupCoboundary [TopologicalSpace Γ] (a : Γ → Y.Carrier) (c : Γ → L.Carrier) : Prop :=
  (fun q : Γ × Γ ↦ zmodPowToUnits P.exponent (P.modPairing (a q.fst) (L.ρ q.fst (c q.snd)))) ∈
    B2 (unitsRep.comp toGp)

/-- The annihilator `L^{⊥𝒬}` of a class `𝒬` of lattices: the `O`-module of functions `c : Γ → L`
(not assumed to be cocycles) such that for every lattice `Y` in `𝒬`, every `m`, every pairing
`P : Y × L → ℤ/p^m(1)` (`New.Lift.Pairing`) and every crystalline cocycle `a` of `Y`
(`New.Period.crysCocycles`), the cup product of `a` and `c` under `P` is a coboundary
(`New.Lift.Pairing.IsCupCoboundary`). -/
def cupOrthogonal [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) :
    Submodule O (Γ → L.Carrier) where
  carrier := {c : Γ → L | ∀ (Y : GalLattice O Γ) (P : Pairing Y L), 𝒬 Y →
    ∀ a ∈ crysCocycles Y.ρ, P.IsCupCoboundary a c}
  add_mem' := by simp_all [← Pi.add_def, add_mem, Pairing.IsCupCoboundary]
  zero_mem' := by simp [← Pi.zero_def, Pairing.IsCupCoboundary]
  smul_mem' (o : O) c hc Y P hY a ha := by
    -- `integralForm` is a form on the tensor product over `O`, so the scalar moves from `c` to `a`
    simpa [Pairing.modPairing, Pairing.IsCupCoboundary] using hc Y P hY (o • a) (smul_mem _ o ha)

/-- The defect on the dual side: the length over `O`, not normalised, of the crystalline cocycles of
`L` modulo those in the annihilator `cupOrthogonal 𝒬 L` of the class `𝒬` under cup products. -/
def dualDefect [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) : ℕ∞ :=
  relLength (crysCocycles L.ρ) (cupOrthogonal 𝒬 L)

/-- The power `p ^ e` carries every crystalline cocycle of `L` into the annihilator
`cupOrthogonal 𝒬 L` of the class `𝒬` under cup products. -/
def HasCupExponent [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) (e : ℕ) :
    Prop := ∀ x : Γ → L, x ∈ crysCocycles L.ρ → (p : O) ^ e • x ∈ cupOrthogonal 𝒬 L

variable [Free ℤ_[p] O]

instance instFreePadicIntCarrier : Free ℤ_[p] L := .trans (S := O)

/-- The O-valued pairing ((λ, o), t) ↦ (p^m λ + oψ)(t) of the extension of O by (Y ⊗ L)^∨(1)
along the cocycle c of P with Y ⊗ L. -/
def Pairing.extensionForm : (Y.tensor L).tateDual.Carrier × O →ₗ[O] (Y.tensor L).tateDual.Carrier :=
  (p ^ P.exponent • LinearMap.id).coprod (.toSpanSingleton O (Y.tensor L).tateDual P.integralForm)

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

/-- Let `toGp` have open image and L be potentially crystalline. At each embedding γ, the
multiplicity of the jump u of the twisted dual L^∨(1) equals that of the jump −u − 1 of L. -/
lemma jump_tateDual (h : IsPotentiallyCrystalline L.ρ) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) :
    jump (tateDual L).ρ γ u = jump L.ρ γ (-u - 1) :=
  jump_eq_of_pairing h 1 1 (by simp [Units.smul_def])

variable [IsDomain O]

/-- Let `O` be a domain, finite over `ℤ_[p]`. Let `Y` lie in the class `InClass F K U` and `L` in
`InClass F K' U'`, with the same filter `F`. Such a class says that the periods fixed by almost all
elements of `Γ` (for `F` and 'near 1') span, that every Hodge–Tate jump at `g` lies in `U g`, and
that `K s Q` with `toGp s` in inertia forces `Q` to kill `s`. Then `Y ⊗ L` lies in the class with
filter `F`, allowed jumps `U g + U' g` at `g`, and the empty relation `⊥`, so no killing condition.

This is a form of the additivity of Hodge–Tate weights in tensor products: an inclusion of sets of
weights, without multiplicities. -/
lemma InClass.tensor (h : InClass F K U Y) (h' : InClass F K' U' L) :
    InClass F ⊥ (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image₂ (· + ·) (U' g)) (Y.tensor L) := by
  -- admissibility passes to `Y ⊗ L`, which the pure tensors span
  have h_adm : IsAdmissible (Y.tensor L).ρ (nearOne Γ ⊔ F) :=
    .of_bilinear ((mk O Y L).restrictScalars₁₂ ℤ_[p] ℤ_[p]) (fun _ _ _ ↦ rfl) h.isAdmissible
      h'.isAdmissible (mapOfCompatibleSMul_surjective O ℤ_[p] ℤ_[p] Y L)
  refine ⟨h_adm, fun g u hu ↦ ?_, nofun⟩
  -- If `P⁻¹`, `Q⁻¹` have Hodge–Tate rows for `Y`, `L` with jumps `k`, `l`, then their Kronecker
  -- product has Hodge–Tate rows for the tensor product with jumps `k a + l b`.
  obtain ⟨P, k, hPk, hk, -⟩ := h.isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) g
  obtain ⟨Q, l, hQl, hl, -⟩ := h'.isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) g
  have jumps : HasJumps (Y.tensor L).ρ g (Finset.univ.1.map (k · + l ·).uncurry) := by
    refine (hasJumps_of_rows ((finBasis O Y).tensorProduct (finBasis O L)) (kroneckerGL P⁻¹ Q⁻¹) _
      ?_).1
    filter_upwards [hPk, hQl] with x hPx hQx ⟨a, b⟩ ⟨a', b'⟩
    -- the row identity at `((a, b), (a', b'))` is the product of those for `P⁻¹` and for `Q⁻¹`
    simpa [Matrix.mul_apply, zpow_add, mul_smul, Finset.sum_mul_sum, Fintype.sum_prod_type,
      LinearMap.toMatrix_apply, mul_comm (_ : O), kroneckerGL, mul_mul_mul_comm] using
      congrArg₂ HMul.hMul (inv_mul_apply_of_isHodgeTateFrame hPx a a')
        (inv_mul_apply_of_isHodgeTateFrame hQx b b')
  -- so a jump is some `k a + l b`, where `k a` is a jump of `Y` and `l b` is a jump of `L`
  obtain ⟨a, b, rfl⟩ : ∃ a b, k a + l b = u := by simpa [jumps _] using hu
  exact Finset.mem_image₂_of_mem (h.mem_of_jump_ne_zero (by simp [hk _, -Fin.univ_val_map]))
    (h'.mem_of_jump_ne_zero (by simp [hl _, -Fin.univ_val_map]))

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

section CrystallineDuality

namespace New

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.LE _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period.crysCocycles _root_.NeZero _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Multiset _root_.Topology _root_.GRHReadable.Nat _root_.Nat _root_.Multiset.Nat _root_.Algebra _root_.LinearMap _root_.IsDiscreteValuationRing _root_.PadicInt _root_.MulAction _root_.Equiv _root_.DFunLike _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.New.Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

/-- The cup product `(g, h) ↦ b (g c(h)) (a g)` of maps `a : Γ → L` and `c : Γ → L'`, reduced
modulo `ℓᵐ` and embedded in `Q̄_ℓ^×` by `zmodPowToUnits m`. -/
noncomputable def Period.cupModPow (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (m : ℕ) (a : Γ → L) (c : Γ → L')
    (x : Γ × Γ) : DiscreteUnits (PadicAlgCl ℓ) :=
  zmodPowToUnits m
    (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b (L'.ρ x.fst (c x.snd)) (a x.fst)))

end New

end CrystallineDuality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-! ### Valuation, places and complex conjugation -/

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

/-! ### Characters that come from the norm-one torus -/

/-! ### Twists and Selmer modules -/

/-- Given a ring map e:O→O', a character ψ:G→O' and a matrix representation ρ over O, the
representation g ↦ ψ(g)·e(ρ(g)) over O'. -/
def twistRep (e : O →+* O') (ψ : G →* O') (ρ : G →* Matrix n n O) : G →* Matrix n n O' :=
  smulMonoidHom.comp (ψ.prod (e.mapMatrix.toMonoidHom.comp ρ))

end New

namespace New.OddPart

/-!
## Locally constant cocycles and the components for `Υ = cyc ^ e * ψ`

* `New.OddPart.inertiaOff N l T`: inertia over `ℚ(μ_N)` at the places above neither `l` nor a prime
  of `T`.
-/

section

variable {O : Type*} [CommRing O] {N : ℕ} (l e : ℕ) [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  (ψ : DirichletCharacter O N)

/-- The elements of Gal(Ω/ℚ(μ_N)) lying in the inertia group of some place above neither l nor
any prime of T. -/
def inertiaOff (N l : ℕ) [NeZero N] (T : Finset Nat.Primes) : Set Gal(Ω/ℚ) :=
  {g : Gal(Ω/ℚ) | ∃ A : ClosurePlace,
    (g ∈ cycloGalGroup N ∧ A.valuation l = 1 ∧ g ∈ inertiaGroup Gal(Ω/ℚ) A) ∧
    ∀ r ∈ T, ¬A.valuation (r : Ω) < 1}

end

/-!
## Places of ℚ̄ above a rational prime

Places are valuation subrings `B`, and `B.valuation q < 1` says that `B` lies above `q`.
-/

section LocalBasics

/-- Let `B` be a place of `Ω` above the prime `q`, that is, `q` is not a unit at `B`. Then `B` lies
over a finite place `v` of `ℚ` (`IsPlaceOver B v`) of norm `v.q = q`, and `q`, written
`DiscreteUnits.ofNeZero q _` in the additive group `Ωˣ`, has order one at `B`, for the order
`ordRat ℚ B` normalised on `ℚ`. -/
lemma exists_isPlaceOver_prime {q : ℕ} {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) :
    ∃ v : FinPlace ℚ,
      IsPlaceOver B v ∧ v.q = q ∧ ordRat ℚ B (DiscreteUnits.ofNeZero q NeZero.out) = 1 := by
  obtain ⟨v, ⟨hv_norm, -⟩, hv_unif, hv_over⟩ := exists_rat_place_of_prime (Fact.out : q.Prime)
  refine ⟨v, hv_over B hq_nonunit, hv_norm, ?_⟩
  -- On `ℚ` the order is minus the logarithm of the `v`-adic valuation, which is `exp (-1)` at `q`.
  have h_ofBase : DiscreteUnits.ofNeZero (q : Ω) NeZero.out =
      DiscreteUnits.ofBase Gal(Ω/ℚ) Ω (Additive.ofMul (Units.mk0 (q : ℚ) NeZero.out)) :=
    Additive.toMul.injective (Units.ext (by simp))
  rw [h_ofBase, (hv_over B hq_nonunit).ordRat_ofBase, Units.val_mk0, hv_unif, WithZero.log_exp]
  norm_num

/-- Let `B` be a place of `Ω` above the prime `q` (`q` is not a unit at `B`), and let
`q ≡ 1` mod `m`. Then the decomposition group of `B` in `Gal(Ω/ℚ)` fixes the `m`-th roots of unity:
it lies in `cycloGalGroup m`, the kernel of the cyclotomic character modulo `m`. -/
lemma decompGroup_le_cycloGalGroup {q m : ℕ} [NeZero m] {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) (hq_modEq : q ≡ 1 [MOD m]) :
    decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup m := by
  -- The decomposition group is generated topologically by inertia and a Frobenius; the open
  -- subgroup `cycloGalGroup m` contains both, since `m` is a unit at `B` and `q ≡ 1` mod `m`.
  obtain ⟨v, hB_over, rfl, -⟩ := exists_isPlaceOver_prime hq_nonunit
  have hm_unit : B.valuation (m : Ω) = 1 :=
    hq_modEq.coprime_of_modEq_one.valuation_eq_one hq_nonunit
  obtain ⟨frob, hfrob⟩ : ∃ frob : Gal(Ω/ℚ), IsFrob B v.q frob := hB_over.exists_isFrob Gal(Ω/ℚ)
  have h_inertia_le : inertiaGroup Gal(Ω/ℚ) B ≤ cycloGalGroup m :=
    fun σ hσ ↦ cyclotomicCharMod_eq_one_of_mem_inertiaGroup hσ hm_unit
  exact hB_over.decompGroup_le hfrob Fact.out h_inertia_le
    ((hfrob.mem_ker_cyclotomicCharMod_iff hm_unit).mpr hq_modEq)

end LocalBasics

end New.OddPart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Stickelberger
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A weak form of Stickelberger's theorem for Gauss sums, and a family of Jacobi-type quotients

Gauss sums over `𝔽_p` give a family of elements `J x` of `Ωˣ`, `Ω = ℚ̄`, indexed by torsion points
`x` of `ℚ/ℤ`, with a known Galois action and a distribution relation up to elements of finite order.

* `New.OddPart.floorDiff`, `New.OddPart.sum_floorDiff`: the integer `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋` and its
  distribution relation (Hermite's identity).
* `New.OddPart.exists_galUnitsRep_gaussSum_eq`, `New.OddPart.stickelberger`: Galois action on Gauss
  sums, and their orders at a place `B` above `p`.
* `New.OddPart.exists_isJacobiFamily`: the family `J`, built from the quotients
  `j t = g(χ) ^ c / g(χ ^ c)` as `j t / j (-t)`.

Notions from other files:
* `Ω` is `ℚ̄`, and `DiscreteUnits Ω` is `Ωˣ` written additively: a sum is a product, `c • u` is
  `u ^ c`. `galUnitsRep σ` is the action of `σ ∈ Gal(Ω/ℚ)` on it.
* `ClosurePlace`: a valuation subring `B` of `Ω`; it lies above `p` when `B.valuation p < 1`, and
  `centrePrime Ω B` is the prime ideal of `𝓞 Ω` that it defines; `principalUnits B` is the subgroup
  of `DiscreteUnits Ω` of the `u` with `B.valuation (u - 1) < 1`, that is `u ≡ 1` at `B`.
* `ordRat ℚ B u`: the order of `u` at `B`, normalised so that a prime `p` below `B` has order one.
* `cyclotomicCharMod Ω N σ`: the cyclotomic character of `σ` modulo `N`, the unit `a` with
  `σ ζ = ζ ^ a` for every `N`-th root of unity `ζ`.
* `New.QZ`: the group `ℚ/ℤ`; `New.QZ.fracRep x = ⟨x⟩` is the representative in `[0, 1)`, and
  `New.QZ.ofZMod r b = b / r`.

## Relation to the literature

Known result: Stickelberger's factorisation of Gauss sums and the Davenport–Hasse product relation.
Here only prime fields are treated, and characters are named by the valuation of their Gauss sum.
The product relation is proved for Jacobi-type quotients of Gauss sums and only up to a root of
unity. Source: L. Washington, Introduction to Cyclotomic Fields, 2nd ed. 1997, 6.2 and Thm 15.1; for
the product relation, H. Davenport, H. Hasse, J. reine angew. Math. 172 (1935).
-/

namespace New.OddPart

open _root_.Int _root_.GRHReadable.Finset _root_.Finset _root_.NumberField _root_.IntermediateField _root_.GRHReadable.AddChar _root_.AddChar _root_.MulChar _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.GRHReadable.New.QZ _root_.ZMod _root_.QuotientAddGroup _root_.HasEnoughRootsOfUnity _root_.NumberField.Embeddings _root_.NumberField.ComplexEmbedding _root_.ValuationSubring _root_.GRHReadable.New.Cohomology _root_.NeZero _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

variable {r m p : ℕ} [NeZero r] [hp : Fact p.Prime] {B : ClosurePlace}

/-- For `c : ℕ`, the integer `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩` is the representative of `x ∈ ℚ/ℤ`
in `[0, 1)`. -/
noncomputable def floorDiff (c : ℕ) (x : QZ) : ℤ := ⌊c * x.fracRep⌋ - ⌊c * (-x).fracRep⌋

/-- The distribution relation for `floorDiff m`, with `m` prime to `r`: its sum over the translates
of `x` by the points `v b / r`, for a unit `v` mod `r`, is its value at `r • x`. -/
lemma sum_floorDiff (h_cop : m.Coprime r) (x : QZ) {v : ZMod r} (hv : IsUnit v) :
    ∑ b : ZMod r, floorDiff m (x + ofZMod r (v * b)) = floorDiff m (r • x) := by
  -- Hermite's identity: the representatives of `x + v b / r` in `[0, 1)` are, after the
  -- permutation `b ↦ ⌊r x⌋ + v b` of `ZMod r`, the numbers `(b + fract (r x)) / r`.
  have sum_lift (x : QZ) (v : ZMod r) (hv : IsUnit v) :
      ∑ b : ZMod r, QZ.fracRep (x + ofZMod r (v * b)) =
        ∑ b : ZMod r, (b.val + fract (r * x.fracRep)) / r := by
    refine Fintype.sum_equiv (hv.unit.mulLeft.trans (.addLeft ⌊r * x.fracRep⌋)) _ _ fun b ↦
      .trans ?_ (floor_add_fract _)
    -- Without the `↓` flags, or without `-natCast_val`, `simp` stops with `ZMod.lift` unevaluated.
    simp [← ofZMod_apply, -natCast_val, ofZMod, ← map_zsmul, add_assoc, ← div_eq_mul_inv, sub_div,
      ↓floor_div_natCast, ↓floor_natCast_add, ↓floor_fract, ediv_eq_zero_of_lt, val_lt,
      ← fracRep_mk, add_div, ← self_sub_fract, NeZero.ne]
  -- In `ℚ`, `⌊m ⟨y⟩⌋ = m ⟨y⟩ - ⟨m y⟩`, so `floorDiff m y = m ⟨y⟩ - ⟨m y⟩ - m ⟨-y⟩ + ⟨-(m y)⟩`.
  have hm : IsUnit (m : ZMod r) := (isUnit_iff_coprime m r).mpr h_cop
  qify
  simp [floorDiff, map_nsmul, ← nsmul_eq_mul, ← fracRep_mk, add_div, sum_add_distrib,
    ← self_sub_fract] at sum_lift ⊢
  -- Apply `sum_lift` to the four sums, with the units `v`, `m * v`, `-v`, `-(m * v)`; the constant
  -- `∑ b, b / r` occurs with the coefficients `m - 1 - m + 1 = 0`.
  simp [sum_lift, hm, hv, smul_comm r, ← map_neg, ← neg_mul, add_comm, mul_div_cancel₀, ← mul_sum,
    NeZero.ne, ← map_nsmul, ← mul_assoc]
  ring

/-- Kronecker's theorem in `Ω = ℚ̄`: an element of `Ω` that lies in every valuation ring of `Ω` and
has absolute value one in every complex embedding is a root of unity. -/
lemma isOfFinOrder_of_norm_eq_one {x : Ω} (h_mem : ∀ A : ClosurePlace, x ∈ A)
    (h_norm : ∀ τ : Ω →+* ℂ, ‖τ x‖ = 1) : IsOfFinOrder x := by
  -- Apply Mathlib's Kronecker theorem to the generator of the number field `ℚ⟮x⟯`.
  -- The integral closure of `ℤ` is the intersection of the valuation subrings.
  have h_int : IsIntegral ℤ x :=
    (integralClosure ℤ Ω).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge (by simp [h_mem])
  have : NumberField ℚ⟮x⟯ := { to_finiteDimensional := adjoin.finiteDimensional h_int.tower_top }
  -- Every embedding of `ℚ⟮x⟯` into `ℂ` extends to `Ω`.
  have h_gen (φ : ℚ⟮x⟯ →+* ℂ) : ‖φ (AdjoinSimple.gen ℚ x)‖ = 1 := by
    rw [← lift_algebraMap_apply Ω φ]
    exact h_norm _
  obtain ⟨n, hn_pos, h_pow⟩ := pow_eq_one_of_norm_eq_one ℚ⟮x⟯ ℂ (coe_isIntegral_iff.mp h_int) h_gen
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, by simpa [Subtype.ext_iff] using h_pow⟩

/-! ### Gauss sums -/

/-- Let `B` be a place of `Ω` above the prime `p`. An algebraic integer `x` with `x ^ p = 1` is
congruent to `1` modulo the prime ideal `centrePrime Ω B` of `𝓞 Ω` that `B` defines. -/
lemma mk_centrePrime_eq_one_of_pow_eq_one (hB : B.valuation p < 1) {x : 𝓞 Ω} (hx : x ^ p = 1) :
    ↑x = (1 : 𝓞 Ω ⧸ centrePrime Ω B) := by
  -- Otherwise the residue of `x` is a primitive `p`-th root of unity in a domain where `p = 0`.
  by_contra h_ne
  have h_prim : IsPrimitiveRoot (x : 𝓞 Ω ⧸ centrePrime Ω B) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (congrArg _ hx) h_ne)
  exact h_prim.neZero'.out (mk_ker.ge (mem_centrePrime.mpr hB))

/-- A Gauss sum over `𝔽_p` of a multiplicative character `χ₀` and a primitive additive character
`ψ` divides `p` in `𝓞 Ω`. -/
lemma gaussSum_dvd_natCast_of_isPrimitive {ψ : AddChar (ZMod p) (𝓞 Ω)} (hψ : ψ.IsPrimitive)
    (χ₀ : MulChar (ZMod p) (𝓞 Ω)) :
    gaussSum χ₀ ψ ∣ p := by
  by_cases hχ₀ : χ₀ = 1
  · simp [hχ₀, gaussSum_one_left (show ψ ≠ 1 by simpa using hψ one_ne_zero)]
  · simpa using Dvd.intro _ (gaussSum_mul_gaussSum_eq_card hχ₀ hψ)

/-- Let `A` be a place of `Ω` not above `p`. A Gauss sum over `𝔽_p` of a multiplicative character
`χ₀` and a primitive additive character `ψ` has valuation one at `A`: it is integral and divides
`p`, which is a unit at `A`. -/
lemma valuation_gaussSum_eq_one_of_valuation_eq_one {A : ClosurePlace} (hA : A.valuation p = 1)
    {ψ : AddChar (ZMod p) (𝓞 Ω)} (hψ : ψ.IsPrimitive) (χ₀ : MulChar (ZMod p) (𝓞 Ω)) :
    A.valuation ((gaussSum χ₀ ψ : 𝓞 Ω) : Ω) = 1 := by
  have h_le : A.valuation ((gaussSum χ₀ ψ : 𝓞 Ω) : Ω) ≤ 1 :=
    A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (gaussSum χ₀ ψ)⟩
  refine h_le.eq_of_not_lt fun h_lt ↦ hA.not_lt ?_
  exact mem_centrePrime.mp (mem_of_dvd _ (gaussSum_dvd_natCast_of_isPrimitive hψ χ₀)
    (mem_centrePrime.mpr h_lt))

/-- An injective homomorphism `S : ℤ/r → ℚ/ℤ` maps the `m`-torsion onto the `m`-torsion, for
`m ∣ r`. -/
lemma exists_apply_eq_and_nsmul_eq_zero_of_injective {S : ZMod r →+ QZ} (hS : (⇑S).Injective)
    {x : QZ} (hx : m • x = 0) (h_dvd : m ∣ r) : ∃ t : ZMod r, S t = x ∧ m • t = 0 := by
  -- `S = ofZMod r ∘ f` with `f` injective, hence bijective; so `S` hits all the `r`-torsion.
  obtain ⟨f, rfl⟩ : ∃ f : ZMod r →+ ZMod r, (ofZMod r).comp f = S :=
    (bijective_ofZMod_comp (by simp [natCast_self])).surjective S
  obtain ⟨b, rfl⟩ : ∃ b : ZMod r, ofZMod r b = x :=
    exists_ofZMod (Submodule.torsionBy_le_torsionBy_of_dvd m r h_dvd hx)
  obtain ⟨t, rfl⟩ : ∃ t : ZMod r, f t = b :=
    (hS.of_comp (f := ofZMod r)).bijective_of_finite.surjective b
  exact ⟨t, rfl, hS (by rwa [map_nsmul, map_zero])⟩

/-- For a prime `p`, there are a primitive additive character `ψ` of `𝔽_p` and a primitive (so
injective) homomorphism `χ` from `ZMod (p - 1)` to the multiplicative characters of `𝔽_p`, both with
values in `𝓞 Ω`. -/
lemma exists_addChar_isPrimitive_and_mulChar_isPrimitive :
    ∃ (ψ : AddChar (ZMod p) (𝓞 Ω)) (χ : AddChar (ZMod p.pred) (MulChar (ZMod p) (𝓞 Ω))),
      ψ.IsPrimitive ∧ χ.IsPrimitive := by
  have hn_ne : NeZero p.pred := of_pos hp.out.pred_pos
  have root (m : ℕ) [NeZero m] : ∃ ζ : 𝓞 Ω, IsPrimitiveRoot ζ m :=
    ⟨_, (HasEnoughRootsOfUnity.exists_primitiveRoot Ω m).choose_spec.toInteger_isPrimitiveRoot⟩
  obtain ⟨ζp, hζp⟩ := root p
  obtain ⟨ζn, hζn⟩ := root p.pred
  -- `χ` sends `1` to a character `χ₀` of order `p - 1`, a generator of the dual of `𝔽_pˣ`.
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : MulChar (ZMod p) (𝓞 Ω), orderOf χ₀ = p.pred :=
    exists_mulChar_orderOf (ZMod p) (by simp) hζn
  exact ⟨_, _, zmodChar_primitive_of_primitive_root p hζp,
    zmodChar_primitive_of_primitive_root p.pred (IsPrimitiveRoot.iff_orderOf.mpr hχ₀)⟩

/-- Let `A` be a place of `Ω` above a prime `q`, let `ψ` be an additive character of `𝔽_p` and
`t ↦ χ t` a homomorphism from `ZMod n` to the multiplicative characters of `𝔽_p`. If `q • u = 0`,
the Gauss sums of `χ (w + u)` and of `χ w` with `ψ` are congruent modulo the prime ideal
`centrePrime Ω A`: the values of `χ u` on units are `q`-th roots of unity, so `≡ 1` at `A`. -/
lemma gaussSum_add_sub_gaussSum_mem_centrePrime_of_nsmul_eq_zero {n q : ℕ} [Fact q.Prime]
    {A : ClosurePlace} (hA : A.valuation q < 1) (ψ : AddChar (ZMod p) (𝓞 Ω))
    (χ : AddChar (ZMod n) (MulChar (ZMod p) (𝓞 Ω))) (w u : ZMod n) (hu : q • u = 0) :
    gaussSum (χ (w + u)) ψ - gaussSum (χ w) ψ ∈ centrePrime Ω A := by
  simp [gaussSum, mk_centrePrime_eq_one_of_pow_eq_one hA, hu, sum_eq_add_sum_units,
    map_add_eq_mul, ← Submodule.Quotient.mk_eq_zero, ← pow_apply_coe, ← map_nsmul_eq_pow]

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Kolyvagin.DerivativeCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kolyvagin's derivative cocycles from Gauss sums, for one set of primes

The main result, `New.OddPart.exists_isKolyvaginSystem`, constructs Kolyvagin's cocycles `κ S` with
values in `O/lⁿ` from the Jacobi-type quotients `J` of `New.OddPart.exists_isJacobiFamily`. One
takes `lⁿ`-th roots `y` of `J`, forms the roots of unity `γ y / (g γ g⁻¹) y`, applies the derivative
operators at the primes of `S` and sums against `aᵉ ψ(a)`. The local properties are read modulo a
place, where roots of unity of order prime to it stay distinct.

* `New.OddPart.IsKolyvaginSystem`: the properties of the cocycles `κ S`.
* `New.OddPart.exists_isKolyvaginSystem`: a Kolyvagin system exists.
* `New.OddPart.derivativeSum`: the derivative operators followed by the character sum.

Conventions: `Ω = ℚ̄` is an algebraic closure of `ℚ`, and its places are valuation subrings
(`ClosurePlace`); `DiscreteUnits Ω` is `Ω^×` written additively, so `n • u` is `uⁿ`, and
`galUnitsRep g` is the action of `g` on it; `New.QZ.ofZMod M a` is `a/M` in `ℚ/ℤ`;
`QuotSpan (l ^ n : O)` is `O/lⁿ`; `floorDiff c x` is `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩` is the
representative of `x` in `[0, 1)`.

Notions from other files:
* `New.OddPart.principalUnits B`: the units of `Ω` congruent to `1` modulo the maximal ideal of `B`,
  as an additive subgroup of `DiscreteUnits Ω`.
* `New.IsFrob B q σ`: `σ` stabilises `B`, and `σ x ≡ x ^ q` modulo the maximal ideal of `B` for
  every `x` in `B`; for `q = 1` this says that `σ` lies in the inertia group of `B`.
* `New.rootPowHom Ω m`: the map `ℤ/m → Ω^×`, `t ↦ ζᵗ`, for a fixed primitive `m`-th root of unity
  `ζ`; it is injective, and its image is the set of `m`-th roots of unity.
* `New.cyclotomicPowDirichlet l e ψ`: the character `cycᵉ ψ` of `Gal(ℚ̄/ℚ)` with values in `Oˣ`,
  where `cyc` is the `l`-adic cyclotomic character.

## Relation to the literature

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here the classes
carry a Tate twist and a Dirichlet character and are cocycles over the rationals that vanish at one
fixed element. Their ramification, the relation between Frobenius and inertia, and the link between
the bottom class and the Stickelberger element are also covered. Source: K. Rubin, Kolyvagin's
system of Gauss sums, Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324;
with a Tate twist: G. Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J.
Number Theory 58 (1996).
-/

namespace New.OddPart

open _root_.GRHReadable.New.QZ _root_.GRHReadable.Finset _root_.Finset _root_.MulAut _root_.GRHReadable.Function _root_.Function _root_.ZMod _root_.NeZero _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.Representation _root_.Multiplicative _root_.GRHReadable.New.Selmer

section

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u : DiscreteUnits Ω}
  {m a M N l n e : ℕ} [NeZero m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod (l ^ n)} {G G' : QZ → ZMod (l ^ n)}
  {γ : Gal(Ω/ℚ)} {q : Nat.Primes} {τ φ : Gal(Ω/ℚ)} {Y : ZMod q → DiscreteUnits Ω}
  {y : DiscreteUnits Ω} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

/-- If `B` lies above the prime `l` and `a` is prime to `l`, some element of the inertia group of
`B` in `Gal(Ω/ℚ)` has `l`-adic cyclotomic character `a`. -/
lemma exists_inertia_cyclotomicChar_eq (hB : B l < 1) (ha : l.Coprime a) :
    ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicChar Ω l γ).val = a := by
  -- `B` is pulled back from the integers of `ℚ̄_l` along an embedding `e`, and `res` restricts the
  -- local Galois group along `e`. It carries local inertia into inertia and keeps `cyclotomicChar`.
  obtain ⟨e, rfl⟩ := exists_comap_intQpBar_eq hB
  obtain ⟨res, h_res⟩ : ∃ res : Gp l →ₜ* Gal(Ω/ℚ), ∀ (g : Gp l) (x : Ω), e (res g • x) = g • e x :=
    exists_galois_restrict _ _ e fun g x ↦ by simp
  -- the local statement: `ℚ_l(μ_{l^∞})` is totally ramified
  have h_prime : ThePrime l := ThePrime.mk
  obtain ⟨g, hg_ine, hg_val⟩ := exists_inertia_cyclotomicGp_eq a ha
  exact ⟨res g, .map h_res hg_ine, by rwa [cyclotomicChar_eq_of_equivariant l (h_res g)]⟩

/-- Discrete logarithm: for a prime `q ≡ 1 mod k` there is a homomorphism `L` from `(ℤ/q)ˣ` to
`ℤ/k` (written multiplicatively) that sends some unit `g` to `1`, so `L` is onto. -/
lemma exists_monoidHom_units_zmod_eq_ofAdd_one {q : Nat.Primes} {k : ℕ} (hq : q ≡ 1 [MOD k]) :
    ∃ L : (ZMod q)ˣ →* Multiplicative (ZMod k), ∃ g : (ZMod q)ˣ, L g = ofAdd 1 := by
  obtain ⟨g, gen⟩ := (isCyclic_units_prime q.prop).exists_zpow_surjective
  have h_gen (x : (ZMod q)ˣ) : x ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.mpr (gen x)
  -- `1` has order `k` in `ℤ/k`, and `k` divides `q - 1`, the order of `g`.
  have h_order : orderOf (ofAdd (1 : ZMod k)) ∣ orderOf g := by
    simp [orderOf_eq_card_of_forall_mem_zpowers h_gen, Nat.totient_prime q.prop, hq.symm.dvd']
  exact ⟨monoidHomOfForallMemZpowers h_gen h_order, g,
    monoidHomOfForallMemZpowers_apply_gen h_gen h_order⟩

/-- Shifts do not matter. Let `Λ S d` be linear maps, for finite sets `S` of primes and shifts
`d`, such that adding a prime `q` to `S` first translates by `u/q` with weight `L q u - d q` and
sums over the units `u` mod `q` (`Λ_insert`), and `Λ S d G` reads only `G` and the shifts on `S`
when `S ⊆ I` (`Λ_congr`). If summing `F` over the translates by `b/r`, `r ∈ I ∖ S`, only changes
the shifts (`distr`), then for `S ⊆ I` the value `Λ S d F` does not depend on `d`. -/
lemma shift_indep_of_distribution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {Λ : Finset Nat.Primes → (Nat.Primes → R) → (QZ → R) →ₗ[R] V}
    {L : ∀ q : Nat.Primes, (ZMod q)ˣ → R} {I : Finset Nat.Primes} {F : QZ → R}
    (Λ_insert : ∀ {q : Nat.Primes} {S : Finset Nat.Primes}, q ∉ S →
      ∀ (d : Nat.Primes → R) (G : QZ → R),
      Λ (insert q S) d G = Λ S d fun x : QZ ↦ ∑ u : (ZMod q)ˣ, (L q u - d q) * G (x + ofZMod q u))
    (Λ_congr : ∀ {S : Finset Nat.Primes} {d f : Nat.Primes → R}, S ⊆ I → (∀ q ∈ S, f q = d q) →
      ∀ {G G' : QZ → R}, (∀ x : QZ, G x = G' x) → Λ S d G = Λ S f G')
    (distr : ∀ r ∈ I, ∀ S ⊆ I, r ∉ S → ∀ d : Nat.Primes → R, ∃ f : Nat.Primes → R,
      Λ S d (fun x : QZ ↦ ∑ b : ZMod r, F (x + ofZMod r b)) = Λ S f F)
    {S : Finset Nat.Primes} (hS : S ⊆ I) {d f : Nat.Primes → R} :
    Λ S d F = Λ S f F := by
  -- Changing `d` at one `r ∈ S` changes `Λ S d F` by a multiple of
  -- `Λ (S \ r) d (∑_b F (· + b/r) - F)`, which is zero by `distr` and induction on `S`.
  revert hS d f
  refine S.strongInductionOn fun S ih hS d f ↦ ?_
  -- `step T`: the shifts may be changed from `f` to `d` on `T ⊆ S`, one prime at a time.
  have step (T : Finset Nat.Primes) (hT : T ⊆ S) : Λ S (T.piecewise d f) F = Λ S f F := by
    induction T using Finset.induction with
    | empty => rfl
    | insert r T hrT ihT =>
      obtain ⟨hr, hT⟩ := insert_subset_iff.mp hT
      refine .trans ?_ (ihT hT)
      have erase_le : S.erase r ⊆ I := (erase_subset r S).trans hS
      have r_notMem : r ∉ S.erase r := notMem_erase r S
      -- The functions that `Λ (S.erase r)` is applied to on the two sides, and the difference
      -- `H - F` with `H = ∑_b F (· + b/r)`, which it kills.
      let G₁ : QZ → R := fun x : QZ ↦
        ∑ u : (ZMod r)ˣ, (L r u - (insert r T).piecewise d f r) * F (x + ofZMod r u)
      let G₂ : QZ → R := fun x : QZ ↦
        ∑ u : (ZMod r)ˣ, (L r u - T.piecewise d f r) * F (x + ofZMod r u)
      let H : QZ → R := fun x : QZ ↦ ∑ b : ZMod r, F (x + ofZMod r b)
      have vanish {d : Nat.Primes → R} : Λ (S.erase r) d H = Λ (S.erase r) d F := by
        obtain ⟨d', hd'⟩ := distr r (hS hr) (S.erase r) erase_le r_notMem d
        exact hd'.trans (ih (S.erase r) (erase_ssubset hr) erase_le)
      have h_shift (q : Nat.Primes) (hq : q ∈ S.erase r) :
          T.piecewise d f q = (insert r T).piecewise d f q := by
        simp [ne_of_mem_erase hq]
      have h_fun (x : QZ) : (G₁ + (d r - f r) • (H - F)) x = G₂ x := by
        simp [G₁, G₂, H, hrT, mul_sum, sum_eq_add_sum_units, ← add_mul, ← sum_add_distrib]
      rw [← insert_erase hr, Λ_insert r_notMem, Λ_insert r_notMem]
      calc Λ (S.erase r) ((insert r T).piecewise d f) G₁
          = Λ (S.erase r) ((insert r T).piecewise d f) (G₁ + (d r - f r) • (H - F)) := by
            simp [vanish]
        _ = Λ (S.erase r) (T.piecewise d f) G₂ := Λ_congr erase_le h_shift h_fun
  exact (Λ_congr hS (fun q hq ↦ by simp [hq]) fun x : QZ ↦ rfl).trans (step S le_rfl)

section Derivative

variable (ψ e L S d) in
/-- Kolyvagin's derivative followed by the character sum, with values in `O/lⁿ`
(`QuotSpan (l ^ n : O)`). For each `q ∈ S`, a function on `ℚ/ℤ` is translated by `u/q` with weight
`L q u - d q` and summed over the units `u` mod `q`; the values of the result at `a / N lⁿ` are
then summed against `aᵉ ψ(a)` over the units `a` mod `N lⁿ`. -/
noncomputable def derivativeSum : (QZ → ZMod (l ^ n)) →ₗ[ZMod (l ^ n)] QuotSpan (l ^ n : O) :=
  (∑ a : (ZMod (N * l ^ n))ˣ,
      LinearMap.smulRight
        ((a : ZMod (N * l ^ n)).val ^ e • LinearMap.proj (ofZMod (N * l ^ n) a))
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O))) ∘ₗ
    asAlgebraHom (ofDistribMulAction (ZMod (l ^ n)) (Multiplicative QZ)ᵈᵐᵃ (QZ → ZMod (l ^ n)))
      (∏ q ∈ S, ∑ u : (ZMod q)ˣ,
        MonoidAlgebra.single (DomMulAct.mk (ofAdd (ofZMod q u))) ((L q u).toAdd - d q))

omit [Algebra ℤ_[l] O] in
/-- With no primes, `derivativeSum` is the character sum: the value of `G` at `a / N lⁿ` is summed
against `aᵉ ψ(a)` over the units `a` mod `N lⁿ`. -/
lemma derivativeSum_empty :
    derivativeSum e ψ L ∅ d G = ∑ a : (ZMod (N * l ^ n))ˣ,
      (((a : ZMod (N * l ^ n)).val ^ e : ℕ) * G (ofZMod (N * l ^ n) a)) •
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O)) := by
  simp [derivativeSum]

omit [Algebra ℤ_[l] O] in
/-- Adding a prime `q` to `S` applies the derivative at `q` first. -/
lemma derivativeSum_insert {q : Nat.Primes} (hq : q ∉ S) :
    derivativeSum e ψ L (insert q S) d G =
      derivativeSum e ψ L S d fun x : QZ ↦
        ∑ u : (ZMod q)ˣ, ((L q u).toAdd - d q) * G (x + ofZMod q u) := by
  -- `MonoidAlgebra.single_sub` would split the weights before the sums are matched.
  simp [derivativeSum, hq, mul_comm _ (S.prod _), sum_fn, DomMulAct.smul_apply, add_comm,
    -MonoidAlgebra.single_sub]

end Derivative

section CommutatorLog

/-- Let `B` lie above the prime `q` and let `M` be a unit at `B`. For a unit `v` mod `q` there is
an element `τ` of the inertia group of `B` whose cyclotomic character mod `q M`, acting on `ℚ/ℤ`,
sends `x + v u / q` to `x + u / q` for every `x` in the `M`-torsion and every `u` mod `q`. -/
lemma exists_inertia_smul_add_ofZMod [NeZero M] {q : Nat.Primes} (hq : B.valuation (q : Ω) < 1)
    (hM : B.valuation M = 1) (v : (ZMod q)ˣ) :
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) B, ∀ x : QZ, M • x = 0 → ∀ u : ZMod q,
      (cyclotomicCharMod Ω (q * M) τ : ZMod (q * M)).val • (x + ofZMod q (v * u)) =
        x + ofZMod q u := by
  -- Take `τ` with `cyc_q τ = v⁻¹`; it fixes the `M`-th roots of unity, as `M` is a unit at `B`.
  obtain ⟨τ, hτ, cyc_τ⟩ := exists_inertia_cyclotomicChar_eq hq (val_coe_unit_coprime v⁻¹).symm
  refine ⟨τ, hτ, fun x hx u ↦ ?_⟩
  obtain ⟨b, rfl⟩ := exists_ofZMod hx
  -- The character of `τ` is `1` mod `M` and `v⁻¹` mod `q`.
  have cyc_M : (cyclotomicCharMod Ω M τ : ZMod M) = (1 : ℕ) := hτ.cyclotomicCharMod_eq hM
  have cyc_mod_q : (cyclotomicCharMod Ω q τ : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val :=
    cyclotomicCharMod_eq_of_dvd (dvd_pow_self (q : ℕ) one_ne_zero)
      ((pow_dvd_cyclotomicChar_sub_iff 1).mp (by simp only [cyc_τ, sub_self, dvd_zero]))
  -- Without `-inv_coe_unit` this `simp` call loops.
  simp [← map_nsmul, ← cyclotomicCharMod_eq_of_dvd _ zmod_eq_natCast_val, cyc_M, cyc_mod_q,
    -inv_coe_unit]

end CommutatorLog

end

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.IsPlaceOver end GRHReadable.New.IsPlaceOver
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reciprocity laws and Stickelberger and Kolyvagin bounds for odd-part cocycles

The file studies cocycles on `Gal(Ω/ℚ)`, with `Ω` an algebraic closure of ℚ. Here
`New.cyclotomicPowDirichlet l e ψ` is `cyc^e ψ` with `cyc` the `l`-adic cyclotomic character. The
module `New.OddPart.component l e ψ ν` consists of the cocycles for `(cyc^e ψ)⁻¹` with values in
`O / l^ν`, where `O` (`PadicIntegerRing O l`) is the integer ring of a finite extension of ℚ_l, that
satisfy three conditions. They are unramified off `l` over ℚ(μ_N), split at `l` over ℚ(μ_{N l^∞})
and zero at `New.cmConj`, a complex conjugation. Reciprocity laws at primes `q ≡ 1` relate the value
of one cocycle at a Frobenius element to the ramification of another. Using these laws and
Chebotarev's theorem, the file bounds these components in two ways. One bound is an annihilation
result analogous to Stickelberger's theorem. The other uses Kolyvagin's descent with the Euler
system of Gauss sums.

## Main definitions and results

* `New.OddPart.artin_reciprocity_of_mem_component`: Artin reciprocity over ℚ(μ_{N m}), where the
  prime q ≡ 1 splits completely, pairs a cocycle `x` with a number `y`; only the places above q
  contribute.
* `New.OddPart.reciprocity_mod_ell`: the same law modulo `l` for a cocycle κ for cyc^(e+1) ψ; if
  `2 (a ^ e - 1) x φ ≠ 0`, then κ vanishes on the inertia group of `B`.
* `New.OddPart.nsmul_component_eq_zero`: if `X` has the Stickelberger property
  (`New.OddPart.IsStickelbergerBound N e X`), `cyc^e ψ` is odd and `e ≠ 0`, then `4 X²` kills
  `New.OddPart.component l e ψ ν` (an analogue of Stickelberger's theorem).
* `New.OddPart.exists_detecting_points_component`: for large `l`, a cocycle in
  `New.OddPart.component l e ψ ν` is determined by its values at `v_l(X) + 1` elements (Kolyvagin's
  descent with the Euler system of Gauss sums).

Notions from other files:
* `New.cyclotomicPowDirichlet l e ψ`: the character `cyc^e ψ` of `Gal(Ω/ℚ)` with values in `Oˣ`; the
  Dirichlet character `ψ` is read through the action on the `N`-th roots of unity.
* `New.OddPart.vanishingCocycles χ M s`: the `O`-module of locally constant maps `x : Gal(Ω/ℚ) → M`
  with `x (g h) = x g + χ(g) x h` (cocycles for `χ`) that vanish on `s`.
* `New.IsFrob A q σ`: `σ` stabilises the place `A` and `σ • x ≡ x ^ q` modulo its maximal ideal for
  all `x ∈ A`.
* `New.ordRat K A`: the order `Ωˣ → ℚ` at the place `A`, normalised to be `1` on uniformisers of
  `K`. `New.cyclotomicCharMod Ω n` gives the action on the `n`-th roots of unity, in `(ℤ/n)ˣ`.

## Relation to the literature

Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted components.
Here the value is taken at a negative integer instead of at zero, and for an integer X whose
multiples (a^(e+1) − 1) X, for a ≡ 1 mod N, are congruent modulo each m prime to a to 2w times the
Stickelberger sum at level N m, and which for each prime ℓ is divisible by (a^e − 1)(a^(e+1) − 1)
for some such a prime to ℓ, 4X² kills the odd component at every prime. For large primes ℓ, at most
v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An analogue of
Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974); K. Rubin, Euler Systems,
2000, III.4, Thm 4.6.
-/

namespace New.OddPart

/-!
## Reciprocity laws for Galois cocycles and finiteness

Places are valuation subrings of `Ω`, and the group Ω^× is written additively. `New.cycloGalGroup N`
is the Galois group over ℚ(μ_N). The cocycles in `New.OddPart.component l e ψ ν` vanish at
`New.cmConj`. Over ℚ(μ_N) they also vanish on inertia at places prime to `l` and on
`New.Selmer.shaLocalSet` above `l`.
-/

section ReciprocityLaw

open _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZ _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.NeZero _root_.Fact _root_.Pointwise _root_.Submodule _root_.IsLocalRing _root_.GRHReadable.New.IsPlaceOver

variable {O M : Type}
  [CommRing O]
  {N l m e q ν : ℕ}
  [NeZero N]
  [NeZero m]
  [Fact l.Prime]
  [Fact q.Prime]
  [PadicIntegerRing O l]
  {ψ : DirichletCharacter O N}
  {g τ φ : Gal(Ω/ℚ)}
  {B : ClosurePlace}
  [AddCommGroup M]
  [Module O M]
  {χ : Gal(Ω/ℚ) →* Oˣ}
  {s : Set Gal(Ω/ℚ)}
  {z : Gal(Ω/ℚ) → M}

/-- A Frobenius element `σ` at the place `A` lies in the decomposition group of `A`. -/
lemma mem_decompGroup_of_isFrob {A : ClosurePlace} {q : ℕ} {σ : Gal(Ω/ℚ)}
    (hσ : IsFrob A q σ) : σ ∈ decompGroup Gal(Ω/ℚ) A :=
  hσ.1

/-- The inertia group of the place `A` lies in its decomposition group. -/
lemma mem_decompGroup_of_mem_inertiaGroup {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) : i ∈ decompGroup Gal(Ω/ℚ) A :=
  hi.1

/-- Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u ∈ (ℤ/N m)ˣ`, and let the
decomposition group of the place `B` fix them. If `w u` is a place of `ℚ(μ_{N m})` below
`(s u)⁻¹ • B` for each `u`, then the places `w u` are pairwise distinct. -/
lemma injective_of_forall_isPlaceOver_inv_smul {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    (dec_B : decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup (N * m))
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u)) :
    Function.Injective w := by
  -- If `w u = w t`, some `g` over ℚ(μ_{N m}) carries `(s t)⁻¹ • B` to `(s u)⁻¹ • B`. Then
  -- `s u * g * (s t)⁻¹` fixes `B`, so it fixes the roots of unity, and `u = t`.
  intro u t hut
  obtain ⟨g, hg⟩ : ∃ g : cycloGalGroup (N * m), (g : Gal(Ω/ℚ)) • (s t)⁻¹ • B = (s u)⁻¹ • B :=
    (hw t).exists_smul (cycloGalGroup (N * m)) (by simpa only [hut] using hw u)
  have h_dec : s u * g * (s t)⁻¹ ∈ decompGroup Gal(Ω/ℚ) B :=
    MulAction.mem_stabilizer_iff.2 (by simp [mul_smul, hg])
  simpa [mem_ker.1, mul_inv_eq_one, hs] using dec_B h_dec

/-- Let `v` be a place of `ℚ` such that every place of `Ω` at which `v.q` is not a unit lies over
`v`, and let `B` be such a place. Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u`,
and let `w u` be a place of `ℚ(μ_{N m})` below `(s u)⁻¹ • B`. Then every place `t` of `ℚ(μ_{N m})`
at which `v.q` is not a unit is one of the `w u`. -/
lemma mem_range_of_valuation_lt_one {v : FinPlace ℚ}
    (over_v : ∀ A : ClosurePlace, A.valuation (v.q : Ω) < 1 → IsPlaceOver A v)
    (hB : B.valuation (v.q : Ω) < 1) {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u))
    {t : FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (ht : (placeOver t).valuation (v.q : Ω) < 1) :
    t ∈ Set.range w := by
  -- Some `σ` carries a place above `t` to `B`. With `u` the action of `σ` on the roots of unity,
  -- `(s u)⁻¹ * σ` fixes them, so `(s u)⁻¹ • B` also lies above `t`, and `t = w u`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/ℚ), σ • placeOver t = B :=
    (over_v _ ht).exists_smul Gal(Ω/ℚ) (over_v B hB)
  let u : (ZMod (N * m))ˣ := cyclotomicCharMod Ω (N * m) σ
  let g : cycloGalGroup (N * m) := ⟨(s u)⁻¹ * σ, (eq_iff _).1 (hs u).symm⟩
  have h_over_g : IsPlaceOver (((s u)⁻¹ * σ : Gal(Ω/ℚ)) • placeOver t) t :=
    t.isPlaceOver_placeOver.smul g
  have h_over : IsPlaceOver ((s u)⁻¹ • B) t := by simpa [← hσ, smul_smul] using h_over_g
  exact ⟨u, (hw u).unique h_over⟩

/-- Let `z` be an element of `M`, let `b` be a basis of `O ∙ z` over `ZMod l`, and let `j ∈ ZMod l`.
Suppose that for every unit `u` modulo `N l` the vector with coordinates `m i u * j` in the basis
`b`, scaled by `u ^ e ψ(u)`, is `z`. Suppose also that each weighted sum `∑_u m i u u ^ e ψ(u)`
kills a nonzero `c`, and that the totient of `N l` is a unit of `O`. Then `z = 0`. -/
lemma eq_zero_of_forall_smul_equivFun_symm_eq {z : M} [Module (ZMod l) (O ∙ z)]
    (b : Module.Basis (Fin (Module.finrank (ZMod l) (O ∙ z))) (ZMod l) (O ∙ z))
    (m : Fin (Module.finrank (ZMod l) (O ∙ z)) → (ZMod (N * l))ˣ → ℤ) (j : ZMod l)
    (h_coords : ∀ u : (ZMod (N * l))ˣ,
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = z)
    {Y : Type} [AddCommGroup Y] [Module O Y] {c : Y} (hc : c ≠ 0)
    (h_kill : ∀ i : Fin (Module.finrank (ZMod l) (O ∙ z)),
      (∑ u : (ZMod (N * l))ˣ, m i u * (u.val.val ^ e * ψ u.val.val : O)) • c = 0)
    (h_totient : IsUnit ((N * l).totient : O)) :
    z = 0 := by
  -- The weighted sums kill `c ≠ 0`, so they lie in the maximal ideal. Summing `h_coords` over the
  -- units `u` gives `t • z = φ(N l) • z` for some `t` in the maximal ideal.
  obtain ⟨t, t_mem, ht⟩ : ∃ t ∈ maximalIdeal O,
      t • z = ∑ i, (∑ u, m i u * (u.val.val ^ e * ψ u.val.val)) • ((j • b i : O ∙ z) : M) :=
    mem_smul_span_singleton.1 <| sum_mem fun i _ ↦
      (maximalIdeal O).smul_mem_smul (fun h ↦ hc (h.smul_eq_zero.1 (h_kill i))) (j • b i).prop
  have unit : IsUnit (t - (N * l).totient) :=
    by_contra fun h ↦ (sub_mem_iff_right _ t_mem).1 h h_totient
  have sum_coords : ∑ u : (ZMod (N * l))ˣ,
      (((u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) : O ∙ z) : M) =
        ∑ u : (ZMod (N * l))ˣ, z :=
    sum_congr rfl fun u _ ↦ h_coords u
  rw [← unit.smul_eq_zero, sub_smul, sub_eq_zero, ht]
  simpa [smul_sum, sum_smul, sum_comm (γ := _ˣ), ← zsmul_eq_mul, Nat.cast_smul_eq_nsmul,
    smul_comm (_ : O)] using sum_coords

end ReciprocityLaw

/-!
## Stickelberger and Kolyvagin bounds for the components

The proofs of `New.OddPart.nsmul_component_eq_zero` and
`New.OddPart.exists_detecting_points_component` use Chebotarev's theorem
(`New.OddPart.exists_isFrob_notMem`) to find a Frobenius element at which a cocycle does not vanish.
They also use the reciprocity laws.
-/

section ComponentBound

open _root_.NeZero _root_.ZMod _root_.GRHReadable.New.Selmer _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.HasEnoughRootsOfUnity

variable {O : Type} [CommRing O]
  {N l e X ν : ℕ} [NeZero N] [L : Fact l.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N}

lemma exists_place_above (r : Primes) : ∃ A : ClosurePlace, A.valuation (r : Ω) < 1 :=
  have : Fact (r : ℕ).Prime := ⟨r.prop⟩
  ⟨_, valuation_comap_intQpBar_lt_one (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl r).toRingHom⟩

/-- The function `x` on the Galois group vanishes on the decomposition group of every place above
the prime `r`. -/
def IsTrivialAbove {M : Type} [Zero M] (x : Gal(Ω/ℚ) → M) (r : Primes) : Prop :=
  ∀ A : ClosurePlace, A.valuation (r : Ω) < 1 → ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0

omit [PadicIntegerRing O l] in
/-- The sum `∑ ⌊a x / (N lⁿ⁺¹)⌋ x ^ e ψ(x)` over `x < N lⁿ⁺¹` splits into its part over the units
modulo `N lⁿ⁺¹` and `l ^ e ψ(l)` times the same sum at level `N lⁿ`. -/
lemma sum_range_eq_sum_units_add (a n : ℕ) :
    ∑ x ∈ range (N * l ^ (n + 1)), (a * x / (N * l ^ (n + 1)) : ℕ) * (x ^ e * ψ x : O) =
      ∑ u : (ZMod (N * l ^ (n + 1)))ˣ,
          (a * ZMod.val u.val / (N * l ^ (n + 1)) : ℕ) *
            (ZMod.val u.val ^ e * ψ (ZMod.val u.val) : O) +
        l ^ e * ψ l * ∑ x ∈ range (N * l ^ n), (a * x / (N * l ^ n) : ℕ) * (x ^ e * ψ x : O) := by
  -- A number below `N lⁿ⁺¹` at which `ψ` is not zero is a unit or a multiple of `l`.
  have h_level : N * l ^ (n + 1) = l * (N * l ^ n) := by ring
  have h_lt (y : ℕ) : l * y < N * l ^ (n + 1) ↔ y < N * l ^ n := by simp [h_level, L.out.pos]
  have h_inj : Injective
      (Sum.elim (fun u : (ZMod (N * l ^ (n + 1)))ˣ ↦ u.val.val) fun y ↦ l * y) :=
    ((ZMod.val_injective _).comp Units.val_injective).sumElim (mul_right_injective₀ (NeZero.ne l))
      fun u y h_eq ↦ L.out.ne_one
        (eq_one_of_dvd_coprimes (val_coe_unit_coprime u) ⟨y, h_eq⟩ ⟨_, h_level⟩)
  rw [← sum_of_injOn (s := univ.disjSum (range (N * l ^ n))) _ h_inj.injOn ?_
    (fun x hx h_out ↦ ?_) fun _ _ ↦ rfl]
  · -- The term at `l y` is `l ^ e ψ(l)` times the term at `y` of level `N lⁿ`.
    have h_floor (y : ℕ) : a * (l * y) / (N * l ^ (n + 1)) = a * y / (N * l ^ n) := by
      rw [h_level, mul_left_comm, Nat.mul_div_mul_left _ _ L.out.pos]
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, h_floor, mul_sum, Nat.cast_mul, map_mul]
    exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)
  · -- Both kinds of numbers lie below `N lⁿ⁺¹`.
    simp [Set.MapsTo, val_lt, h_lt]
  · -- At the other numbers `ψ` is zero.
    suffices h_nonunit : ¬IsUnit (x : ZMod N) by simp [ψ.map_nonunit h_nonunit]
    refine fun h_unit ↦ h_out ?_
    by_cases h_dvd : l ∣ x
    · obtain ⟨y, rfl⟩ := h_dvd
      exact ⟨.inr y, by simpa [h_lt] using hx, rfl⟩
    · have h_cop : x.Coprime (N * l ^ (n + 1)) :=
        .mul_right ((isUnit_iff_coprime x N).1 h_unit) (L.out.coprime_pow_of_not_dvd h_dvd)
      exact ⟨.inl (unitOfCoprime x h_cop), by simpa [mod_eq_iff_lt, NeZero.ne] using hx⟩

lemma ne_zero_of_coprime {a : ℕ} (hla : l.Coprime a) : a ≠ 0 := by
  rintro rfl
  exact L.out.ne_one ((Nat.coprime_zero_right l).1 hla)

omit [NeZero N] in
lemma isUnit_natCast_of_not_dvd {k : ℕ} (hk : ¬l ∣ k) : IsUnit (k : O) := by
  have h_unit : IsUnit (k : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [natCast_eq_zero_iff] using hk)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

/-- For `l > N` the number `φ (N l) = φ(N) (l - 1)` is a unit of `O`: both factors lie strictly
between `0` and `l`. -/
lemma isUnit_totient_mul (hl : N < l) : IsUnit (φ (N * l) : O) := by
  have hl_one : 1 < l := L.out.one_lt
  rw [totient_mul (N.coprime_of_lt_prime (NeZero.ne N) hl L.out).symm, totient_prime L.out,
    Nat.cast_mul]
  exact (isUnit_natCast_of_not_dvd
      (not_dvd_of_pos_of_lt (NeZero.pos _) (N.totient_le.trans_lt hl))).mul
    (isUnit_natCast_of_not_dvd (not_dvd_of_pos_of_lt (by lia) (by lia)))

/-- For `l > N` some `a ≡ 1 mod N` prime to `l` (a primitive root modulo `l`) makes `a ^ k - 1` a
unit of `O` for all `0 < k < l - 1`. -/
lemma exists_modEq_one_forall_isUnit_pow_sub_one (hl : N < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      ∀ k : ℕ, 0 < k → k < l - 1 → IsUnit (a ^ k - 1 : O) := by
  obtain ⟨b, hb⟩ : ∃ b : ZMod l, IsPrimitiveRoot b (l - 1) :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod l) (l - 1)
  -- `a` is `b` modulo `l` and `1` modulo `N`.
  obtain ⟨a, hab, ha⟩ : {a : ℕ // a ≡ b.val [MOD l] ∧ a ≡ 1 [MOD N]} :=
    chineseRemainder (N.coprime_of_lt_prime (NeZero.ne N) hl L.out) b.val 1
  obtain rfl : (a : ZMod l) = b := by simpa [← natCast_eq_natCast_iff] using hab
  have hl_one : 1 < l := L.out.one_lt
  have hla : l.Coprime a := ((isUnit_iff_coprime a l).1 (hb.isUnit (by lia))).symm
  refine ⟨a, ha, hla, fun k hk hkl ↦ ?_⟩
  -- `a ^ k ≠ 1` modulo `l`, as `k` lies strictly between `0` and the order `l - 1` of `a`.
  have h_unit : IsUnit (a ^ k - 1 : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [sub_eq_zero] using hb.pow_ne_one_of_pos_of_lt hk.ne' hkl)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

lemma isUnit_two_of_two_lt (hl : 2 < l) : IsUnit (2 : O) := by
  exact_mod_cast isUnit_natCast_of_not_dvd (O := O) (not_dvd_of_pos_of_lt two_pos hl)

/-- For `e ≠ 0` and `l > N + e + 3`, the numbers `a ^ e - 1` and `a ^ (e + 1) - 1` are units of `O`
for some `a ≡ 1 mod N` prime to `l`. -/
lemma exists_modEq_one_coprime_isUnit_pow_sub_one (he_ne_zero : e ≠ 0) (hl : N + e + 3 < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      IsUnit (a ^ e - 1 : O) ∧ IsUnit (a ^ (e + 1) - 1 : O) := by
  obtain ⟨a, ha, hla, h_pow⟩ :=
    exists_modEq_one_forall_isUnit_pow_sub_one (O := O) (show N < l by lia)
  exact ⟨a, ha, hla, h_pow e (by lia) (by lia), h_pow (e + 1) e.succ_pos (by lia)⟩

omit [Fact l.Prime] in
/-- Let `i` lie in the inertia group of a place `A` above a prime `r ≡ 1 mod N l`. Then `i` fixes
the `N`-th roots of unity, and `A` is not above `l`. The last clause repeats `hi`, so that the
conclusion has the form of the membership condition of `inertiaOff`. -/
lemma mem_cycloGalGroup_and_valuation_eq_one {r : Primes} {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hr : r ≡ 1 [MOD N * l]) (hA : A.valuation (r : Ω) < 1) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) :
    i ∈ cycloGalGroup N ∧ A.valuation (l : Ω) = 1 ∧ i ∈ inertiaGroup Gal(Ω/ℚ) A :=
  ⟨decompGroup_le_cycloGalGroup hA hr.of_mul_right (mem_decompGroup_of_mem_inertiaGroup hi),
    hr.of_mul_left.coprime_of_modEq_one.valuation_eq_one hA, hi⟩

/-- Let `v_l(X) = X.factorization l`. If `l ^ (v_l(X) + 1)` divides `X ≠ 0` in `O`, then `l` is a
unit of `O`: it divides the part of `X` prime to `l`. -/
lemma isUnit_natCast_of_pow_factorization_succ_dvd (hX : X ≠ 0)
    (h_dvd : (l ^ (X.factorization l + 1) : O) ∣ X) :
    IsUnit (l : O) := by
  -- Write `X = l ^ v_l(X) * X'`; cancelling `l ^ v_l(X)` gives `l ∣ X'`, and `X'` is prime to `l`.
  nth_rw 2 [← X.ordProj_mul_ordCompl_eq_self l] at h_dvd
  have h_dvd_compl : (l : O) ∣ (ordCompl[l] X : ℕ) := by
    simpa [pow_succ, NeZero.ne, mul_dvd_mul_iff_left] using h_dvd
  exact (X.coprime_ordCompl L.out hX).cast.isUnit_of_dvd h_dvd_compl

end ComponentBound

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.OddSha
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Detecting unramified cocycles and a uniform bound for a model of the odd part of Ш

Let E be a number field inside ℚ(μ_N) and let l be a prime. Polynomially many elements of the
absolute Galois group of E detect the locally constant cocycles of a Tate twist that take values in
O / lⁿ and are unramified outside l. For a CM field E inside ℚ(μ_N), this gives one integer X of
explicit size whose valuation bounds the length of a module of odd cocycles at every prime l.

## Overview of this theory

For a CM field `E` inside `ℚ(μ_N)`, and `O` the integers of a finite extension of `ℚ_ℓ` with enough
roots of unity for the characters mod `N`, `New.Selmer.shaOdd` is a module of cocycles of `Gal(Ω/E)`
with values in `O/ℓⁿ(-e)`, modelled on the odd part of `Ш¹(E, O/ℓⁿ(-e))`; no comparison with `Ш¹` is
proved. For `e = 0` it consists of the everywhere unramified homomorphisms. Here `ℓ` is a prime and
`e, n ≥ 0`.

* `New.exists_length_shaOdd_le`: for each `t ≥ 0` there is an integer `X`, depending on `E`, `N` and
  `t`, with `0 < X ≤ 2^(4T²⁷) h_E`. Here `T = N + t + 3` and `h_E` is the class number of `E`. The
  length of `New.Selmer.shaOdd` over `O` is at most `v_O(X)` for all `ℓ`, `O`, `n` and all `e < t`.

No equality of characteristic ideals (the main conjecture of Mazur and Wiles) is proved.

Proof outline: 1. `Voronoi`: `New.OddPart.exists_isStickelbergerBound` gives, for `e ≥ 1`, an
integer `0 < X ≤ 2^((N+e+3)⁶)` satisfying `New.OddPart.IsStickelbergerBound N e X`. This is a
bounded divisibility of twisted Stickelberger sums.

2. `Stickelberger`: `New.OddPart.exists_isJacobiFamily` fixes a prime `p`, a place `B` above `p` and
   any `c ∈ ℕ`. It builds a map `J` from `ℚ/ℤ` to units, a variant of Jacobi sums. For `p ≡ 1 mod M`
   and `Mx = 0`, `J(x)` is a unit at places not above `p`. It has absolute value one in every
   complex embedding. Its order at `B` is `New.OddPart.floorDiff c x`. It also satisfies Galois and
   product relations.
3. `Kolyvagin.DerivativeCocycles`: `New.OddPart.exists_isKolyvaginSystem` builds
   `cyc^(e+1)ψ`-cocycles `κ_S : G_ℚ → O/ℓⁿ`. Here `cyc` is the `ℓ`-adic cyclotomic character and `ψ`
   a Dirichlet character mod `N`. The sets `S` range over subsets of a finite set `P` of primes
   `≡ 1 mod cNℓⁿ`, and `p ≡ 1 mod Nℓⁿ∏P`. For `q ∈ P ∖ S` and a place `A` above `q`, the value of
   `κ_S` at a Frobenius at `A` is a value of `κ_{S∪{q}}` on inertia at `A`.
4. `Kolyvagin.ReciprocityComponentBounds`: take `e ≥ 1` and `cycᵉψ` odd. Then `4X²` kills
   `New.OddPart.component`, a set of cocycles `G_ℚ → O/ℓ^ν` attached to `cycᵉψ`
   (`New.OddPart.nsmul_component_eq_zero`, an analogue of Stickelberger's theorem). If moreover
   `ℓ > N + e + 3`, there are `v_ℓ(X) + 1` elements of `G_ℚ` with the following property: a cocycle
   in the component vanishing at all of them is zero
   (`New.OddPart.exists_detecting_points_component`).
5. `OddSha`: for `e > 0`, the group is split by characters `ψ`, and step 4 gives an integer killing
   `New.Selmer.shaOdd`. A bounded number of suitable elements of `G_E` suffice to test whether a
   cocycle is zero. For small `ℓ` this uses ray classes, and for large `ℓ` it uses step 4. Together
   these bound the length. For `e = 0`, the class number `h_E` serves.

## Main definitions and results

* `New.OddPart.exists_detecting_points_cocycles`: the detecting set and the bound on its size.
* `New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound`: an integer that kills
  `New.Selmer.shaOdd` for e ≠ 0, at every prime l.
* `New.OddPart.length_shaOdd_le_of_le_sq`, `New.OddPart.length_shaOdd_le_of_sq_lt`: the bounds on
  the length for small and for large primes l.

Notions from other files:
* `Ω`: the fixed algebraic closure of ℚ; `Gal(Ω/E)` is its group of automorphisms
  over `E`, the absolute Galois group of `E`.
* `New.Selmer.tateTwist`: the rank-one representation O(−e), the character cyc^{−e} with values in
  O, as 1 × 1 matrices.
* `New.conjGal`: the endomorphism g ↦ c g c of Gal(Ω / E), where c is `New.cmConj`, the complex
  conjugation fixed in Gal(Ω / ℚ); a cocycle z is odd if z (c g c) = -z g.

## Relation to the literature

For large `l` a bound of this kind follows from the Iwasawa main conjecture of Mazur and Wiles; only
an upper bound for the length at finite level, by an integer of explicit size, is proved here. One
non-zero integer serves at all primes, 2 included; small primes are handled by a crude count of
generators of the ray class group. Source: B. Mazur, A. Wiles, Class fields of abelian extensions of
Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2.
-/

/-! ## Few Galois elements detecting unramified cocycles -/

section DetectingPoints

open _root_.GRHReadable.New _root_.NumberField _root_.IsCyclotomicExtension.Rat _root_.GRHReadable.New.Selmer _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.NeZero _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Function _root_.Function _root_.IsDedekindDomain.HeightOneSpectrum

/-- A number field `K` has at most `[K : ℚ]` places above a prime `l`. -/
lemma New.ncard_placesDividing_le_finrank (K : Type) [Field K] [EmbeddedNumberField K] (l : ℕ)
    [ThePrime l] : (placesDividing K l).ncard ≤ Module.finrank ℚ K := by
  have hl : span {(l : ℤ)} ≠ ⊥ := by simp [NeZero.ne l]
  grw [← ncard_primesOver_le_finrank (span {(l : ℤ)})]
  refine (Set.ncard_congr' (.trans (.subtypeEquivRight fun P ↦ ?_) (equivPrimesOver _ hl))).le
  simp [placesDividing, map_span]

/-- For `K = ℚ(μ_M)`, the class number times the index of the ideles that are `M`-th powers above
the prime `l` is at most `2 ^ (M³ + 5 M² + M)`. -/
lemma New.OddPart.classNumber_mul_index_idelesPowAt_le (M l : ℕ) [NeZero M] [ThePrime l] :
    classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index ≤
      2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by
  -- With `d = [K : ℚ] ≤ M`, `|disc K| ≤ M ^ d` and `M ≤ 2 ^ M`, the bounds `classNumber_le` and
  -- `index_idelesPowAt_ne_zero_and_le` become powers of `2`.
  set K : IntermediateField ℚ Ω := cycloField M
  have hM_le : M ≤ 2 ^ M := M.lt_two_pow_self.le
  have h_one : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have h_deg : Module.finrank ℚ K ≤ M := by grw [finrank M, totient_le]
  have h_discr : (discr K).natAbs ≤ (2 ^ M) ^ M := by
    grw [natAbs_discr M, Nat.div_le_self, ← finrank M K]
    exact (Nat.pow_le_pow_left hM_le _).trans (Nat.pow_le_pow_right h_one h_deg)
  have h_class : classNumber K ≤ (2 ^ M * (2 ^ M) ^ M) ^ (M + 1) := by
    grw [classNumber_le K, h_discr, pow_le_pow_right₀ one_le_two h_deg]
    exact Nat.pow_le_pow_right (by positivity) (Nat.succ_le_succ h_deg)
  have h_index : (idelesPowAt (placesDividing K l) M).index ≤ (2 ^ M) ^ (2 * M + M) := by
    refine (index_idelesPowAt_ne_zero_and_le M (placesDividing K l)).right.trans
      ((Nat.pow_le_pow_left hM_le _).trans (Nat.pow_le_pow_right h_one ?_))
    linarith [ncard_placesDividing_le_finrank K l, h_deg]
  calc classNumber K * (idelesPowAt (placesDividing K l) M).index
      ≤ (2 ^ M * (2 ^ M) ^ M) ^ (M + 1) * (2 ^ M) ^ (2 * M + M) := Nat.mul_le_mul h_class h_index
    _ = 2 ^ (M ^ 3 + 5 * M ^ 2 + M) := by ring

/-- The count of detecting points: let `M = N l²` with `2 < M`, `N ≤ y` and `l ≤ y ^ 2`. If
`c ≤ M ^ 3 + 5 M ^ 2 + M`, then `φ(M) + c ≤ y ^ 20`. -/
lemma totient_add_le_pow_twenty {N l y c : ℕ} (hNy : N ≤ y) (hly : l ≤ y ^ 2)
    (hM_gt : 2 < N * l ^ 2) (hc : c ≤ (N * l ^ 2) ^ 3 + 5 * (N * l ^ 2) ^ 2 + N * l ^ 2) :
    φ (N * l ^ 2) + c ≤ y ^ 20 := by
  set M : ℕ := N * l ^ 2 with hM
  have hMy : M ≤ y ^ 5 := by grw [hM, hNy, hly, ← pow_mul, ← _root_.pow_succ']
  calc φ M + c ≤ M + (M ^ 3 + 5 * M ^ 2 + M) := Nat.add_le_add (totient_le M) hc
    -- `M³ + 5 M² + 2 M ≤ M⁴` for `M ≥ 3`
    _ ≤ M ^ 4 := by nlinarith [(M ^ 3).zero_le, (M ^ 2).zero_le]
    _ ≤ (y ^ 5) ^ 4 := Nat.pow_le_pow_left hMy 4
    _ = y ^ 20 := by ring

/-- Let `K = ℚ(μ_M)` and `l` a prime. A finite family of integers `m i ≥ 2` whose product divides
the class number of `K` times the index of the ideles that are `M`-th powers above `l` has at
most `M ^ 3 + 5 M ^ 2 + M` members, since `2 ^ card ι ≤ ∏ m i`. -/
lemma card_le_of_prod_dvd_classNumber_mul_index {M l : ℕ} [NeZero M] [ThePrime l]
    {ι : Type} [Fintype ι] {m : ι → ℕ} (hm : ∀ i : ι, 2 ≤ m i)
    (h_dvd : ∏ i : ι, m i ∣
      classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index) :
    Fintype.card ι ≤ M ^ 3 + 5 * M ^ 2 + M := by
  refine (Nat.pow_le_pow_iff_right one_lt_two).mp ?_
  calc 2 ^ Fintype.card ι ≤ ∏ i, m i := Finset.pow_card_le_prod Finset.univ m 2 fun i _ ↦ hm i
    _ ≤ classNumber (cycloField M) * (idelesPowAt (placesDividing (cycloField M) l) M).index :=
      Nat.le_of_dvd (Nat.mul_pos (classNumber_pos _)
        (index_idelesPowAt_ne_zero_and_le M _).left.bot_lt) h_dvd
    _ ≤ 2 ^ (M ^ 3 + 5 * M ^ 2 + M) := OddPart.classNumber_mul_index_idelesPowAt_le M l

/-- If a place `v` of an intermediate field `K` of `Ω/ℚ` is prime to `l`, then so is some place of
`E` lying under the chosen valuation subring `placeOver v` of `Ω`. -/
lemma exists_notMem_placesDividing_isPlaceOver (E : Type) [Field E]
    [EmbeddedNumberField E] {l : ℕ} [ThePrime l] {K : IntermediateField ℚ Ω} [NumberField K]
    {v : FinPlace K} (hv : v ∉ placesDividing K l) :
    ∃ w : FinPlace E, w ∉ placesDividing E l ∧ IsPlaceOver (placeOver v) w := by
  have hv_over : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  obtain ⟨w, hw, -⟩ := (hv_over.isPlaceOver_below (K := ℚ)).exists_above (L := E)
  exact ⟨w, fun h_mem ↦ hv
    (hv_over.valuation_natCast_lt_one_iff.mp (hw.valuation_natCast_lt_one_iff.mpr h_mem)), hw⟩

end DetectingPoints

/-!
## A uniform explicit bound on a model of the odd part of Ш for CM subfields of ℚ(μ_N)

For e = 0 the class number serves. For e > 0 a cocycle is split into components over ℚ by characters
mod N. The odd components are killed by an integer of Stickelberger type, and few points detect the
cocycle.

Conventions: `New.Selmer.shaOdd` is the module of locally constant cocycles that are unramified
outside l, vanish on `New.Selmer.shaLocalSet` above l and, for e ≠ 0, are odd.
`New.cyclotomicPowDirichlet l e ψ` is the character cyc ^ e · ψ of Gal(Ω / ℚ).
`New.OddPart.component` is the module of cocycles for its inverse with the matching local
conditions.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

/-- The submonoid of ℤ × Γ consisting of the elements (0,g) with g in the subgroup Γ' of the
Kummer chart. -/
def galMonoid : Submonoid (FrobGroup Γ) := MonoidHom.mrange (inr.comp k.subgroup.subtype)

/-- The element δ = zτ of A_inf, where z is the coordinate of the Kummer chart. -/
def zTau : Ainf := tau * k.z

/-- The image in W(C^♭) of δ = zτ, as a unit; it is invertible because p divides neither z nor τ
in A_inf. -/
def zTauUnit : WittCFlatˣ :=
  (isUnit_algebraMap_wittCFlat_of_not_p_dvd
    (Ainf.prime_p.not_dvd_mul not_p_dvd_tau k.not_p_dvd_z)).unit

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.SpecialLinearGroup _root_.Matrix.SpecialLinearGroup

namespace New.Patching

section FiniteField

variable (F : Type) [Field F] (N : ℕ) [NeZero N]

variable {F N}

/-- A matrix stabilises the line of the first basis vector if and only if its first column
vanishes below the first entry. -/
lemma mem_residueLineStabilizer {g : GL (Fin N) F} :
    g ∈ residueLineStabilizer F N ↔ ∀ i ≠ 0, g i 0 = 0 := by
  change (∀ i j : Fin N, min 1 j.val < min 1 i.val → g i j = 0) ↔ ∀ i ≠ 0, g i 0 = 0
  refine ⟨fun hg i hi ↦ hg i 0 (by grind), fun hg i j hij ↦ ?_⟩
  obtain ⟨rfl, hi⟩ : j = 0 ∧ i ≠ 0 := by grind
  exact hg i hi

/-- If `p` stabilises the line of the first basis vector, then the first column of `h p` is the
first column of `h` times the first entry of `p`. -/
lemma mul_apply_zero_of_mem_residueLineStabilizer (h : GL (Fin N) F) {p : GL (Fin N) F}
    (hp : p ∈ residueLineStabilizer F N) (i : Fin N) : (h * p) i 0 = h i 0 * p 0 0 :=
  calc (h * p) i 0 = ∑ j : Fin N, h i j * p j 0 := Matrix.mul_apply
    _ = h i 0 * p 0 0 := Fintype.sum_eq_single 0 fun j hj ↦ by
        rw [mem_residueLineStabilizer.1 hp j hj, mul_zero]

/-- The first entry `g ↦ g 0 0`, a character of the stabiliser of the line of the first basis
vector: the scalar by which `g` acts on that line. -/
noncomputable def firstEntry : residueLineStabilizer F N →* Fˣ :=
  MonoidHom.toHomUnits
    { toFun g := (g : GL (Fin N) F) 0 0
      map_one' := by simp
      map_mul' g h := mul_apply_zero_of_mem_residueLineStabilizer (g : GL (Fin N) F) h.property 0 }

end FiniteField

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

/-- The reduction of `g ∈ GL_N(O_w)` stabilises the line of the first basis vector if and only if
`g` lies in the parahoric subgroup with blocks of sizes `1` and `N - 1`. -/
lemma reduceGL_mem_residueLineStabilizer_iff {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w} :
    reduceGL g ∈ residueLineStabilizer (ResField w) N ↔
      (g : GL (Fin N) (LocField w)) ∈ blockParahoric (min 1) := by
  unfold residueLineStabilizer blockParahoric
  exact reduceGL_mem_iff_mem_residuePreimage

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/
end GRHReadable
end


