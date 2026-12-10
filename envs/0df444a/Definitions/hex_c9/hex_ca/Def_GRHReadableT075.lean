-- Prove2me | Definitions.hex_c9.hex_ca.Def_GRHReadableT075
-- name    : GRHReadableT075
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:23:30.990716+00:00
-- url     : https://prove2.me/theorems/c9ca7082-d1cf-5a1e-83e3-4f38b99317fd
-- title:
--   Definitions bundle GRHReadableT075 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 53 declarations of that development: 28 definitions, 6 inductive types or structures, 2 instances and 17 theorems. The definitions and types are `GRHReadable.New.IsKummerMap`, `GRHReadable.New.IsLargeLevel.SplitPlaces`, `GRHReadable.New.IsPlaceOver.IsTameUnit`, `GRHReadable.New.IsPlaceOver.tameGenerator`, `GRHReadable.New.Lift.smallPart`, `GRHReadable.New.OddPart.IsUnramifiedTorsionHom`, `GRHReadable.New.Patching.IsReductionMod`, `GRHReadable.New.Patching.commutingProd`, `GRHReadable.New.Patching.cosetComponent`, `GRHReadable.New.Patching.cosetDerivative`, `GRHReadable.New.Patching.cosetNorm`, `GRHReadable.New.Patching.cosetNormInv`, `GRHReadable.New.Patching.familyCoeff`, `GRHReadable.New.Patching.residueUnit`, `GRHReadable.New.Patching.weightedSum`, `GRHReadable.New.RealPlace.HasDerivWords`, `GRHReadable.New.RealPlace.IsBoundedInCell`, `GRHReadable.New.RealPlace.IsTube`, `GRHReadable.New.RealPlace.convolutionWeight`, `GRHReadable.New.RealPlace.eichlerMatrix`, `GRHReadable.New.RealPlace.fixerHaar`, `GRHReadable.New.RealPlace.gramSection`, `GRHReadable.New.RealPlace.gramSectionMeasure`, `GRHReadable.New.RealPlace.homogeneousBall`, `GRHReadable.New.RealPlace.sectionFrame`, `GRHReadable.New.RealPlace.sectionMatrix`, `GRHReadable.New.Shape.ConvolutionDerivIndex`, `GRHReadable.New.Shape.EntryIndex`, `GRHReadable.New.Shape.FrameCoord`, `GRHReadable.New.Shape.fixerBall`, `GRHReadable.New.Shape.fixerMeasure`, `GRHReadable.New.Shape.freeCols`, `GRHReadable.New.ThetaObject.IsTangentLog`, `GRHReadable.New.ThetaObject.IsTangentLogAt`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.SemilocalProducts`, `Lib.Adelic.TraceFormula.Stretch`, `Lib.ClassField.Global.ExistenceTheorem`, `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity`, `Lib.ClassField.Local.ArtinMap`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.DiscreteSeries.Bessel.FrameFibre`, `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure`, `Lib.General.Geometry.GaloisCovers`, `Lib.PadicHodge.ArtinSchreierSequence`, `Lib.PadicHodge.Crystalline.FixedRatios`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.Shimura.ThetaModuli.ThetaFamilyRigidity`, `New.Congruences.FirstOrder.OnePrime`, `New.Spanning.Bessel.GramSection`, `New.Spanning.Bessel.MeanValue`, `New.Spanning.Bessel.SobolevBound`.
--
--   **Imports.** It imports the bundles `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048`, `GRHReadableT049`, `GRHReadableT051`, `GRHReadableT053`, `GRHReadableT055`, `GRHReadableT058` and `GRHReadableT059` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT089` and `GRHReadableT090`; the statements `GRHReadable.New.IsLargeLevel.SplitPlaces.mem_and_conj_mem` and `GRHReadable.New.RealPlace.lintegral_lintegral_gramSection_le`; the proofs of `GRHReadable.New.Filling.exists_isFillingData` and `GRHReadable.New.IsLargeLevel.SplitPlaces.mem_and_conj_mem`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049
import Definitions.hex_c4.hex_46.Def_GRHReadableT051
import Definitions.hex_15.hex_35.Def_GRHReadableT053
import Definitions.hex_79.hex_da.Def_GRHReadableT055
import Definitions.hex_1b.hex_a9.Def_GRHReadableT058
import Definitions.hex_1a.hex_fd.Def_GRHReadableT059

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.SemilocalProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of completions at finite sets of places and approximation of adeles by elements of E

Let `S` be a finite set of finite places of the number field `E`. The ring `New.LocProd S` is the
product of the completions `E_w` for `w ∈ S`, and `O` is the product of their rings of integers. The
file relates `New.LocProd S` to the finite adeles through the projection `New.evalPlaces S` and the
extension by zero `New.adeleOfLocal S`. It computes the projection of Haar measure and the
generalized index of an element of `New.LocProd S`, and it bounds the zeta function of `O`. For a CM
field `E` and `S` stable under conjugation it defines the involution of `New.LocProd S`.

## Main definitions and results

* `New.exists_principal_near_of_mem_differentIdeal`: approximation of an adele by an element of `E`.
* `New.integralOff`, `New.locProd_O_eq_map_evalPlaces`, `New.map_evalPlaces_restrict_volume`: the
  adeles integral off `S`, and the effect of the projection `New.evalPlaces S` on the integral
  adeles `New.Ô E` and on Haar measure.
* `New.idealZeta_locProd_le`, `New.genIndex_eq_inv_prod_norm`, `New.sqrt_genIndex_le_prod_norm`: the
  zeta function of `O` and the generalized index.

Notions from other files:
* `𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of those integral at every place.
* `New.LocField w`, `New.LocInt w`: the completion `E_w` at the finite place `w` and its integers.
* `New.genIndex a`: the inverse of the factor by which the unit `a` scales Haar measure, and `0` if
  `a` is not a unit.
* `Φ w`: the chosen complex embedding of `E` at the infinite place `w`, given by
  `New.PlaceEmbedding E`, which is part of `New.CMType E`.
* `New.HasPrimitiveRoot5040 E`: the CM field `E` contains a primitive `5040`-th root of unity.

## Relation to the literature

Known; see `Lib.Adelic.Adeles.Basic` for sources.
-/

noncomputable section

/-!
## Effective approximation of adeles by elements of E

`New.exists_principal_near_of_mem_differentIdeal`: every adele of the CM field `E` differs from an
element of `E` by an adele that is integral at the finite places and of explicitly bounded size at
the infinite ones. The bound comes from the covering radius of the dual of the lattice `𝓞 E`.
-/

namespace New

/-!
## Projection to finitely many places and extension by zero

For a finite set `P` of finite places, `New.evalPlaces P` sends a finite adele to its components in
the product `New.LocProd P` of the completions at `P`, and `New.adeleOfLocal P` extends such
components by zero. Both are continuous, `evalPlaces P ∘ adeleOfLocal P` is the identity
(`New.evalPlaces_adeleOfLocal`), and `adeleOfLocal P ∘ evalPlaces P` is multiplication by the
idempotent `New.idem P` (`New.adeleOfLocal_evalPlaces`).
-/

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `New.HasPrimitiveRoot5040 E`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open _root_.GRHReadable.New.Filling _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.Pi _root_.MeasureTheory.Pi _root_.Pointwise _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-! ### Zeta function and measure -/

/-! ### The generalized index and the product formula -/

/-! ### The involution -/

variable [IsCMField E] [S.StarStable]

instance instContinuousStarLocProd : ContinuousStar (LocProd S) where
  continuous_star := continuous_pi fun w ↦ (continuous_locMap (starRingEnd E)
    (star_eq_iff_star_eq.mp (star_star w.val))).comp (continuous_apply _)

end SemilocalPlace

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.Stretch
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points that pair short lattice vectors non-trivially

Let `y, y'` be vectors of the lattice of `V.move x` whose lengths have product at most `δ`, and let
`γ` be a rational point such that `x⁻¹ γ x` has finite part in a compact set. If `⟨y', γ y⟩` is not
`0`, then `(c δ)^f` times the product of `‖x⁻¹ γ x‖` over the `f` infinite places is at least `1`,
for a constant `c` that depends only on `V` and the compact set, because a non-zero algebraic
integer has norm at least `1`.

* `New.Space.exists_one_le_pow_mul_prod_norm`: the lower bound.

Notions from other files:
* `Space E n s`: a matrix `V.J` of a hermitian form on `E^n`, for `E` a field with a CM type
  (`CMType E`) whose embedding `Φ w` into `ℂ` gives the infinite place `w`, with an adelic basis
  `V.x` in which the form is `diag s` at infinity and `1` at the finite places; `V.move g` has the
  basis `V.x g`.
* `V.vecAtPoint y` is the adelic vector of coordinates of `y` in the basis `V.x`; `V.archCoords y`
  is its archimedean part, `V.coordsAt w y` its part at the infinite place `w`, and `V.baseLattice`
  is the lattice of the `y` for which its finite part is integral.
* `G E s` is the adelic unitary group, the product of the part at infinity and the finite part
  `Gf E n`; `V.ratEmbed γ` is the element of `G E s` given by a rational point `γ` of `U V.J`, the
  unitary group of the form `V.J` over `E`, in the basis `V.x`.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- Let `x` lie in the adelic unitary group `G E s` (first factor: the part at infinity) and let
`γ` be a rational point of `U V.J`, embedded by `ratEmbed`. At an infinite place `w` the length of
`γ b` in the coordinates `coordsAt w` of `V.move x` (the space `V` with its basis moved by `x`) is
at most the length of `b` times the operator norm of the component at `w` of `x⁻¹ γ x`. -/
lemma norm_coordsAt_mulVec_le (x : G E s) (γ : U V.J) (w : InfinitePlace E) (b : n → E) :
    ‖(V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b)‖ ≤
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ * ‖(V.move x).coordsAt w b‖ := by
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  have h_mulVec : (V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b) =
      WithLp.toLp 2 ((t.1 w : Matrix n n ℂ) *ᵥ WithLp.ofLp ((V.move x).coordsAt w b)) := by
    ext i
    simp only [coordsAt, vecAtPoint_move_mulVec, mulVec, dotProduct, Prod.fst_sum, Prod.fst_mul,
      Finset.sum_apply, Pi.mul_apply, G.adeleMatrix_fst, t]
  rw [h_mulVec]
  exact l2_opNorm_mulVec _ _

end New.Space
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instDivisibleByDiscreteUnitsInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteAddMonoidHomDiscreteUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.DiscreteUnits.val_ofBase _root_.GRHReadable.New.DiscreteUnits.val_unitsRep _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p

Let `Ω` be an algebraic closure of a number field `K` and `Γ` its Galois group. A place of `Ω` is a
valuation subring `A` of `Ω` (the type `ClosurePlace`), and `New.IsPlaceOver A v` says that it lies
over the prime `v` of `K`.

`New.decompGroup Γ A` is the stabiliser of `A`, `New.Gp p` is `Gal(ℚ̄_p/ℚ_p)`, and `New.intQpBar p`
is the valuation ring of `ℚ̄_p`. Every place above `p` is induced by an embedding `Ω → ℚ̄_p`, and
the decomposition group then embeds as an open subgroup of `New.Gp p`, acting as the Galois group
over the completion at `v`.

## Main definitions and results

* `New.Period.isLocalGalois_of_isOpenEmbedding`: let `j` be an open embedding of a group in
  `Gal(ℚ̄_p/ℚ_p)`. Then the group is the absolute Galois group of the subfield of `ℚ̄_p` fixed by
  the image of `j`.
* `New.exists_comap_intQpBar_eq`: every place of an algebraic closure of `ℚ` above `p` is induced by
  an embedding in `ℚ̄_p`.
* `New.IsCompletionEmb`: the decomposition group of `A` acts on `ℚ̄_p` as the Galois group over the
  completion at `v`, compatibly with an embedding `j : Ω → ℚ̄_p` that induces `A`.
* `New.IsPlaceOver.exists_isCompletionEmb`: such data exist for every place `A` of `Ω` over `v`.
* `New.IsPlaceOver.isLocalGalois_and_residueCard_eq_and_isUniformiser`: the fixed field is local
  (`New.IsLocalGalois`), with the same residue order, and uniformisers of `K` remain uniformisers.
* `New.IsPlaceOver.ramification_in_tower`: ramification index and residue degree in a finite
  extension of `K`.

Notions from other files:
* `New.IsLocalGalois Γ K A`: `Γ` acts as the profinite Galois group of the algebraically closed
  field `Ω` over `K` and stabilises the valuation ring `A`, and `A ∩ K` (`New.valRingBelow`) is a
  discrete valuation ring with finite residue field.
* `New.PadicField F p`: a normed field `F` that is a normed algebra over `ℚ_p`, not necessarily
  complete.
* `New.residueCard K A`: the number of elements of the residue field of the valuation ring of `K`
  induced by `A` (zero if infinite).
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.ordRat K A`: the order normalised on `K`: a chosen additive f : Ω^× → ℚ with n f(x) = a
  exactly when x^n and π^a have equal valuation, for uniformisers π of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

namespace New

/-!
## Decomposition groups above p as open subgroups of the Galois group of ℚ_p
-/

/-!
## Places of number fields from p-adic embeddings

`New.placeOfEmb σ` is the prime induced by an embedding `σ`, and `New.LocField v` is the completion
at `v`.
-/

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

section DecompositionLocal

/-! ### Maps with the cocycle relation -/

variable {G : Type*} {R : Type*} {M : Type*} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M]

namespace IsPlaceOver

open _root_.NumberField _root_.Pointwise _root_.Rat _root_.Units _root_.NumberField.Units _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.WithZero _root_.GRHReadable.New.Cohomology _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Valuation _root_.Valuation

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

/-! ### The decomposition field -/

/-! ### The normalised order -/

/-- If A lies over v, an element x of Ωˣ (written additively) has order 0 at A, for the order
normalised on K, exactly when its valuation at A is 1. -/
lemma ordRat_eq_zero_iff (h : IsPlaceOver A v) {x : DiscreteUnits Ω} :
    ordRat K A x = 0 ↔ A x.toMul = 1 := by
  rw [← h.ordRat_fixedFieldOf_decompGroup Gal(Ω/K)]
  exact (h.isLocalGalois_decompGroup Gal(Ω/K)).ordRat_eq_zero

/-- If A lies over v, an element x of Ωˣ (written additively) has nonnegative order at A, for the
order normalised on K, exactly when x lies in the valuation ring A. -/
lemma ordRat_nonneg_iff (h : IsPlaceOver A v) (x : DiscreteUnits Ω) :
    0 ≤ ordRat K A x ↔ ↑x.toMul ∈ A := by
  obtain ⟨π, -, hπ⟩ := h.exists_uniformiser Gal(Ω/K)
  -- Write the order of `x` as `r.num / r.den`; then `x ^ r.den` has the valuation of `π ^ r.num`.
  set r : ℚ := ordRat K A x
  have h_pow : A x.toMul ^ r.den = valuationVia K A π ^ r.num :=
    (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq (h.isLocalGalois_decompGroup Gal(Ω/K)) r.den
      r.num).mpr <|
      by rw [h.ordRat_fixedFieldOf_decompGroup Gal(Ω/K), den_mul_eq_num]
  -- As the valuation of `π` lies in `(0, 1)`, this valuation is `≤ 1` iff `0 ≤ r.num`.
  have h_le : A x.toMul ^ r.den ≤ 1 ↔ 0 ≤ r.num := by
    rw [h_pow]
    exact zpow_le_one_iff_right_of_lt_one₀ (by simp [pos_iff]) hπ.valuationVia_lt_one
  -- Finally `0 ≤ r ↔ 0 ≤ r.num`, and `A x ^ r.den ≤ 1 ↔ A x ≤ 1`, which says `x ∈ A`.
  rw [← Rat.num_nonneg, ← h_le, pow_le_one_iff r.den_nz]
  exact A.valuation_le_one_iff _

variable {Γ}

/-- Let A lie over v. For g ∈ Γ and x ∈ Ωˣ, the order (normalised on K) of gx (`unitsRep g x`) at
the place gA equals the order of x at A. -/
lemma ordRat_smul (h : IsPlaceOver A v) (g : Γ) (x : DiscreteUnits Ω) :
    ordRat K (g • A) (unitsRep g x) = ordRat K A x := by
  -- Compare both sides with each rational `q`: the inequality `q ≤ ord x` says that
  -- `y = x ^ q.den / π ^ q.num` has nonnegative order, for a uniformiser `π` of `K`.
  obtain ⟨π, hπ, -⟩ := h.exists_uniformiser Γ
  refine eq_of_forall_le_iff fun q ↦ ?_
  let y : DiscreteUnits Ω := q.den • x - q.num • ofBase Γ Ω (.ofMul π)
  -- By `ordRat_nonneg_iff` this is integrality, and `g y ∈ g • A` exactly when `y ∈ A`.
  have h_int : 0 ≤ ordRat K (g • A) (unitsRep g y) ↔ 0 ≤ ordRat K A y := by
    rw [(h.smul g).ordRat_nonneg_iff, h.ordRat_nonneg_iff]
    exact A.smul_mem_pointwise_smul_iff
  -- Expand: `g` fixes `π`, which has order `1` at `A` and at `g • A`; then cancel `q.den`.
  have h_fix_π : unitsRep g (ofBase Γ Ω (.ofMul π) : DiscreteUnits Ω) = ofBase Γ Ω (.ofMul π) :=
    (ofBase Γ Ω (.ofMul π)).property g
  have h_ord_y : ordRat K A y = q.den * ordRat K A x - q.num := by
    simp [y, h.ordRat_ofBase, hπ]
  have h_ord_gy :
      ordRat K (g • A) (unitsRep g y) = q.den * ordRat K (g • A) (unitsRep g x) - q.num := by
    simp [y, h_fix_π, (h.smul g).ordRat_ofBase, hπ]
  rw [h_ord_gy, h_ord_y] at h_int
  -- Cancel `q.den > 0`: `q ≤ t` exactly when `0 ≤ q.den * t - q.num`.
  simpa [pos, ← den_mul_eq_num] using h_int

/-- Let A lie over v. If x in Ωˣ is fixed by every element of the inertia group of A, then the
order of x at A, normalised on K, is an integer. -/
lemma exists_ordRat_eq_intCast (h : IsPlaceOver A v) {x : DiscreteUnits Ω}
    (hx : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) : ∃ n : ℤ, ordRat K A x = n := by
  rw [← h.ordRat_fixedFieldOf_decompGroup Γ]
  -- Inertia of `A` inside the decomposition group is inertia of `A` in `Γ`.
  exact (h.isLocalGalois_decompGroup Γ).exists_ordRat_eq_intCast fun g hg ↦ hx g hg

/-! ### Towers and generation of the decomposition group -/

/-- Let A lie over v. An open subgroup of `Γ` that contains the inertia group of `A` and a
Frobenius element `φ` at `v` (`IsFrob A v.q φ`: `φ` stabilises `A` and acts as x ↦ x ^ v.q modulo
its maximal ideal) contains the whole decomposition group. -/
lemma decompGroup_le (h : IsPlaceOver A v) {φ : Γ} (hφ : IsFrob A v.q φ) {U : Subgroup Γ}
    (hU : U.IsOpen) (hI : inertiaGroup Γ A ≤ U) (hφU : φ ∈ U) : decompGroup Γ A ≤ U := by
  -- The products `φ ^ n * i` with `i` in inertia lie in `U` and are dense in `decompGroup Γ A`, and
  -- the open subgroup `U` is closed.
  -- `φ` as an element of the decomposition group, where it is a Frobenius for the residue order.
  let φ' : decompGroup Γ A := ⟨φ, hφ.left⟩
  have hφ' : IsFrob A (residueCard (fixedFieldOf (decompGroup Γ A)) A) φ' := by
    rwa [h.residueCard_fixedFieldOf_decompGroup Γ]
  obtain ⟨-, h_gen, -⟩ := (h.isLocalGalois_decompGroup Γ).frobenius_spec
  have h_dense : DenseRange fun p : ℕ × inertiaGroup (decompGroup Γ A) A ↦
      φ' ^ p.fst * (p.snd : decompGroup Γ A) :=
    h_gen hφ'
  have h_closed : IsClosed {g : decompGroup Γ A | (g : Γ) ∈ U} :=
    (U.isClosed_of_isOpen hU).preimage_val
  have h_mem (p : ℕ × inertiaGroup (decompGroup Γ A) A) :
      ((φ' ^ p.fst * p.snd : decompGroup Γ A) : Γ) ∈ U := by
    simpa using U.mul_mem (U.pow_mem hφU p.fst) (hI p.snd.property)
  intro g hg
  exact isClosed_property h_dense h_closed h_mem ⟨g, hg⟩

end IsPlaceOver

end DecompositionLocal

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

namespace IsPlaceOver

open _root_.GRHReadable.Valuation _root_.Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- A tame generator exists: if `A` lies over `w`, some `γ` in the inertia group of `A` has the
following property for every `n` that is a unit at `A` (prime to the residue characteristic): there
are a uniformiser `π` of `K` and `y` with `y ^ n = π` such that `γ • y / y` is a primitive `n`-th
root of unity.

This is the existence of tame generators of inertia (Serre, Local Fields, IV §2), for one generator
at a place of a number field; the uniformiser may depend on `n` and the primitive root of unity is
not prescribed. -/
lemma exists_tameGenerator :
    ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ, ∃ y : Ω,
      IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n := by
  -- Fix a uniformiser `π` and, for each `n` prime to `w`, a root `y n ^ n = π`. The condition that
  -- `g • y n / y n` be a primitive `n`-th root of unity is closed and inertia is compact, so it
  -- is enough to meet finitely many conditions; one element for the product of the `n` does this.
  obtain ⟨π, hπ_val, hπ_unif⟩ := h.exists_uniformiser Gal(Ω/K)
  -- The exponents `n` that are units at `A`.
  let I : Type := {n : ℕ // A.valuation n = 1}
  have h_pos (n : I) : 0 < n.val := Nat.pos_of_ne_zero fun hn ↦ by simpa [hn] using n.property
  choose y hy using fun n : I ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) (h_pos n)
  have hy_ne (n : I) : y n ≠ 0 := (ne_zero_of_tame_root n.property (hy n)).1
  let good (n : I) : Set Gal(Ω/K) := {g | IsPrimitiveRoot (g • y n / y n) n}
  have h_closed (n : I) : IsClosed (good n) :=
    isClosed_setOf_smul (y n) fun z ↦ IsPrimitiveRoot (z / y n) n.val
  have h_finite (T : Finset I) : (↑(inertiaGroup Gal(Ω/K) A) ∩ ⋂ n ∈ T, good n).Nonempty := by
    let N : I := ⟨∏ n ∈ T, n.val, by
      rw [Nat.cast_prod, map_prod, T.prod_eq_one fun n _ ↦ n.property]⟩
    have hN_ne : NeZero N.val := ⟨(h_pos N).ne'⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := HasEnoughRootsOfUnity.prim
    -- Inertia permutes the `N`-th roots of `π` transitively.
    obtain ⟨s, hs, hs_root⟩ : ∃ s ∈ inertiaGroup (decompGroup Gal(Ω/K) A) A, s • y N = ζ * y N :=
      (h.isLocalGalois_decompGroup _).exists_inertia_smul_eq_of_pow_eq hπ_unif (h_pos N) (hy N)
        (by rw [mul_pow, hζ.pow_eq_one, one_mul])
    refine ⟨s, hs, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
    -- With `N = k n`, `y N ^ k` is another `n`-th root of `π`, and `s` multiplies both by `ζ ^ k`.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N.val = k * n.val :=
      exists_eq_mul_left_of_dvd (T.dvd_prod_of_mem _ hn)
    have h_move : s • y n = s • y N ^ k / y N ^ k * y n :=
      smul_root_eq_ratio_mul hs n.property (by rw [← pow_mul, ← hk, hy]) (hy n)
    have h_ratio : s • y n / y n = ζ ^ k := by simp [h_move, hs_root, mul_pow, hy_ne]
    show IsPrimitiveRoot (s • y n / y n) n.val
    simpa only [h_ratio] using hζ.pow (h_pos N) hk
  obtain ⟨g, hg, hgood⟩ :=
    isClosed_inertiaGroup.isCompact.inter_iInter_nonempty good h_closed h_finite
  exact ⟨⟨g, hg⟩, fun n hn ↦ ⟨π, y ⟨n, hn⟩, h.isUniformiser_iff.mpr hπ_val, hy ⟨n, hn⟩,
    Set.mem_iInter.mp hgood ⟨n, hn⟩⟩⟩

/-- A chosen generator of tame inertia at the place `A` above `w`, as an element of the inertia
group. Its defining property is `New.IsPlaceOver.exists_isPrimitiveRoot_tameGenerator_smul_div`. -/
noncomputable def tameGenerator : inertiaGroup Gal(Ω/K) A := h.exists_tameGenerator.choose

/-- For `A` over `w`: `u` in `K_wˣ` is a unit of the valuation ring whose local Artin symbol is the
tame generator and whose residue generates the units of the residue field. -/
structure IsTameUnit (u : (LocField w)ˣ) : Prop where
  /-- `u` lies in the unit group of the valuation ring. -/
  mem_unitGroup : u ∈ (LocInt w).unitGroup
  /-- The symbol of `u` is the class of the tame generator. -/
  localArtin_eq : localArtin Gal(Ω/K) A w u =
    (⟨h.tameGenerator, h.tameGenerator.property.left⟩ : decompGroup Gal(Ω/K) A)
  /-- Every unit of the residue field is a power of the residue of `u`. -/
  mem_zpowers_residue (z : (ResField w)ˣ) :
    z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, mem_unitGroup⟩)
  /-- `u` has valuation `1`. -/
  valuation_eq_one : Valued.v u.val = 1

end IsPlaceOver

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ExistenceTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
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

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

/-! ### Indices of local powers -/

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Characters with prescribed local behaviour -/

/-- Artin's law for the symbol `(χ, x)`, read on valuations. Let `χ` be killed by `n` and kill the
Artin symbol of `x ∈ Kˣ`; let the `w j` be distinct, and `s j` a Frobenius at a place `A j` over
`w j` where `χ` is unramified. If at every other finite place `v` either (a) the local symbol of `x`
is trivial, or (b) `x / r ^ n` is a unit at `placeOver v` for some `r ∈ Ωˣ` fixed by inertia there
and `χ` is unramified at `v`, then `∑ j, ord_{w j} x • χ (s j) = 0`, where
`ord_w x = -log (w.valuation K x)`. -/
lemma sum_ord_smul_frob_eq_zero {n : ℕ} {χ : QZChar Γ} (hχ_tors : n • χ = 0) {x : Kˣ}
    (h_art : abelianLift χ (artinMap Γ (principalIdele x)) = 1)
    {J : Type*} [Fintype J] {w : J → FinPlace K} (hw : Injective w)
    {A : J → ClosurePlace} (hA : ∀ j : J, IsPlaceOver (A j) (w j))
    {s : J → Γ} (hs : ∀ j : J, IsFrob (A j) (w j).q (s j))
    (hχ_unram : ∀ j : J, inertiaGroup Γ (A j) ≤ ker χ)
    (h_rest : ∀ v ∉ range w,
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 ∨
      (∃ r : DiscreteUnits Ω,
        placeOver v ((ofBase Γ Ω (Additive.ofMul x)).val - n • r).toMul.val = 1 ∧
          ∀ g ∈ inertiaGroup Γ (placeOver v), unitsRep g r = r) ∧
        inertiaGroup Γ (placeOver v) ≤ ker χ) :
    ∑ j : J, -((w j).valuation K x).log • χ.val (s j) = 0 := by
  have h_nχ (g : Γ) : n • χ.val g = 0 := by
    simpa using congr_arg (fun ψ : QZChar Γ ↦ ψ.val g) hχ_tors
  -- In the product formula for `χ (artinMap x)` the factors off the `w j` are trivial.
  have h_off (v : FinPlace K) (hv : v ∉ range w) :
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 := by
    rcases h_rest v hv with h_triv | ⟨⟨r, h_unit, hr_fixed⟩, h_unram⟩
    · exact h_triv
    · -- `r` has an integer order `k`, so `ord_v x = n * k`, and `n • χ = 0`.
      have hP : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ordRat K (placeOver v) r = k :=
        hP.exists_ordRat_eq_intCast hr_fixed
      obtain ⟨F, hF⟩ : ∃ F : Γ, IsFrob (placeOver v) v.q F := hP.exists_isFrob Γ
      have h_ord : -(v.valuation K x).log = n * k := by
        have h_ord_zero :
            ordRat K (placeOver v) ((ofBase Γ Ω (Additive.ofMul x)).val - n • r) = 0 :=
          hP.ordRat_eq_zero_iff.2 h_unit
        rw [map_sub, map_nsmul, hP.ordRat_ofBase, hk, sub_eq_zero, nsmul_eq_mul] at h_ord_zero
        exact_mod_cast h_ord_zero
      calc abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x)))
          = Multiplicative.ofAdd (-((n * k : ℤ) • χ.val F)) := by
            rw [hP.abelianLift_artinAt_of_inertiaGroup_le_ker χ h_unram hF, ← h_ord, neg_smul,
              neg_neg]
        _ = 1 := by simp [mul_zsmul', h_nχ F]
  have h_support : mulSupport (fun v ↦ abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))))
      ⊆ ↑(Finset.univ.map ⟨w, hw⟩) :=
    mulSupport_subset_iff'.2 fun v hv ↦ h_off v (by simpa using hv)
  rw [abelianLift_artinMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ h_support] at h_art
  -- The factor at `w j` is the inverse of the `j`-th term, as `χ` is unramified there
  -- (uniformisers go to geometric Frobenii).
  have h_factor (j : J) :
      abelianLift χ (artinAt Γ (w j) (ideleAt (w j) (principalIdele x))) =
        Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) :=
    (hA j).abelianLift_artinAt_of_inertiaGroup_le_ker χ (hχ_unram j) (hs j) x
  have h_prod :
      ∏ j : J, Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) = 1 := by
    simpa [h_factor] using h_art
  simpa only [neg_smul, Finset.sum_neg_distrib, neg_eq_zero, ← ofAdd_sum, ofAdd_eq_one] using h_prod

end

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

variable {Γ} in
/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The map `x : Γ → B`
is a locally constant homomorphism to the additive group `B`, killed by `m`, and zero on the inertia
groups at the places off `S`. -/
structure OddPart.IsUnramifiedTorsionHom (m : ℕ) {B : Type*} [AddCommGroup B] (x : Γ → B) :
    Prop where
  /-- `x` is locally constant. -/
  isLocallyConstant : IsLocallyConstant x
  /-- `x` is a homomorphism to the additive group `B`. -/
  map_mul (g h : Γ) : x (g * h) = x g + x h
  /-- `m` kills the values of `x`. -/
  nsmul_eq_zero (g : Γ) : m • x g = 0
  /-- `x` vanishes on the inertia group at the chosen place `placeOver v` of `Ω` over each finite
  place `v ∉ S`. -/
  unramified : ∀ v : FinPlace K, v ∉ S → ∀ g : Γ, g ∈ inertiaGroup Γ (placeOver v) → x g = 0

end ExistenceTheorem

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

instance instMulActionQuotientSubgroupQuotientSubtypeMem_solutions (Q : Subgroup G) [Q.Normal] : MulAction (G ⧸ Q) (MulAction.orbitRel.Quotient Q X) where
  -- if `a` and `b` are in one coset and `q • y = x`, then `a * q * b⁻¹` lies in `Q` and carries
  -- `b • y` to `a • x`
  smul :=
    .map₂ (· • ·) fun a b hab x y ⟨q, hq⟩ ↦
      ⟨⟨a * q * b⁻¹, by simp [← eq_one_iff, Quotient.sound hab]⟩,
        by simp [← hq, mul_smul, Q.smul_def]⟩
  one_smul := Quotient.ind fun x ↦ congrArg _ (one_smul G x)
  mul_smul := by
    rintro ⟨a⟩ ⟨b⟩ ⟨x⟩
    exact congrArg _ (mul_smul a b x)

/-! ### Selmer cocycles, `N`-units and split places -/

namespace IsLargeLevel

/-- Split places for `U`. The subgroup `U` fixes the `m`-th roots of unity, and `m` divides `N`. The
primes `v i` are distinct and do not divide `N`. Each has a place above it with a Frobenius element
in `U`. The set `I` is the union of the inertia groups above the other primes not dividing `N`.
Inertia above every prime not dividing `N` lies in `U`. The primes dividing `N` generate the class
group of every number field between `K` and the fixed field of `U`. -/
structure SplitPlaces (ι : Type) where
  /-- `U` fixes the `m`-th roots of unity: the cyclotomic character modulo `m` is trivial on it. -/
  cyclotomicCharMod_eq_one : ∀ g ∈ U, cyclotomicCharMod Ω m g = 1
  /-- `m` divides `N`. -/
  dvd_level : m ∣ N
  /-- The chosen primes of `K`. -/
  v : ι → FinPlace K
  /-- The chosen primes are distinct. -/
  v_injective : v.Injective
  /-- No chosen prime divides `N`. -/
  level_notMem (i : ι) : ↑N ∉ (v i).1
  /-- A place of `Ω` for each chosen prime. -/
  valuationSubring : ι → ClosurePlace
  /-- The place `valuationSubring i` lies over `v i`. -/
  isPlaceOver (i : ι) : IsPlaceOver (valuationSubring i) (v i)
  /-- An element of `G` for each chosen prime. -/
  φ : ι → G
  /-- `φ i` is an arithmetic Frobenius at `valuationSubring i` and lies in `U`. -/
  isFrob (i : ι) : IsFrob (valuationSubring i) (v i).q (φ i) ∧ φ i ∈ U
  /-- `I` is the union of the inertia groups of the places over the primes of `K` that are not
  chosen and do not divide `N`. -/
  mem_inertia_iff (g : G) :
      g ∈ I ↔ ∃ w : FinPlace K,
        ↑N ∉ w.1 ∧ w ∉ range v ∧ ∃ B : ClosurePlace, IsPlaceOver B w ∧ g ∈ inertiaGroup G B
  /-- The inertia group of every place over a prime not dividing `N` lies in `U`. -/
  inertiaGroup_le {v : FinPlace K} {B : ClosurePlace} :
      ↑N ∉ v.1 → IsPlaceOver B v → inertiaGroup G B ≤ U
  /-- For each number field `F` between `K` and the fixed field of `U`, the principal ideles and the
  ideles that are units away from the primes dividing `N` generate all finite ideles. -/
  principal_sup_idelesUnitOff (F : IntermediateField K Ω) [NumberField F] :
      F ≤ fixedFieldOf U.1.1 →
      (principalIdele (K := F)).range ⊔ idelesUnitOff {w : FinPlace F | ↑N ∈ w.1} = ⊤

variable {m N I U} {ι : Type} (s : SplitPlaces m N I U ι)

/-! ### `N`-units of `K` and split primes -/

/-- Let `s : SplitPlaces m N I U ι` be split places for the open normal subgroup `U`, with chosen
primes `s.v i` indexed by a type `ι`. If the valuation subring `B` lies over a chosen prime `s.v i`,
then its decomposition group lies in `U`. -/
lemma SplitPlaces.decompGroup_le (s : SplitPlaces m N I U ι) {i : ι}
    (h : IsPlaceOver B (s.v i)) : decompGroup G B ≤ U := by
  -- `U` is open and normal, and contains inertia and a conjugate of `s.φ i`, a Frobenius at `B`
  obtain ⟨g, rfl⟩ : ∃ g : G, g • s.valuationSubring i = B := (s.isPlaceOver i).exists_smul G h
  obtain ⟨h_frob, hφ_mem⟩ := s.isFrob i
  exact h.decompGroup_le (h_frob.conj g) U.isOpen (s.inertiaGroup_le (s.level_notMem i) h)
    (U.isNormal'.conj_mem _ hφ_mem g)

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
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open _root_.NumberField _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.ZModModule

attribute [local instance low] Fintype.ofFinite

/-- A Kummer map for `U`: an additive map `κ` from the `U`-invariants of `Ωˣ` to the characters
`U → ℤ/m` with `ζ ^ κ x q = q r / r` whenever `r ^ m = x`. -/
def IsKummerMap (κ : (unitsModule U.toOpenSubgroup.toSubgroup).H0 →+
      Z1 (Representation.trivial ℤ U.toOpenSubgroup.toSubgroup (ZMod m))) : Prop :=
  ∀ (x : ↥(unitsModule U.toOpenSubgroup.toSubgroup).H0) (r : DiscreteUnits Ω), m • r = ↑x →
    ∀ q : ↥U.toOpenSubgroup.toSubgroup, (rootPowHom Ω m).val ((κ x).val q) = unitsRep q r - r

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measures on the Bessel unipotent groups 𝖴⁰ ⊆ 𝖴 and σ-finiteness on G₁

Let `𝔰` be a shape and let 𝖴⁰ ⊆ 𝖴 be the Bessel unipotent subgroups (`New.Shape.Form.besselU0`,
`New.Shape.Form.besselU`) of the unitary group `𝔰.G₁`, which is `(𝔰.middleGram 1).G` (so 𝖴⁰ is
`(𝔰.middleGram 1).besselU0`). The elements of 𝖴 are block upper unitriangular for the levels of the
basis indices, and 𝖴⁰ also fixes the frame e_0, …, e_{ϱ-1}, z. The measures `New.Shape.besselHaar₀`
on 𝖴⁰ and `New.Shape.besselHaar` on 𝖴 are images of Lebesgue measure under explicit
parametrisations.

## Main definitions and results

* `New.RealPlace.injective_freeEntries_besselU0`, `New.RealPlace.injective_freeEntries_besselU`: the
  free entries (`New.RealPlace.freeEntries`: the entries at the free positions in the rows e_a, plus
  the imaginary parts at (e_a, e*_a)) are injective on 𝖴⁰ and on 𝖴.
* `New.RealPlace.measurePreserving_freeEntries_besselHaar₀`,
  `New.RealPlace.measurePreserving_freeEntries_besselHaar`: the free entries carry these measures to
  Lebesgue measure.
* `New.RealPlace.isUnimodularHaar_besselHaar₀`: `New.Shape.besselHaar₀` is a two-sided Haar measure
  (`New.RealPlace.IsUnimodularHaar`). An instance gives the same for `New.Shape.besselHaar`.
* `New.RealPlace.eichlerVectors`, `New.RealPlace.eichlerScalars`: the matrices ω and μ that describe
  an element of 𝖴⁰ as an Eichler map with matrix entries (`New.RealPlace.eichlerMatrix`).
* `New.RealPlace.homogeneousBall`: the balls ‖ω‖ ≤ ρ, ‖μ‖ ≤ ρ² in 𝖴⁰. Radii add under multiplication
  (`New.RealPlace.mul_mem_homogeneousBall`), and the volume is proportional to a power of the radius
  (`New.RealPlace.besselHaar₀_homogeneousBall`).
* `New.RealPlace.exists_tube`: there is a compact set whose slices along 𝖴⁰ have controlled measure
  (`New.RealPlace.IsTube`).

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1.
* `New.Shape.BesselIndex`: The index set of the basis e_a; x_i (i in κ), z; e*_a, where a runs over
  `Fin ϱ`. The level is a at e_a, ϱ on the middle block and 2ϱ − a at e*_a (a counted from 0).

## Relation to the literature

No Bessel model is constructed here. This file gives coordinates and Lebesgue–Haar measure on the
unipotent radical and on its subgroup fixing the frame, balls and tubes for the latter, and the
σ-finiteness of Haar measures on the ambient unitary group. Source for the setting: H. Xue, Bessel
models for real unitary groups: the tempered case, Duke Math. J. 172 (2023) 995-1031; R.
Beuzart-Plessis, Astérisque 418 (2020).
-/

/-!
## Unimodular Haar measures on 𝖴 and 𝖴⁰, dilations and tubes

Right translations act on the free entries by volume preserving maps
(`New.RealPlace.exists_measurePreserving_freeEntries`), which gives right invariance. Conjugations
by the Bessel subgroup keep Haar measure (`New.RealPlace.measurePreserving_conj_bessel`) because
dilations (`New.RealPlace.exists_dilation`) conjugate each element of 𝖴 into one fixed ball.
`New.RealPlace.IsUnimodularHaar.of_freeEntries` combines the two for a subgroup of 𝖴 cut out by
prescribing entries.
-/

section UnipotentMeasure

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.New.BesselIndex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype _root_.Complex _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.Fin _root_.Matrix.Fin

variable {𝔰 : Shape}

/-! ### The dilation and conjugation invariance -/

/-! ### Lebesgue measure in the free entries is a two-sided Haar measure -/

/-!
### Balls in 𝖴⁰ and tubes along 𝖴⁰

Write e, x, e* for the rows of basis vectors (e_a), (x_i), (e*_a); there are ϱ = n − 1 vectors e_a
and k = |κ| vectors x_i. An element of 𝖴⁰ acts like an Eichler map with matrix entries: it is given
by a k×ϱ matrix ω and a ϱ×ϱ matrix μ with μ + μᴴ = ωᴴ ω. The inverse of (ω, μ) is (−ω, μᴴ), so the
balls are symmetric.
-/

/-- The matrix of the Eichler map of a pair (ω, μ). It sends e* to e* − x ω − e μ and x to
x + e ωᴴ, and it fixes the frame e_0, …, e_{ϱ-1}, z. -/
def eichlerMatrix (ω : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ) (μ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + 𝔰.isotropicCols * ωᴴ * 𝔰.definiteColsᴴ - 𝔰.definiteCols * ω * 𝔰.dualColsᴴ -
    𝔰.isotropicCols * μ * 𝔰.dualColsᴴ

/-- The ball of radius ρ in 𝖴⁰, in which ω has degree one and μ degree two: ‖ω‖ ≤ ρ and ‖μ‖ ≤ ρ²,
in the operator norm. -/
def homogeneousBall (ρ : ℝ) : Set (𝔰.middleGram (1 : ℂ)).besselU0 :=
  {u : besselU0 (T := 𝔰.middleGram (1 : ℂ)) |
    ‖eichlerVectors (u : 𝔰.G₁)‖ ≤ ρ ∧ ‖eichlerScalars (u : 𝔰.G₁)‖ ≤ ρ ^ 2}

/-- `B` is a tube of size `T` along 𝖴⁰ with base `Ω`: a compact set in G₁ of norm at most `T ^ 10`
that contains the `Ω`-translates of the elements of norm at most `T` and meets every orbit of 𝖴⁰ in
measure at most three times that of `Ω`. The measure is `New.Shape.besselHaar₀`, and norms are
operator norms of matrices. -/
structure IsTube (T : ℝ) (B : Set 𝔰.G₁) (Ω : Set (𝔰.middleGram (1 : ℂ)).besselU0) : Prop where
  /-- The tube is compact. -/
  isCompact : IsCompact B
  /-- The base is measurable. -/
  measurableSet : MeasurableSet Ω
  /-- The base has nonzero measure. -/
  measure_ne_zero : 𝔰.besselHaar₀ Ω ≠ 0
  /-- The base has finite measure. -/
  measure_ne_top : 𝔰.besselHaar₀ Ω ≠ ∞
  /-- The elements of the tube have norm at most `T ^ 10`. -/
  norm_le : ∀ y ∈ B, ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T ^ 10
  /-- The tube contains `u * y` for `u` in the base and `y` of norm at most `T`. -/
  mul_mem : ∀ u ∈ Ω, ∀ y : 𝔰.G₁,
    ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T → (u : 𝔰.G₁) * y ∈ B
  /-- For each `y`, the `u` in 𝖴⁰ with `u * y` in the tube have measure at most three times that
  of the base. -/
  measure_slice_le : ∀ y : 𝔰.G₁,
    𝔰.besselHaar₀ {u : (𝔰.middleGram (1 : ℂ)).besselU0 | (u : 𝔰.G₁) * y ∈ B} ≤
      3 * 𝔰.besselHaar₀ Ω

end New.RealPlace

end UnipotentMeasure

/-! ## σ-finiteness of Haar measures on G₁ -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bessel.FrameFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Haar measure of G₁ and the fibre measure on frames

The group `New.Shape.G₁` is the unitary group of the form `New.Shape.J₁`, of rank `r`, with basis
`e_a`, `x_i`, `z`, `e*_a`: there are `ϱ` hyperbolic pairs `e_a, e*_a`, the span `X₀` of the `x_i` is
positive definite of rank `k`, and `z` is negative. The frame is `e_0, …, e_{ϱ-1}, z`, and 𝖴⁰ is the
unipotent group `New.Shape.Form.besselU0` that fixes it. The file compares Haar measure of G₁ with
the fibre measure of the Gram map on tuples of vectors.

Notions from other files:
* `New.LeGramFibre J E m` says that the image of `m` under `g ↦ g E` is at most the fibre measure of
  the Gram map `E' ↦ E'ᴴ J E'` over the Gram matrix of `E`.
* `New.LeFibreMeasure μ ν π b l` says that `l` is at most the fibre measure `dμ / dν` of `π` over
  `b`.
* `New.volU j` is `vol U(j)`; the measure `volume` on G₁ is Haar measure, normalised through the
  compact dual, and on the unitary group H = U(X₀) it is the Haar measure of mass one.

Main results:
* `New.LeGramFibre.mconv_embedH_le`: tuples with the Gram matrix of the basis vectors outside `X₀`.
  These vectors have fixer `H = U(X₀)`; if their image under `m` is below the fibre measure, then
  `m ∗ dh` is at most `vol U(r) / (2 ^ (r - k) vol U(k))` times Haar measure of G₁.
* `New.RealPlace.lintegral_eq_unipotent_coords`: Lebesgue measure on the `ϱ`-tuples dual to
  `e_0, …, e_{ϱ-1}` and orthogonal to `z`, in coordinates given by 𝖴⁰ and the Gram matrix.
* `New.LeGramFibre.mconv_fixerHaar_le`: frames. The standard frame has fixer 𝖴⁰ H, with the measure
  `ds = New.RealPlace.fixerHaar`; if the image of the frame under `m` is below the fibre measure,
  then `m ∗ ds` is at most `vol U(r) / (2 ^ (ϱ + 1) vol U(k))` times Haar measure of G₁.

## Relation to the literature

Known result: the fibre measure of the Gram map on tuples of vectors, in terms of Haar measure of
the unitary group. The file proves the inequality that is used. Siegel, Über die analytische Theorie
der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.Fintype _root_.ENNReal _root_.Matrix.Norms.L2Operator

variable {𝔰 : Shape} {n : Type} [Fintype n] [DecidableEq n]

/-! ### Tuples whose complement is definite -/

/-! ### Coordinates adapted to the frame -/

/-- The matrix with the columns `e_0, …, e_{ϱ-1}` and `x_i`; they span the vectors orthogonal to the
frame `e_0, …, e_{ϱ-1}, z` for the form `J₁`. -/
abbrev _root_.GRHReadable.New.Shape.freeCols (𝔰 : Shape) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ 𝔰.κ) ℂ :=
  fromCols 𝔰.isotropicCols 𝔰.definiteCols

/-! ### Frames -/

/-- The measure `ds = du dh` on the fixer 𝖴⁰ H of the frame, as a measure on `G₁`: the image under
`(u, h) ↦ u h` of the Haar measure `New.Shape.besselHaar₀` on 𝖴⁰ and the Haar measure of mass one on
`H = U(X₀)`. -/
def fixerHaar (𝔰 : Shape) : Measure 𝔰.G₁ := 𝔰.besselHaar₀.map Subtype.val ∗ₘ volume.map embedH

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GaloisCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Complex points over countable rings, Zariski generic members and Galois coverings

This file collects tools for passing between points of schemes over a countable ring and complex
points, and for building Galois coverings from complex points: extensions of embeddings of countable
rings into ℂ, an injective character of the algebraic closure of a finite field, Zariski generic
members of holomorphic families, reduced closures of families of complex points, and criteria for
coverings to be étale or smooth.

## Main definitions and results

* `New.exists_ringEquiv_extend`: two embeddings of a countable ring, into `ℂ` and into an
  algebraically closed field of the same cardinality, are matched by an isomorphism of the fields
  (Steinitz's classification, relative to the ring).
* `New.exists_ringHom_complex_extend` lets one view a point over a field of cardinality at most that
  of ℂ as a complex point, compatibly with given embeddings of a countable base ring in the field
  and in ℂ.
* `New.Variety.exists_generic_member`: if `X` is locally of finite type over a countable ring and
  `φ` is a holomorphic family of complex points of `X` on a connected open set `U`, some `φ b`
  specialises, in the Zariski topology, to every `φ c`.
* `New.Variety.ReducedClosure`: the reduced closure in a finite product of schemes over `S` of a
  family of complex points; `New.Variety.ReducedClosure.exists_lift` constructs maps between two
  such closures.
* `New.Variety.isGaloisCovering_of_complex_points`: over a countable domain whose maps to fields of
  characteristic 0 are injective, a surjective map from a proper to a separated scheme, with a
  finite group acting simply transitively on its fibres of complex points, is a Galois covering.
* `New.Variety.IsGaloisCovering.smoothOfRelativeDimension_baseChange`: for a Galois covering
  `W → Z` over a domain `R`, with `W` proper and reduced and `Z` separated and smooth, the base
  change of `W` to a field of characteristic 0 containing `R` is smooth.

Notions from other files:
* `New.Variety.IsGaloisCovering`: Δ is a finite group of automorphisms of W over c : W → Z, c is
  surjective, and Δ acts simply transitively on the fibres of c on points with values in fields of
  characteristic 0.
* `New.LandsIn t U`: the morphism t lands in the open U, that is, the preimage of U is everything.
* `New.HolomorphicAt φ w`: for every function regular on an open set containing φ w, the nearby
  members of the family φ land in that open set and the function pulls back to one analytic at w.
  The parameter space is a finite-dimensional complex normed space (`FinComplexSpace`).
* `New.IsSeparatingFamily ξ`: the scheme is reduced and the complex points ξ z are dense in it.

## Relation to the literature

The isomorphisms of fields come from Steinitz's theorem, and the étaleness criterion is that of
Chase–Harrison–Rosenberg.
-/

noncomputable section

/-! ## Steinitz's theorem relative to a countable ring -/

/-! ## Extension of embeddings of a countable ring into ℂ -/

/-!
## A faithful character of the units of the algebraic closure of a finite field

`New.faithfulChar k` is chosen among the injective multiplicative characters from the algebraic
closure of the finite field `k` to `ℂ`. `New.exists_injective_mulChar` shows that such a character
exists, using Teichmüller lifts to Witt vectors, so the chosen character is injective
(`New.faithfulChar_injective`).
-/

namespace New.Variety

/-!
## Zariski generic members of holomorphic families of complex points

Idea: over a countable base, an affine open of finite type has countably many functions, so Baire's
theorem and the identity theorem give a `b` at which no function vanishes unless it vanishes along
all of `φ` nearby.
-/

/-! ## Reduced closures in products and Galois coverings -/

section GaloisCovers

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.RingHom _root_.CategoryTheory.Over _root_.GRHReadable.Set _root_.Set _root_.AlgebraicGeometry.Scheme _root_.IsArtinianRing _root_.Pi _root_.CategoryTheory.Pi _root_.CategoryTheory.Limits.Pi _root_.CategoryTheory.Limits.pullback _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Set.Quotient _root_.Ideal.Quotient _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Module _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.FormallyUnramified _root_.RingHom.FormallyUnramified _root_.Algebra.FormallyUnramified _root_.AlgebraicGeometry.LocallyQuasiFinite _root_.AlgebraicGeometry.IsOpenImmersion _root_.IsLocalization _root_.IsIntegralClosure _root_.Ideal.IsIntegralClosure

attribute [local instance low] Fintype.ofFinite

-- `S` is the base scheme, `b` a complex point of it, and `F j a` a complex point of the factor
-- `Z j` over `b`, for `j` in the finite set `J` and `a` in the index set `A`.
variable {S : Scheme} {b : Spec (of ℂ) ⟶ S} {J A : Type} [Finite J] {Z : J → Over S}
  {F : (j : J) → A → (Over.mk b ⟶ Z j)}

/-- Let `C` and `C'` be reduced closures (reduced closed subschemes of `∏ᶜ Z` and `∏ᶜ Z'` over `S`
with dense complex points) of families `F` and `F'` of complex points indexed by the
same set `A`. Maps `f j` from `C'` to the factors `Z j` that send the point `a` of `C'` to
`F j (σ a)` come from a map `g` to the closure `C`, and `g` sends the point `a` to the point
`σ a`. Here `S` is the base scheme and `F j a` is a complex point of `Z j` over the fixed complex
point `b` of `S`, with `j` in the finite set `J` and `a` in `A`. -/
lemma ReducedClosure.exists_lift (C : ReducedClosure F) {J' : Type} [Finite J'] {Z' : J' → Over S}
    {F' : (j : J') → A → (Over.mk b ⟶ Z' j)} {C' : ReducedClosure F'}
    (σ : A → A) (f : (j : J) → (C'.scheme ⟶ Z j))
    (h : ∀ (a : A) (j : J), C'.point a ≫ f j = F j (σ a)) :
    ∃ g : C'.scheme ⟶ C.scheme,
      (∀ j : J, g ≫ C.proj j = f j) ∧ ∀ a : A, C'.point a ≫ g = C.point (σ a) := by
  -- The map `Pi.lift f` sends the dense points of the reduced scheme `C'.scheme` into the closed
  -- subscheme `C.scheme`, so it factors through it.
  have h_pt (a : A) : C.point (σ a) ≫ C.incl = C'.point a ≫ Pi.lift f :=
    (C.point_incl (σ a)).trans (Pi.hom_ext _ _ fun j ↦ by simp [h])
  obtain ⟨g, hg⟩ := exists_lift_of_dense_preimage C.incl.left (Pi.lift f).left <|
    C'.isSeparatingFamily.2.mono <| range_subset_iff.2 fun a ↦
      ⟨(C.point (σ a)).left (IsLocalRing.closedPoint ℂ),
        congrArg (fun y ↦ y.left (IsLocalRing.closedPoint ℂ)) (h_pt a)⟩
  let g' : C'.scheme ⟶ C.scheme := homMk g (by simpa using hg =≫ hom _)
  have h_incl : g' ≫ C.incl = Pi.lift f := ext hg
  have h_proj (j : J) : g' ≫ C.proj j = f j := by simp [proj, reassoc_of% h_incl]
  exact ⟨g', h_proj, fun a ↦ C.hom_ext fun j ↦ by simp [h_proj, h]⟩

end GaloisCovers

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Ideal.Quotient _root_.GRHReadable.New.Lift.FrobGroup _root_.algebraMap _root_.WittVector _root_.Witt _root_.GRHReadable.New.Period.Witt

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]

/-- The `A_inf`-submodule `W(𝔪^♭) • (1 ⊗ 1)` of `W(C^♭) ⊗ ℤ_p/p^m(1)`: the image of the ideal
`New.Lift.wittOfMaxIdeal` under `a ↦ a • (1 ⊗ 1)`. -/
noncomputable def smallPart (m : ℕ) :
    Submodule Ainf (DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :=
  Submodule.map
    (LinearMap.toSpanSingleton Ainf (DiagTensor (Rep.of (charRep (QuotSpan (p ^ m : ℤ_[p])) χ)))
      (DiagTensor.mk 1 1))
    wittOfMaxIdeal

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.FixedRatios
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounded poles, φ-fixed elements of B_max, and ratios of periods fixed near 1

The period ring `B = B⁺[1/μ]` (`New.Period.Bmax`, `New.Period.BPlus`) lies inside `B_dR`, and `φ`
denotes its Frobenius. This file shows that bounded poles of the `φ^n y` control the denominators
of `y` in `μ`, and that a `φ`-fixed element of `B` lying in `B_dR⁺` is in `ℚ_[p]`. Using charts
(`New.Lift.Chart`), it shows that a ratio of two periods that is fixed by an open subgroup of `G_p`
lies in `W(𝔽_q)[1/p]` for some `q`.

## Main definitions and results

* `New.Period.pow_smul_mem_range_BPlus`: if the image of `φ^n(y)` in `B_dR` lies in
  `t^(−a)B_dR⁺` for every `n ≥ 0`, then `ν^a y` lies in the image of `B⁺` for every `ν` in `A_inf`
  divisible by `μ`.
* `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`: kernel in the fundamental exact sequence: an
  element `y` of `B` with `φ(y) = y` whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_[p]`.
* `New.Period.exists_pow_mul_eq_wittFq_mul_of_isChartOf`, `New.Period.Bmax.exists_witt_ratio`: a
  ratio of two periods that is fixed by an open subgroup of `G_p` lies in `W(𝔽_q)[1/p]` for some
  `q`, for a given chart and in general.

Notions from other files:
* `New.Period.BdRPlus`: the ξ-adic completion of B⁺, with fraction field `New.Period.BdR`.
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Lift.Chart.bicommutant`: the S-algebra S_B of the y in B⁺ whose multiplication commutes with
  every S-linear endomorphism of B⁺ that keeps the image of A_max.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

/-! ## Bounded poles and φ-fixed elements of B in B_dR⁺ -/

namespace New.Period

open _root_.Algebra _root_.IsScalarTower _root_.IsLocalization.Away _root_.algebraMap _root_.GRHReadable.Function _root_.Function

variable {p : ℕ} [ThePrime p]

/-- Kernel in the fundamental exact sequence: an element y of B with φ(y) = y whose image in
B_dR lies in B_dR^+ belongs to Q_p. -/
lemma Bmax.exists_padic_eq_of_frobEnd_fixed {y : Bmax} (hy : frobEnd y = y) {x : BdRPlus}
    (hx : (y : BdR) = x) :
    ∃ a : ℚ_[p], a = y := by
  -- All `φ^n y = y` lie in `hodgeFil 0`, so `y` comes from a `φ`-fixed `c` in `BPlus`. A multiple
  -- `p ^ m c` comes from `Amax`, so by contraction `p ^ (m + 1) c` comes from `Ainf`, where the
  -- fixed points of `φ` lie in `ℤ_[p]`.
  have h_mem (n : ℕ) :
      ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-((0 : ℕ) : ℤ)) := by
    simp [FrobGal.smul_def, iterate_fixed hy, hx]
  obtain ⟨c, rfl⟩ : ∃ c : BPlus, c = y := by
    simpa using pow_smul_mem_range_BPlus y 0 dvd_rfl h_mem
  have hc : frobEnd c = c := by simpa [injective_BPlus_Bmax.eq_iff] using hy
  obtain ⟨m, w, hw⟩ : ∃ (m : ℕ) (w : Amax), p ^ m * c = w := c.exists_p_pow_mul_eq_amax
  have h_amax : ∀ v ∈ ({p ^ m * c} : Set BPlus), v ∈ amaxImage :=
    fun v hv ↦ ⟨w, hw.symm.trans hv.symm⟩
  have h_frob : ∀ v ∈ ({p ^ m * c} : Set BPlus),
      ∃ w ∈ ({p ^ m * c} : Set BPlus), xi ^ 0 • v = (1 : Ainf) • frobEnd w := by
    simp [hc]
  obtain ⟨a, ha⟩ : ∃ a : Ainf, a = p ^ 1 * (p ^ m * c) :=
    exists_Ainf_eq_of_contraction {p ^ m * c} 0 1 h_amax h_frob _ rfl
  have ha_fixed : frobEnd a = a := (coe_inj _ BPlus).mp (by simp [← frobEnd_algebraMap, ha, hc])
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], algebraMap ℤ_[p] Ainf b = a :=
    exists_algebraMap_eq_of_frobenius_eq a (by rwa [← frobEnd_eq_frobenius])
  refine ⟨b / (p * p ^ m), (coe_inj _ BdR).mp ?_⟩
  -- after clearing the denominator this is the image of `ha` in `BdR`
  simpa [field, algebraMap_apply _ ℚ_[p] BdR b, NeZero.ne, ← algebraMap_apply] using
    congrArg (algebraMap BPlus BdR) ha

end New.Period

/-!
## Regularity of the period ring B

A chart (`New.Lift.Chart`) is a map `W(𝔽_q)⟦X⟧ → A_inf` with image `S = c.S`, sending `X` to
`z = c.z`. For `j : Γ → G_p`, `c.IsChartOf j` says that every `g` in `G_p` that fixes `θ(S)`
pointwise lies in `j Γ`. `c.extendToBPlus f` extends an `S`-linear map `f` of `A_inf` to `B⁺`,
linearly over `c.bicommutant`. `New.Period.localFieldOf Γ` is the subfield of `Q̄_p` fixed by `j Γ`,
and `New.Lift.WittFq f` is `W(𝔽_{p^f})`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

/-- If `(toGp s, 0)` is a Weil pair, that is, `toGp s` lies in inertia, then so is
`(toGp s⁻¹, 0)`. -/
lemma IsWeilPair.inv : IsWeilPair (toGp s) 0 → IsWeilPair (toGp s⁻¹) 0 := by
  simp [isWeilPair_zero_iff]

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.ThetaFamilyRigidity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_betaK _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta objects of PEL moduli problems, their pull-backs, and rigidity over local rings

The moduli problem for a PEL datum `D : New.PEL E` is studied through one family `New.ThetaFamily`.
An object is rigid if it satisfies a constancy and spanning condition over Noetherian local rings.
Over a local Noetherian ring, rigidity yields a criterion for points in the kernel of the
polarisation to vanish. It also yields the identification of objects related by compatible
homomorphisms.

## Main definitions and results

* `New.ThetaFamily`: an abelian scheme with `𝓞 E`-action, theta coordinates and level points.
* `New.ThetaObject`: a point of the base; its abelian scheme, bundle and level points are
  pull-backs.
* `New.ThetaObject.FullLevelStructure`, `New.ThetaObject.FullLevelStructure.exists_pullback`:
  trivialisations of all torsion, and their pull-back along a local homomorphism to `ℂ`.
* `New.ThetaObject.HasSpanningCoords`: constant functions and spanning coordinates on every
  pull-back to a Noetherian local ring; such an object is called rigid.
* `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero`: a criterion, in characteristic
  `l`, for a point in the kernel of the polarisation to be zero.
* `New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom`: for two objects with the same
  map `𝓞 E → B`, a homomorphism that respects the action, the pairing and the level points
  identifies them.

Notions from other files:
* `New.PEL.levelTorsion`: the level module: the O_E-submodule of (𝔸_f / Ô)^rank of elements killed
  by the level 𝔑.
* `New.Pic.pairing`: for c in Pic A and T-points x, y of A, the class
  ⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T.
* `New.Variety.IsSectionLift`: a map H⁰(L) → H⁰(L') that is pull-back along f followed by some
  isomorphism f^*L ≅ L'; `New.Variety.IsTranslationLift` is the case of a translation, L' = L.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily`,
`Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and `Lib.Shimura.IntegralModel.UniversalFamily`
for sources.
-/

noncomputable section

/-! ## Theta objects of a family and their pull-backs along base morphisms -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.Matrix _root_.Matrix _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.Pic

variable {E : Type} [Field E] [CMBase E] (D : PEL E)

variable {D} {S S' Z : Scheme} (b : S' ⟶ S) {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
  {X : ThetaFamily D Z τ} {R : Type} {K : Type} [CommRing R]

/-! ### Objects and their data -/

variable (x : ThetaObject X S) (y : ThetaObject X (Spec ⟨R⟩))

namespace ThetaObject

/-! ### Pull-backs of objects -/

/-! ### Objects over a ring: full structures and logarithms on infinitesimal points -/

/-- The properties of a logarithm at one point. Here `ω` maps the `C`-points of `y.groupScheme` to
`C` for all rings `C`, `x` is a `C`-point, `ψ : C → C'` is a ring map and `b` is an integer.
`New.ThetaObject.IsTangentLog` asks these properties when `ψ` is onto with square-zero kernel and
`x` vanishes modulo that kernel. -/
structure IsTangentLogAt (b : ℤ)
    (ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C)
    {C C' : CommRingCat} (ψ : C ⟶ C') {t : Spec C ⟶ Spec ⟨R⟩} (x : Over.mk t ⟶ y.groupScheme) :
    Prop where
  /-- `ω` turns `c •` into multiplication by `y.baseHom c`. -/
  map_smul (c : 𝓞 E) : ω (c • x) = preimage t (y.baseHom c) * ω x
  /-- A zero of `ω` is killed by `star β - b`. -/
  smul_eq_zero_of_eq_zero : ω x = 0 → (Star.star D.β - b) • x = 0
  /-- `ω` is additive on the points that vanish modulo the kernel of `ψ`. -/
  map_add ⦃x' : Over.mk t ⟶ y.groupScheme⦄ : IsInfinitesimal ψ x' → ω (x + x') = ω x + ω x'
  /-- The value of `ω` lies in the kernel of `ψ`. -/
  infinitesimal : ψ (ω x) = 0
  /-- `ω` commutes with a change of rings `χ : C → C₁`. -/
  naturality ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃t₁ : Spec C₁ ⟶ Spec ⟨R⟩⦄
    (a : Over.mk t₁ ⟶ Over.mk t) : a.left = Spec.map χ → ω (a ≫ x) = χ (ω x)

/-- `ω` is a logarithm of `y` along the line of the signature for `b`: it satisfies
`New.ThetaObject.IsTangentLogAt` at every point that vanishes modulo a square-zero kernel. -/
def IsTangentLog (b : ℤ)
    (ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C) : Prop :=
  ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ Spec ⟨R⟩⦄
    ⦃x : Over.mk t ⟶ y.groupScheme⦄, IsInfinitesimal ψ x → y.IsTangentLogAt b ω ψ x

variable [IsLocalRing R] {y}

/-- Let `y` be an object of the family over a local ring `R` such that the ring map
`y.baseHom : 𝓞 E → R` induced by `y` kills `β - b` for an integer `b`. Then `y` has a logarithm
along the line of the signature for `b` (`New.ThetaObject.IsTangentLog`), the line of the Lie
algebra that contains the image of `star D.β - b` (field `signature` of the family). This is a map
`ω` that sends, for every ring `C` and every `t : Spec C ⟶ Spec R`, each `C`-point over `t` of the
group scheme `y.groupScheme` to an element of `C`, and that satisfies
`New.ThetaObject.IsTangentLogAt` at every point that vanishes modulo a square-zero kernel. -/
lemma exists_isTangentLog {b : ℤ} (hb : y.baseHom (D.β - b) = 0) :
    ∃ ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C,
      y.IsTangentLog b ω := by
  -- In coordinates `z` at `0` the matrix of `star β - b` is `baseHom (β - b) • 1 + Y ξᵀ`, and
  -- `baseHom (β - b) = 0` by `hb`: its image lies on the line of `Y`. So
  -- `tangentCoords z ((star β - b) • x)` is a multiple of `Y`, determined by its coordinate `k`
  -- (`Y k` is a unit): this is `ω x`. Every `m c` acts on `Y` by `baseHom c` (`hY_eigen`).
  obtain ⟨V, z, m, ⟨h_chart, h_jac⟩, Y, ξ, k, hY_unit, hY_eigen, h_rank_one⟩ := X.signature b y
  -- `p t` carries points of `y.groupScheme` to points of `X.total`, where the chart lives.
  let p {C} (t : Spec C ⟶ Spec ⟨R⟩) : (Over.mk t ⟶ y.groupScheme) ≃ₗ[𝓞 E] Over.mk (t ≫ y) ⟶
    X.total :=
    y.isGroupBaseChange.pointEquiv
  refine ⟨fun _ t x ↦ tangentCoords z (p t ((star D.β - b) • x)) k, fun C C' ψ _ t x hx ↦ ?_⟩
  -- `IsInfinitesimal ψ x` unfolds to an equation `… = 0`, which the linear equivalence `p t` keeps.
  have h_tiny_p {x} : IsInfinitesimal ψ x → IsInfinitesimal ψ (p t x) := (p _).map_eq_zero_iff.2
  -- `0` lies in the chart; on infinitesimal points `tangentCoords z` is additive and turns `a • ·`
  -- into the matrix `m a` (`h_linear`).
  obtain ⟨h_zero_mem, h_linear⟩ := h_jac (map_preimage t =≫ _)
  have h_tiny : IsInfinitesimal ψ ((star D.β - b) • p t x) := (h_tiny_p hx).smul _
  obtain ⟨s, h_on_line⟩ :
      ∃ s : C, ∀ i, tangentCoords z ((star D.β - b) • p t x) i = preimage t (Y i) * s := by
    refine ⟨∑ j, preimage t (ξ j) * tangentCoords z (p t x) j, fun i ↦ ?_⟩
    simpa [eq_add_of_sub_eq h_rank_one, mulVec_apply_eq_sum, hb, ← baseHom.eq_1, mul_assoc,
      vecMulVec, ← Finset.mul_sum] using congrFun ((h_linear (h_tiny_p hx)).1 (star D.β - b)) i
  refine
    { map_smul := fun c ↦ ?_
      smul_eq_zero_of_eq_zero := fun h_log_zero ↦ (p t).injective ?_
      map_add := fun x' hx' ↦ by simp [h_linear h_tiny, (h_tiny_p hx').smul]
      infinitesimal := by simp [h_chart.map_tangentCoords_eq_zero h_zero_mem h_tiny]
      naturality := fun C₁ χ t₁ a ha ↦ ?_ }
  · -- `c` acts on the line of `Y` by `baseHom c`
    have h_eigen_k :
        preimage t ((m c *ᵥ Y) k) * s = preimage t (y.baseHom c) * (preimage t (Y k) * s) := by
      simp [hY_eigen c, baseHom, mul_assoc]
    simpa [smul_comm _ c, h_linear h_tiny, h_on_line, mulVec_apply_eq_sum, Finset.sum_mul,
      mul_assoc] using h_eigen_k
  · -- `Y k` is a unit, so all coordinates vanish, and an infinitesimal point is determined by them.
    have h_k : preimage t (Y k) * s = 0 := by simpa [h_on_line] using h_log_zero
    have hs : s = 0 := (hY_unit.map _).mul_right_eq_zero.mp h_k
    simp [h_chart.eq_zero_of_tangentCoords_eq_zero h_zero_mem h_tiny, h_on_line, hs, funext_iff]
  · -- the tangent coordinates commute with the change of rings `χ`
    have h_comp : tangentCoords z ((map y).map a ≫ ((star D.β - b) • p t x)) =
        χ ∘ tangentCoords z ((star D.β - b) • p t x) :=
      IsEtaleChart.tangentCoords_comp h_zero_mem h_tiny ((map y).map a) ha
    -- `using!`: the two sides agree only after unfolding `Over.map` and `pointEquiv`
    simpa using! congrFun h_comp k

/-- The five properties of a logarithm (`New.ThetaObject.exists_isTangentLog`) as one conjunction:
(a) equivariance, (b) kernel, (c) additivity, (d) infinitesimal values, (e) naturality. -/
lemma exists_tangent_log {b : ℤ} (hb : y.baseHom (D.β - b) = 0) :
    ∃ ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec ⟨R⟩⦄, (Over.mk t ⟶ y.groupScheme) → C,
      ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄
          ⦃x : Over.mk t ⟶ y.groupScheme⦄,
      IsInfinitesimal ψ x →
      (∀ c : 𝓞 E, ω (c • x) = preimage t (y.baseHom c) * ω x) ∧
      (ω x = 0 → (Star.star D.β - b) • x = 0) ∧
      (∀ ⦃x' : Over.mk t ⟶ y.groupScheme⦄, IsInfinitesimal ψ x' → ω (x + x') = ω x + ω x') ∧
      ψ (ω x) = 0 ∧
      ∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃t₁ : Spec C₁ ⟶ Spec (CommRingCat.of R)⦄
          (a : Over.mk (t₁ : Spec C₁ ⟶ Spec ⟨R⟩) ⟶ Over.mk t),
        a.left = Spec.map χ →
        ω (a ≫ x) = χ (ω x) := by
  refine (exists_isTangentLog hb).imp fun ω h_log C C' ψ _ t x hx ↦ ?_
  obtain ⟨h_smul, h_zero, h_add, h_inf, h_nat⟩ := h_log hx
  exact ⟨h_smul, h_zero, h_add, h_inf, h_nat⟩

end ThetaObject

end New

/-! ## Rigid objects; the theta structure of an object over a local ring -/

/-!
## Consequences of rigidity: the polarisation kernel and compatible maps

Two consequences of rigidity for objects of a family `New.ThetaFamily` of abelian schemes embedded
by theta coordinates, over a local noetherian ring.

For a class `c`, `c.atPoint y` is `y^* c`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

section NormsAndFamily

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

universe u

section Congruence

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {m k : ℕ}

/-- A ring map `σ` is a reduction modulo `m / k` if it kills every `x` with `k x ∈ m R`. Then a
congruence `a ≡ b` modulo `m / k` implies `σ a = σ b`; `exists_isReductionMod` gives a `σ` for which
the converse holds. -/
def IsReductionMod (σ : R →+* S) (m k : ℕ) : Prop :=
  ∀ x y : R, k • x = m • y → σ x = 0

end Congruence

section Family

variable {J R R' : Type*} [Fintype J] [DecidableEq J] [Ring R] [Ring R'] {σ : R →+* R'}
  {Γ : J → Type*} [∀ j : J, Group (Γ j)] [∀ j : J, Fintype (Γ j)]

/-- The product `x ↦ ∏ x j` of elements `x j ∈ 𝒜 j` of pairwise commuting subrings of `R`. -/
noncomputable def commutingProd {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) : (∀ j : J, 𝒜 j) →* R :=
  MonoidHom.noncommPiCoprod (fun j ↦ (𝒜 j).subtype.toMonoidHom)
    fun i j hij a b ↦ h𝒜 i j hij a a.property b b.property

/-- The coefficient `∏_{j ∈ S} ∂ j ∏_{j ∉ S} Nm j` of `∏_{j ∈ S} α j` in the family
`∏ (Nm j + α j ∂ j)` in commuting variables `α j`, where `Nm j` and `∂ j = der j` lie in the `j`-th
of the pairwise commuting subrings `𝒜 j`. -/
noncomputable def familyCoeff {𝒜 : J → Subring R}
    (h𝒜 : ∀ i j : J, i ≠ j → ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, Commute a b) (Nm der : ∀ j : J, 𝒜 j)
    (S : Finset J) : R :=
  commutingProd h𝒜 (S.piecewise der Nm)

end Family

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.SpecialLinearGroup _root_.Matrix.SpecialLinearGroup

namespace New.Patching

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

open scoped _root_.Classical in
/-- The reduction of a unit of `O_w` as a unit of the residue field, and `1` for the other elements
of `E_w`. -/
noncomputable def residueUnit (x : LocField w) : (ResField w)ˣ :=
  if h : IsUnit (residueOrZero x) then h.unit else 1

/-- The reduction of `g ∈ GL_N(O_w)` lies in a subgroup `H` if and only if `g` lies in the open
subgroup `residuePreimage P H hP`, for any property `P` that describes the preimage of `H`. -/
lemma reduceGL_mem_iff_mem_residuePreimage {N : ℕ} {P : GL (Fin N) (LocField w) → Prop}
    {H : Subgroup (GL (Fin N) (ResField w))}
    {hP : ∀ k : localIntGL (Fin N) w, reduceGL k ∈ H ↔ P k} {g : localIntGL (Fin N) w} :
    reduceGL g ∈ H ↔ (g : GL (Fin N) (LocField w)) ∈ residuePreimage P H hP :=
  (hP g).trans (and_iff_right g.property).symm

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]

variable {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

/-- The weighted norm `∑ f (c g) ρ g` for a homomorphism `c : Γ → ℤ/m`, as an additive function of
the weight `f : ℤ/m → ℤ`. The weight `1` gives the norm; the weight `valMinAbs`, which lifts
`ℤ/m` to `ℤ`, gives the logarithm of `c`. -/
def weightedSum (c : Γ →* Multiplicative (ZMod m)) : (ZMod m → ℤ) →+ R :=
  .mk' (fun f ↦ ∑ g : Γ, f (c g).toAdd • ρ g) (by simp [add_smul, sum_add_distrib])

open scoped _root_.Classical in
/-- The sum `∑ ρ h` over the fixed representatives `h` of `Γ / H`, namely the elements `η.out` that
`Quotient.out` chooses in the cosets `η`. -/
noncomputable def cosetNorm (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out

open scoped _root_.Classical in
/-- The sum `∑ ρ h⁻¹` over the fixed representatives `h` of `Γ / H`. A sum `∑ f p ρ p` over `H`,
times this sum, is the sum over `Γ` in which `ρ (p h⁻¹)` has the weight `f p`. -/
noncomputable def cosetNormInv (H : Subgroup Γ) : R := ∑ η : Γ ⧸ H, ρ η.out⁻¹

/-- The derivative `∂ = -(∑ ρ h) B(valMinAbs) (∑ ρ h⁻¹)` attached to an additive map `B` on weights
`ℤ/m → ℤ`, where `h` runs over the fixed representatives of `Γ / H`. For the weighted norm `B` of a
homomorphism `a : H → ℤ/m`, the middle factor is the logarithm of `a`. -/
noncomputable def cosetDerivative (H : Subgroup Γ) (B : (ZMod m → ℤ) →+ R) : R :=
  -(cosetNorm ρ H * B valMinAbs * cosetNormInv ρ H)

/-- The element `p ∈ H` with `g x = h p`, where `h` is the fixed representative of the coset
`g x H`. -/
noncomputable def cosetComponent (H : Subgroup Γ) (g x : Γ) : H :=
  ⟨(g • x : Γ ⧸ H).out⁻¹ * (g * x), QuotientGroup.eq.1 (g • x : Γ ⧸ H).out_eq⟩

end New.Patching

end Logarithms
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.GramSection
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gram section γ_Z of the frame Gram matrix map on the unitary group G₁

For `γ` in the unitary group `New.Shape.G₁`, let `Z(γ) = New.realFrameGram γ = Fᴴ J₁ γ F` be the
matrix of products of the frame `F = (e₁, …, e_ϱ, z)` with its translate by `γ`. Let
`Ω = New.Shape.openCell` be the open set of invertible `Z` for which `ξ(Z) = invCorner Z`, the last
diagonal entry of `Z⁻¹`, has absolute value less than `1`. The file writes down an explicit matrix
`γ_Z` for `Z ∈ Ω` and proves that it is real differentiable with polynomial bounds.

## Main definitions and results

* `New.RealPlace.sectionMatrix`: a matrix in two variables `Z`, `W`, equal to `γ_Z` at `W = Zᴴ`.
* `New.RealPlace.differentiableAt_sectionMatrix`,
  `New.RealPlace.norm_sectionMatrix_le_and_norm_fderiv_le`: the matrix is real differentiable in
  `Z`, with polynomial bounds for it and its derivative.
  `New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le` asks for bounds at the point `Z` only.
* `New.RealPlace.gramSection`: on `Ω` the matrix is an isometry of `J₁`
  (`New.RealPlace.sectionMatrix_isometry`), so it is the matrix of an
  element `γ_Z` of `G₁` (`New.RealPlace.coe_gramSection`).
* `New.RealPlace.measurable_gramSection`: the section is measurable.
* `New.RealPlace.realFrameGram_gramSection`: `Z(γ_Z) = Z` for `Z ∈ Ω`.
* `New.RealPlace.exists_eq_mul_gramSection_mul`: by Witt's theorem, `Z(γ) = Z ∈ Ω` determines `γ` up
  to factors `unipotentOf q * embedH k`, which fix the frame, on both sides.

Notions from other files:
* `New.Shape.BesselIndex`: the index set of the basis `e₁, …, e_ϱ`, `x_k` (`k ∈ κ`), `z`,
  `e*₁, …, e*_ϱ`; `k₀ = New.Shape.k₀` is a distinguished index in `κ`.
* `New.Shape.J₁`: the Gram matrix of the hermitian form defining `G₁`, with `ϱ` hyperbolic pairs
  `e_a, e*_a`, the identity on the span `X₀` of the `x_k` (`k ∈ κ`), and `h(z, z) = -1`.
* `New.Shape.frameCols`, `New.Shape.dualFrameCols`: the matrices `F` and `F'` whose columns are the
  basis vectors `(e₁, …, e_ϱ, z)` and `(e*₁, …, e*_ϱ, x_{k₀})`.
* `New.Shape.FrameMatrix`: the complex `(ϱ+1) × (ϱ+1)` matrices; `New.Shape.top` is the last index.
-/

noncomputable section

/-!
## The matrix γ_Z on Ω and bounds for it and its derivative

The matrices have a second argument `W`, and `γ_Z` is the value at `W = Zᴴ`. Norms of matrices are
`L²` operator norms.
-/

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin _root_.Metric _root_.Real _root_.Complex _root_.Function.Complex _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Shape

variable {𝔰 : Shape}

/-- Z lies in Ω (`New.Shape.openCell`), and ‖Z⁻¹‖, ‖Z‖ (operator norms) and 1/ν(Z) are at most P,
where ν(Z)² = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹. -/
structure IsBoundedInCell (Z : 𝔰.FrameMatrix) (P : ℝ) : Prop where
  /-- The matrix lies in Ω. -/
  mem_openCell : Z ∈ 𝔰.openCell
  /-- The inverse has operator norm at most P. -/
  norm_inv_le : ‖Z⁻¹‖ ≤ P
  /-- The matrix has operator norm at most P. -/
  norm_le : ‖Z‖ ≤ P
  /-- The number 1/ν(Z) is at most P. -/
  inv_sqrt_oneSubNormSqInvCorner_le : (√(oneSubNormSqInvCorner Z))⁻¹ ≤ P

/-- The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}),
Y = `New.RealPlace.sectionCoeff Z W` and s = (1 − ξ(Z) ξ(W))^{1/2}, ξ = `invCorner`. For Z in Ω
and W = Zᴴ the first factor is the family F^∨(Z) dual to F, and the columns of F^∨(Z)·Z are the
images of the frame under γ_Z. The rows are indexed by the basis e_a, x_i (i in κ), z, e*_a
(`BesselIndex`), and k₀ = `𝔰.k₀` is the distinguished index in κ. -/
def sectionFrame (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  (𝔰.frameCols * sectionCoeff Z W +
      𝔰.dualFrameCols * diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner W).sqrt) * Z

/-- The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with F the
frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), S = `New.RealPlace.sectionFrame Z W`,
Y = `New.RealPlace.sectionCoeff` and s = (1 − ξ(Z) ξ(W))^{1/2}, ξ = `invCorner`. For Z in Ω and
W = Zᴴ it is the matrix of γ_Z, and s = ν(Z). In that case it sends F to F^∨(Z)·Z and F^∨(Zᴴ) to
F·(Zᴴ)⁻¹, and it fixes the x_i with i ≠ k₀; here F^∨(Z) = F·Y(Z, Zᴴ) + F'·diag(1, …, 1, s) is dual
to the frame. Rows and columns are indexed by the basis e_a, x_i (i in κ), z, e*_a (`BesselIndex`),
and k₀ = `𝔰.k₀` is the distinguished index in κ. -/
def sectionMatrix (Z W : 𝔰.FrameMatrix) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ +
    ((𝔰.frameCols * W⁻¹ - sectionFrame Z W * sectionCoeff W Z) *
      diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner W).sqrt⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

/-! ### The open set `Ω` -/

/-! ### Differentiability -/

/-! ### Bounds -/

/-! ## The Gram section and double cosets over the open cell -/

open _root_.GRHReadable.New.IsHermitianInvolution

/-- Let `C` be a matrix with orthonormal columns, its rows indexed by the basis `e_a`, `x_i`, `z`,
`e*_a` (`BesselIndex`). Then `actOnCols C A = 1 - C Cᴴ + C A Cᴴ`, which acts by `A` on the span of
the columns and fixes its orthogonal complement, is compatible with congruence:
`(actOnCols C A)ᴴ * actOnCols C J * actOnCols C A = actOnCols C (Aᴴ J A)`. -/
theorem conjTranspose_actOnCols_mul_mul {m : Type} [Fintype m] [DecidableEq m]
    {C : Matrix 𝔰.BesselIndex m ℂ} (hC : Cᴴ * C = 1) (A J : Matrix m m ℂ) :
    (actOnCols C A)ᴴ * actOnCols C J * actOnCols C A = actOnCols C (Aᴴ * J * A) := by
  simp [actOnCols, mul_mul_eq_of_mul_eq hC, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul]

/-- For `Z ∈ 𝔰.openCell`, the matrix `sectionMatrix Z Zᴴ`, which is the matrix of γ_Z, preserves the
hermitian form with Gram matrix `𝔰.J₁`: `Mᴴ * 𝔰.J₁ * M = 𝔰.J₁`. -/
theorem sectionMatrix_isometry {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    (sectionMatrix Z Zᴴ)ᴴ * 𝔰.J₁ * sectionMatrix Z Zᴴ = 𝔰.J₁ := by
  -- All happens in the span of the orthonormal columns `C = (F | F')`, where the form has the
  -- matrix `J`. There `sectionMatrix Z Zᴴ` acts by `y * x⁻¹`. The columns of `x` are `F Z⁻¹` and
  -- the family dual to `F` for `Zᴴ`; those of `y` are the family dual to `F` for `Z` and `F Zᴴ⁻¹`
  -- (the second halves times `Δ`). The two have the same Gram matrix.
  let ι : Type := Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)
  let C : Matrix 𝔰.BesselIndex ι ℂ := fromCols 𝔰.frameCols 𝔰.dualFrameCols
  let J : Matrix ι ι ℂ := Cᴴ * 𝔰.J₁ * C
  let Δ : 𝔰.FrameMatrix := diagLast (√(oneSubNormSqInvCorner Z))⁻¹
  let x : Matrix ι ι ℂ := fromBlocks Z⁻¹ (sectionCoeff Zᴴ Z * Δ) 0 (1 : 𝔰.FrameMatrix)
  let y : Matrix ι ι ℂ :=
    fromBlocks (sectionCoeff Z Zᴴ) (Zᴴ⁻¹ * Δ) (diagLast √(oneSubNormSqInvCorner Z))
      (0 : 𝔰.FrameMatrix)
  have hdet : det Z ≠ 0 := (mem_openCell.1 hZ).1
  have hν_pos : 0 < oneSubNormSqInvCorner Z := oneSubNormSqInvCorner_pos hZ
  have hC : Cᴴ * C = 1 := by
    have h_symm (i j : Fin 𝔰.ϱ) : (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 := by lia
    simpa [ι, C, ← ext_iff, inclMatrix, Matrix.one_apply, Matrix.mul_apply, forall_fin_succ',
      Fin.ne_of_gt] using h_symm
  have hJ : 𝔰.J₁ = actOnCols C J := by
    simp [ι, C, J, ← ext_iff, splitGram, middleGram, actOnCols, inclMatrix, Matrix.one_apply,
      Matrix.mul_apply, sum_univ_castSucc]
  have h_sec : sectionMatrix Z Zᴴ = actOnCols C (y * x⁻¹) := by
    simp [ι, x, y, C, Δ, inv_fromBlocks_zero₂₁_of_isUnit_iff, hZ, hdet, sectionMatrix, sectionFrame,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks, inclMatrix,
      diagLast, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, actOnCols,
      fromCols_mul_fromRows, isUnit_iff_isUnit_det, fromBlocks_multiply, Matrix.mul_add]
    abel
  have hν_sq : (oneSubNormSqInvCorner Z : ℂ) =
      1 - starRingEnd ℂ (Z⁻¹ (last 𝔰.ϱ) (last 𝔰.ϱ)) * Z⁻¹ (last 𝔰.ϱ) (last 𝔰.ϱ) := by
    simp [oneSubNormSqInvCorner, invCorner, conj_mul']
  have h_gram : yᴴ * J * y = xᴴ * J * x := by
    -- Entry by entry these are polynomial identities in the entries of `Z⁻¹`, given `hν_sq`.
    simp [ι, x, y, J, C, Δ, ← ext_iff, sectionCoeff, map_ofNat, ← ofReal_pow, hν_pos.le,
      hν_pos.ne', ← conjTranspose_nonsing_inv, field, diagLast,
      Matrix.mul_sub, Matrix.mul_assoc, Matrix.sub_mul, fromBlocks_conjTranspose, inclMatrix,
      splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply, sum_univ_castSucc,
      diagonal_apply, forall_fin_succ', Fin.ne_of_gt]
    grind
  have h_iso : (y * x⁻¹)ᴴ * J * (y * x⁻¹) = J :=
    calc _ = x⁻¹ᴴ * (yᴴ * J * y) * x⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (x * x⁻¹)ᴴ * J * (x * x⁻¹) := by simp only [h_gram, conjTranspose_mul x, Matrix.mul_assoc]
      _ = J := by simp [mul_nonsing_inv x (by simp [ι, x, hdet])]
  rw [h_sec, hJ, conjTranspose_actOnCols_mul_mul hC, h_iso]

open scoped _root_.Classical in
/-- The section `γ_Z`. For `Z ∈ Ω` it is the element of `G₁` whose matrix is `sectionMatrix Z Zᴴ`
(see `New.RealPlace.coe_gramSection`). Off `Ω` it is the identity. -/
noncomputable def gramSection (Z : 𝔰.FrameMatrix) : 𝔰.G₁ :=
  U.of isUnit (if Z ∈ 𝔰.openCell then sectionMatrix Z Zᴴ else 1) <| by
    split_ifs with hZ
    · exact sectionMatrix_isometry hZ
    · simp

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.MeanValue
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The mean value inequality over the Gram matrix of two frames

Let `G₁` be the real unitary group `New.Shape.G₁`, `e = (e₁, …, e_ϱ, z)` its frame, `R°` the fixer
of the frame, the product of the unipotent group `𝖴⁰ = New.Shape.Form.besselU0` and the compact
group `H = U(κ)`, and `γ_Z = New.RealPlace.gramSection Z` the section of the map that sends `γ` to
the matrix `Z` of the products of `e` with `γ e`, over the open set `Ω = New.Shape.openCell` of the
invertible `Z` whose inverse has last diagonal entry of absolute value less than `1`.

On the frames `y = γ e` the fibre measure of the Gram map is compared with Haar measure in
`New.LeGramFibre.mconv_fixerHaar_le`. This file bounds the same fibre measure from below, by `dZ`
times a measure on the frames whose products with `e` form the matrix `Z`. Such a frame is `y' Z`
with `y'` dual to `e`. The first `ϱ` vectors of `y'` are moved by `𝖴⁰`, and the part of the last one
in `X₀ = ℂ ^ κ` runs over a sphere.

One can find the measure on the frames over `Z` by letting both frames vary and dividing two
equalities of fibre measures, the one on pairs of frames, which are tuples of `2 (ϱ + 1)` vectors
with an invertible Gram matrix, by the one on frames. Here a fibre measure enters only through the
relation of being at most it (`New.LeFibreMeasure`); the measure over `Z` is computed directly in
coordinates as a lower bound, and the fibre measure on frames is used as an upper bound.

* `New.RealPlace.lintegral_eq_lintegral_sphereMass_mul_dualFrameOfGram`: Lebesgue measure on the
  tuples dual to the frame, in terms of their Gram matrix and of `R°`.
* `New.RealPlace.leGramFibre_gramSectionMeasure`: the law of `s γ_Z e`, with a density proportional
  to `New.RealPlace.gramDiscReal Z ^ (|κ| - 1)`, is at most the fibre measure.
* `New.RealPlace.lintegral_gramSection_le`: the mean value inequality for the integral of
  `f (s' γ_Z s)` over `s, s'` in `R°` and `Z` in `Ω`.

Notions from other files:
* `fixerHaar 𝔰`: the measure `du dh` on `R°`, with `u = unipotentOf q` for Lebesgue measure `dq` and
  `embedH h` for the Haar probability measure `dh` on `U(κ)`.
* `frameCols`, `dualCols`, `isotropicCols`, `definiteCols`, `freeCols`: the matrices with the
  columns `(e₁, …, e_ϱ, z)`, `e*_b`, `e_b`, `x_i`, and `(e_b, x_i)` respectively.
* `J₁`: the hermitian form on the space with the basis `e_b, x_i, z, e*_b`, which pairs `e_b` with
  `e*_b`, is the identity on `X₀` and is `-1` at `z`.
* `top`, `k`, `k₀`: the last index of the frame, the number `|κ|` and a chosen element of `κ`.
* `embedH h`: the element of `G₁` that acts by `h` on `X₀` and fixes the other basis vectors.
* `hermOfReal t`: the hermitian matrix with the real coordinates `t`.

## Relation to the literature

Part of the bound on the open cell for the Bessel integrals at a real place; see
`New.Spanning.Bessel.FillingData`. For fibre measures of the Gram map compare Siegel, Über die
analytische Theorie der quadratischen Formen, Ann. of Math. 36 (1935).
-/

noncomputable section

namespace New.RealPlace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Shape _root_.ENNReal _root_.Complex _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### The measure on the fixer of the frame -/

/-! ### Tuples dual to the frame -/

/-! ### The fibre measure on frames, over the matrix of products with the standard frame -/

/-- The measure on `G₁` that is the law of `s γ_Z`, for `Z` in the open cell and `s` in the fixer
`R°` of the frame, under `dZ ds` with the density `2 ^ (-ϱ) π ^ k 𝗀(Z) ^ (k - 1) / (k - 1)!`. Here
`γ_Z = New.RealPlace.gramSection Z` and `𝗀 = New.RealPlace.gramDiscReal`. -/
def gramSectionMeasure (𝔰 : Shape) : Measure 𝔰.G₁ :=
  (((volume.restrict 𝔰.openCell).prod (fixerHaar 𝔰)).withDensity
      fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ ENNReal.ofReal
        (sphereDensity 𝔰.k 1 / 2 ^ (𝔰.ϱ + 1) * gramDiscReal p.1 ^ (𝔰.k - 1))).map
    fun p : 𝔰.FrameMatrix × 𝔰.G₁ ↦ p.2 * gramSection p.1

end New.RealPlace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.SobolevBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding bounds over G₁ and the L² bound at the section γ_Z via Sobolev

`New.Shape.G₁` is the complex unitary group of the shape `𝔰`, with index set
`New.Shape.BesselIndex`. `𝖴 = New.Shape.Form.besselU` is its Bessel unipotent group, and
`𝖴⁰ = New.Shape.Form.besselU0` is the subgroup of `𝖴` fixing the frame e₁, …, e_ϱ, z; their Haar
measures are `New.Shape.besselHaar` and `New.Shape.besselHaar₀`. An unfolding inequality bounds
suitable integrals over `G₁` by integrals over `𝖴∖G₁`. An `L²` bound on the quotient `𝖴∖G₁` for
convolutions, the hypothesis `New.RealPlace.HasSchurBound`, then gives an `L²` bound on a bounded
part of the orbit of the section `γ_Z = New.RealPlace.gramSection Z`, at the price of a power of a
size bound `P`.

## Main definitions and results

* `New.lintegral_mul_le_of_frameMatrix_le`: the unfolding bound on `G₁`.
* `New.RealPlace.HasDerivWords`: families that behave like iterated right derivatives on `G₁`.
* `New.RealPlace.lintegral_gramSection_integral_le`: the bound for the convolution at `γ_Z (u h)⁻¹`,
  integrated over `h ∈ U(κ)` and the `u ∈ 𝖴⁰` with `‖u‖ ≤ P ^ 20`. Sobolev's inequality on a small
  cube at `Z` (`New.sobolev_trace_cube`) replaces the value at `Z` by mean squares of derivatives,
  which are bounded by integrals over `𝖴∖G₁`.

Notions from other files:
* `New.Shape.Form.besselS`: the Bessel subgroup, generated by `𝖴` and by the image of `U(κ)` under
  `New.RealPlace.embedH`.
* `New.besselQuotMeasure`: the measure on `G₁` that integrates a `𝖴`-invariant function over
  `𝖴∖G₁`.
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|², D_ϱ the leading principal minor of order
  ϱ. In the coordinates `γ_Z` Haar measure has density at least c_G 𝗀(Z)^{|κ|−1}, with
  c_G = `New.Shape.openCellConst` (`New.RealPlace.lintegral_gramSection_le`).
* `New.realFrameGram`: for y in `G₁`, the matrix of hermitian products of the frame vectors with
  their images under y; it sends `γ_Z` to Z when Z lies in the open cell Ω = `New.Shape.openCell`.
* `New.RealPlace.IsBoundedInCell Z P`: Z lies in Ω, and ‖Z⁻¹‖, ‖Z‖ and (1 − |ξ|²)^{−1/2} are at
  most P, where ξ is the last diagonal entry of Z⁻¹.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

/-!
## An unfolding bound over G₁ for suitable weights

`New.frameMatrix` is the block of a matrix on the frame; the entries of that block above the
diagonal are coordinates on 𝖴⁰∖𝖴.
-/

section SobolevCell

open _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Matrix.Norms.L2Operator _root_.Real

/-- The index set of the real coordinates on the complex matrices of size `ϱ + 1`: the index
`(0, a, b)` stands for the real part of the entry `(a, b)`, and `(1, a, b)` for its imaginary
part. -/
abbrev New.Shape.FrameCoord (𝔰 : Shape) : Type := Fin 2 × Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1)

/-- The positions `(a, b)` of the entries of a matrix in `G₁`; they index the matrix units. -/
abbrev New.Shape.EntryIndex (𝔰 : Shape) : Type := 𝔰.BesselIndex × 𝔰.BesselIndex

/-- The product of the Haar measures of `U(κ)` and `𝖴⁰ = besselU0`, times the constant
`openCellConst * c ^ (|κ| - 1)`. The constant is the lower bound of `lintegral_gramSection_le` for
the density of Haar measure of `G₁`, in the coordinates of the open cell, at a matrix `Z` with
`gramDiscReal Z = c`. -/
noncomputable def New.Shape.fixerMeasure (𝔰 : Shape) (c : ℝ) :
    Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) :=
  ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) • volume.prod 𝔰.besselHaar₀

/-- The pairs `(h, u)` in `U(κ) × 𝖴⁰`, `𝖴⁰ = besselU0`, such that `u` has operator norm at most
`R`. -/
def New.Shape.fixerBall (𝔰 : Shape) (R : ℝ) :
    Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0) :=
  {ω | ‖(ω.2 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R}

/-- The family `V` of functions on `G₁`, indexed by the words in an alphabet `L`, behaves like the
iterated right derivatives of `V []`: along a curve `γ` in `G₁` with `γ' = γ X` and `‖X‖ ≤ C` near
`t`, the function `V w ∘ γ` is differentiable at `t`, with derivative of norm at most `Λ C` times
the sum over the letters `l` of the norms of `V (l :: w) (γ t)`. -/
def New.RealPlace.HasDerivWords {𝔰 : Shape} {I L : Type} [Fintype I] [Fintype L]
    (V : List L → 𝔰.G₁ → EuclideanSpace ℂ I) (Λ : ℝ) : Prop :=
  ∀ (w : List L) (γ : ℝ → 𝔰.G₁) (X : ℝ → Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (C t : ℝ),
    (∀ᶠ s : ℝ in nhds t,
      HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ s * X s) s ∧
        ‖X s‖ ≤ C) →
      ∃ v : EuclideanSpace ℂ I,
        HasDerivAt (fun s : ℝ ↦ V w (γ s)) v t ∧ ‖v‖ ≤ ∑ l : L, Λ * C * ‖V (l :: w) (γ t)‖

/-- The letters `((a, b), c, d)` that index the derivatives of a convolution on `G₁`: `(a, b)` is
the matrix unit along which the function is differentiated, and `c`, `d` select the entries of `y`
and `y⁻¹` that the weight gains. -/
abbrev New.Shape.ConvolutionDerivIndex (𝔰 : Shape) : Type :=
  (𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex

/-- The weight on `G₁` attached to a word, starting from `φ` at the empty word: the letter
`((a, b), c, d)` multiplies the weight at `y` by the entry `(a, d)` of `y⁻¹` and the entry `(c, b)`
of `y`, over `R ^ 2`. -/
noncomputable def New.RealPlace.convolutionWeight {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ) :
    List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ
  | [] => φ
  | ((a, b), c, d) :: i => fun y ↦ convolutionWeight R φ i y * (y⁻¹.val a d * y.val c b / R ^ 2)

end SobolevCell
end GRHReadable
end


