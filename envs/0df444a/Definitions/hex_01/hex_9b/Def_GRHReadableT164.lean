-- Prove2me | Definitions.hex_01.hex_9b.Def_GRHReadableT164
-- name    : GRHReadableT164
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:49:05.882267+00:00
-- url     : https://prove2.me/theorems/019bd432-e8cf-51ec-833c-fb721714e428
-- title:
--   Definitions bundle GRHReadableT164 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 47 declarations of that development: 4 definitions and 43 theorems. The definitions and types are `GRHReadable.New.Data.firstBlockLift`, `GRHReadable.New.Exchange.IsPeriodIdentity`, `GRHReadable.New.Exchange.LineValueFactors`, `GRHReadable.New.Exchange.SlicesVanishOutside`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.SiegelWeil.Tower.ConstantTerm`, `Lib.SiegelWeil.Tower.FiniteTateIntegral`, `Lib.SiegelWeil.Tower.LargeSideConstantTerm`, `Lib.SiegelWeil.Tower.RealConeIntegral`, `New.Determinant.Exchange.EquivariantDifference`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.RealVectors`, `New.Determinant.Exchange.RemovingPlanes`, `New.Determinant.Exchange.TheoremForPartners`, `New.OneLift.ComparisonOperator.ExchangeData`, `New.UpperBound.Objects.RowChain`, `New.UpperBound.Seesaw.AdmissibleCombinations`.
--
--   **Imports.** It imports the bundles `GRHReadableT144`, `GRHReadableT146`, `GRHReadableT147`, `GRHReadableT148`, `GRHReadableT150`, `GRHReadableT151` and `GRHReadableT152` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT174`, `GRHReadableT175`, `GRHReadableT195` and `GRHReadableT196`; the proof of `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_insert`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_b6.hex_51.Def_GRHReadableT146
import Definitions.hex_7b.hex_2a.Def_GRHReadableT147
import Definitions.hex_95.hex_de.Def_GRHReadableT148
import Definitions.hex_e0.hex_6e.Def_GRHReadableT150
import Definitions.hex_66.hex_09.Def_GRHReadableT151
import Definitions.hex_05.hex_81.Def_GRHReadableT152

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.ConstantTerm
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The constant term of a theta integral, unfolded along isotropic lines

The constant term, along an isotropic line of the source space `W'`, of the theta kernel and of the
theta integral over the unitary group of the target space.

* `New.Exchange.constTermAt`: the term of a rational vector of the target; it is 0 unless the vector
  is isotropic.
* `New.Exchange.hasSum_constTermAt`, `New.Exchange.integral_thetaIntegral_lineRadical`: the constant
  term of the theta kernel is the sum of these, and, if the kernel is bounded on the target group
  (`IsTargetBounded`), that of the theta integral is the integral of this sum over the target group.
* `New.Exchange.radicalSubgroup`, `New.Exchange.radicalHaar`: the radical of the stabiliser of a
  line of the target space and its Haar measure; `New.Exchange.lintegral_radicalHaar_conj_lineLevi`
  gives the module of conjugation by the Levi factor.
* `New.Exchange.exists_unfold_constant_term`: if the term of the zero vector vanishes and the
  integrand is integrable, the sum unfolds along the isotropic lines (one orbit, by Witt's theorem)
  to an integral in Iwasawa coordinates.

Throughout, `A : W'.Splitting W Unit` writes the source space `W'` as a hyperbolic plane plus `W`.
Where the target space is `V'`, it is split in the same way by `X : V'.Splitting V Unit`, and
`splittingLine X` is the isotropic line spanned by the vector `X.k`. The bracket `[U(V)]` denotes
the quotient of the adelic unitary group `G E t` of `V` by its rational points.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.radicalElement`, `New.Exchange.lineRadical`, `New.Exchange.lineLevi`:
  elements of the unipotent radical and of the Levi factor of the stabiliser of the isotropic line.
* `New.Space.Splitting.homSlice`: The term f[x], a datum on Hom(W, V), of a datum f on Hom(W', V)
  at the value x on k; θ(f) is the sum of the θ(f[x]) over rational x, and
  `New.Space.Splitting.thetaTerm` is θ((ω(g, h) f)[x]), with ω the Weil representation
  `New.pairWeil` of the pair.
* `New.pairTheta`, `New.Exchange.thetaIntegral`: the theta kernel θ(ω(g, h) f) and its integral
  over h in [U(V)].
* `New.Exchange.lineTerm`: for an adele ξ, the map `lineTerm A X true ξ` from data on Hom(W', V') to
  data on Hom(W, V) sends f to the zero term (the mean along the line of `X`) of the term
  f[ξ • X.k]; the model `false` does the same with the roles of the two lines exchanged.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Units _root_.MulAction _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Submodule _root_.Pointwise _root_.GRHReadable.Function _root_.Function _root_.Equiv _root_.GRHReadable.New.WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  (a b : AutChar E)

/-- The term of the rational vector `x` in the theta kernel at the point `lineRadical A q` of the
radical: the central coordinate `q.2` acts by the character `ψ (tr (xᴴ J x q.2))`, where `ψ` is the
standard additive character and `J` the Gram matrix of `V`, and `q.1` gives the point at which the
term `f[x] = A.homSlice V (V.x⁻¹ x) f` is evaluated. The matrices `V.x⁻¹` and `W.x⁻¹` pass to the
adelic coordinates in which the forms are the standard ones, `stdForm`; `matrixToVec` flattens a
matrix to a vector. The right side does not involve the characters `a`, `b`. -/
lemma thetaTerm_lineRadical (x : Matrix r Unit E) (f : 𝒮 (W'.hom V))
    (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :
    A.thetaTerm V a b f (lineRadical A q) x 1 =
      (stdAddChar E (q.2 * (xᴴ * V.J * x).map toAdele).trace : ℂ) *
        A.homSlice V (V.x⁻¹.val * x.map toAdele) f
          (matrixToVec (V.x⁻¹.val * x.map toAdele * (W.x⁻¹.val * q.1)ᴴ * stdForm E s)) := by
  -- `θ` is evaluation at `0`, and the Heisenberg operator `ϱ` translates the argument.
  rw [Splitting.thetaTerm, homSlice_radicalElement, gram_at_point_eq_map]
  simp [← mul_assoc, ← map_mul, theta_apply, rho_apply, Heisenberg.beta_zero_left]

/-- The term `constTermAt A x f` is the integral of the term of `x` in the theta kernel of `f` over
the whole radical modulo its rational points, for any automorphic characters `a` and `b`. -/
lemma constTermAt_eq_integral (x : Matrix r Unit E) (f : 𝒮 (W'.hom V)) :
    constTermAt A x f = ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      A.thetaTerm V a b f (lineRadical A q) x 1 ∂radicalMeasure := by
  classical
  -- The indicator of `xᴴ * V.J * x = 0` is the mean of the character `ψ (tr (xᴴ * V.J * x * z))`
  -- of `z`, so the left side is an integral over the product.
  have h_indicator : (if xᴴ * V.J * x = 0 then 1 else 0 : ℂ) =
      ∫ z : Matrix Unit Unit (𝔸 E), (stdAddChar E ((xᴴ * V.J * x).map toAdele * z).trace : ℂ)
        ∂(ratMatrices E Unit Unit).quotMeasure := by
    rw [← isDualFamily_ratMatrices.quotMean_eq_ite, ← average_quotMeasure_eq_quotMean _ volume
      (isDualFamily_ratMatrices.periodic _), average_eq_integral]
  rw [constTermAt, ← mul_boole, h_indicator, average_eq_integral, ← integral_prod_mul]
  congr with q
  simp [thetaTerm_lineRadical, trace_mul_comm q.2, mul_comm (stdAddChar E _ : ℂ)]

/-- The terms `constTermAt` of all rational vectors of `V` sum to the constant term of the theta
kernel of `f`, that is, to its integral over the radical of the stabiliser of the line of `A`
modulo rational points. -/
lemma hasSum_constTermAt {f : 𝒮 (W'.hom V)} :
    HasSum (fun x : r → E ↦ constTermAt A (replicateCol Unit x) f)
      (∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        pairTheta W' V a b f (lineRadical A q, 1) ∂radicalMeasure) := by
  -- Integrate the expansion `hasSum_theta_homSlice` of the theta kernel term by term.
  let bound (x : Matrix r Unit E) : ℝ :=
    ‖(W.hom V).θ‖ * ‖(A.homSource V).slice (toAdele ∘ uncurry x) f‖
  have h_summable : Summable bound :=
    (((A.homSource V).summable_norm_slice f).mul_left _).comp_injective uncurry_injective
  -- Up to a scalar of norm one, each term is a value of the function `slice x f`.
  have h_le (x : Matrix r Unit E) (q) : ‖A.thetaTerm V a b f (lineRadical A q) x 1‖ ≤ bound x := by
    rw [thetaTerm_lineRadical, norm_mul, Circle.norm_coe, one_mul, homSlice_eq_slice]
    exact norm_apply_le (W.hom V) _ _
  have h_expand (q) : HasSum (fun x : Matrix r Unit E ↦ A.thetaTerm V a b f (lineRadical A q) x 1)
      (pairTheta W' V a b f (lineRadical A q, 1)) :=
    A.hasSum_theta_homSlice V (pairWeil W' V a b (lineRadical A q, 1) f)
  let column : (r → E) ≃ Matrix r Unit E := piCongrRight fun _ ↦ (funUnique Unit E).symm
  change HasSum ((fun x : Matrix r Unit E ↦ constTermAt A x f) ∘ column) _
  simp_rw [column.hasSum_iff, constTermAt_eq_integral A a b]
  exact hasSum_integral_of_dominated_convergence (fun x _ ↦ bound x)
    (fun x ↦ by fun_prop [Splitting.thetaTerm]) (fun x ↦ .of_forall (h_le x))
    (.of_forall fun _ ↦ h_summable) (by simp) (.of_forall h_expand)

/-- The term of the zero vector is the theta functional of `Hom(W, V)` at the term of `f` at `0`. -/
lemma constTermAt_zero (f : 𝒮 (W'.hom V)) :
    constTermAt A 0 f = θ (W.hom V) (A.homSlice V 0 f) := by
  simp [constTermAt, Splitting.thetaTerm, homSlice_radicalElement, matrixToVec_zero,
    Heisenberg.Rep.rho_zero_apply, theta_apply]

/-- For `ξ ≠ 0`, the term of the rational vector `ξ • X.k` on the isotropic line of `X` in the
constant term along the line of `A` (`constTermAt A`, defined as the mean of its theta term over the
radical) equals the theta functional of `Hom(W, V)` at `lineTerm A X true ξ f`. That is the
translate of `f` by `ξ • X.kAdelic * A.kCoord` (`X.kAdelic` is the adelic vector spanning the line
of `X`, `A.kCoord` the coordinate along the `k`-frame of `A`), followed by the zero terms along the
line of `A` and then of `X`. -/
lemma constTermAt_smul_k {ξ : E} (hξ : ξ ≠ 0) {f : 𝒮 (W'.hom V')} :
    constTermAt A (ξ • X.k) f = θ (W.hom V) (lineTerm A X true (toAdele ξ) f) := by
  -- The right side is the mean of a periodic function `F` over `𝔸 ^ n` modulo `E ^ n`.
  let F (y : Unit × n → 𝔸 E) : ℂ := A.homSlice V' (toAdele ξ • X.kAdelic) f
    ((X.homTarget W).iAdelic *ᵥ 0 + (X.homTarget W).kAdelic *ᵥ y)
  have hF : IsContPeriodic (ratVectors E (Unit × n)) F :=
    (X.homTarget W).isContPeriodic_along_k _ 0
  have h_mean : θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      quotMean (ratVectors E (Unit × n)) F := Splitting.zeroTerm_apply _ 0
  -- Substitute `y ↦ ξ • yᴴ`, which is onto as `ξ ≠ 0` and keeps rational points.
  let φ : Matrix n Unit (𝔸 E) →+ (Unit × n → 𝔸 E) :=
    .mk' (fun y ↦ toAdele ξ • matrixToVec yᴴ) (by simp [matrixToVec_add])
  have h_cont : Continuous φ := show Continuous fun y : Matrix n Unit (𝔸 E) ↦
    toAdele ξ • matrixToVec yᴴ by fun_prop [matrixToVec]
  have h_rat : ∀ y ∈ ratMatrices E n Unit, φ y ∈ ratVectors E (Unit × n) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ξ • matrixToVec xᴴ, by aesop (add simp conjTranspose_map_toAdele)⟩
  have h_surj : Surjective φ := fun y ↦ ⟨(toAdele ξ⁻¹ • vecToMatrix y)ᴴ, by
    simp [φ, smul_smul, ← map_mul, hξ, star_toAdele, matrixToVec_smul, matrixToVec_vecToMatrix]⟩
  have hFφ : IsContPeriodic (ratMatrices E n Unit) fun y ↦ F (φ y) :=
    ⟨hF.1.comp h_cont, fun γ hγ y ↦ by simp only [map_add, hF.2 _ (h_rat γ hγ)]⟩
  have h_iso : (ξ • X.k)ᴴ * V'.J * (ξ • X.k) = 0 := by simp
  have h_integrand (y : Matrix n Unit (𝔸 E)) :
      A.thetaTerm V' 1 1 f (lineRadical A (y, 0)) (ξ • X.k) 1 = F (φ y) := by
    simp only [thetaTerm_lineRadical, F, homTarget_kAdelic]
    simp [X.k.map_smulₛₗ _ toAdele, φ, kAdelic, kronecker_mulVec_eq_matrixToVec, dualFrame,
      Matrix.mul_assoc, matrixToVec_smul, mulVec_smul, vecToMatrix_matrixToVec, -transpose_mul]
  rw [h_mean, ← quotMean_comp _ φ hF h_rat h_surj h_cont,
    ← average_quotMeasure_eq_quotMean _ volume hFφ]
  simp only [constTermAt, ite_eq_left h_iso, h_integrand]

/-- Suppose the theta kernel of `f` grows at most like a power of the height on the group of `W'`,
uniformly on the group of `V` (`IsTargetBounded`). Then the constant term at `g` along the line of
`A` of the theta integral of `f` (characters `a`, `b` of [U(1)]) equals the integral over `h` in
`[U(V)]` of the sum of `constTermAt` over the rational vectors `x` of `V` for
`pairWeil W' V a b (g, h) f`. That constant term is the mean over the radical `lineRadical` modulo
its rational points. A term `constTermAt` is zero unless `x` is isotropic, and otherwise the mean of
the term of `x` in the theta kernel over the radical modulo its centre and rational points. Here
`[U(V)]` is the adelic unitary group `G E t` of `V` modulo its rational points. -/
lemma integral_thetaIntegral_lineRadical {f : 𝒮 (W'.hom V)} (hf : IsTargetBounded W' V f)
    (g : G E s') :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        thetaIntegral W' V a b f (lineRadical A q * g) ∂radicalMeasure =
      ∫ h : G E t, ∑' x : r → E, constTermAt A (replicateCol Unit x) (pairWeil W' V a b (g, h) f)
        ∂V.quotMeasure := by
  obtain ⟨B, C, h_growth⟩ := hf
  obtain ⟨K, hK, h_cover⟩ := exists_isCompact_rat_mul_radicalElement_mem A
  -- The radical is compact modulo rational points, so the height, which is invariant under
  -- them, is bounded on its translate by `g`.
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x : G E s', ∀ γ ∈ W'.Γ,
      γ * x ∈ (fun y ↦ y * g) '' K → C * W'.height x ^ B ≤ D :=
    exists_mul_height_pow_le (hK.image_of_continuous _) C
  have h_bound (q) (h : G E t) : ‖pairTheta W' V a b f (lineRadical A q * g, h)‖ ≤ D := by
    obtain ⟨y, z, h_rat, h_mem⟩ := h_cover (W.x⁻¹.val * q.1) (toAdele (2 : E) • q.2)
    exact (h_growth a b _ h).trans (hD _ (A.radicalElement y z) h_rat ⟨_, h_mem, mul_assoc _ _ g⟩)
  -- Sum the terms by `hasSum_constTermAt`; what remains is Fubini for a bounded continuous kernel.
  simp only [(hasSum_constTermAt A a b).tsum_eq, ← pairTheta_mul, Prod.mk_mul_mk, one_mul,
    thetaIntegral]
  exact integral_integral_swap (.of_bound (by fun_prop) D (.of_forall fun p ↦ h_bound p.1 p.2))

section Lines

variable (f : 𝒮 (W'.hom V')) (g : G E s')

/-- The vectors that span the isotropic line of `X` are the `ξ • X.k` with `ξ` in `Eˣ`, so `lineSum`
over this line is the sum of their terms `constTermAt A` for `pairWeil W' V' a b (g, h) f`. This sum
equals the sum over `ξ ∈ Eˣ` of the theta values `θ (W.hom V)` of `lineTerm A X true ξ` applied to
that datum. Here `lineTerm A X true ξ` is translation by `ξ • X.kAdelic * A.kCoord` (`X.kAdelic` is
the adelic vector spanning the line of `X`, `A.kCoord` the coordinate along the `k`-frame of `A`),
followed by the zero term along the line of `A` and then the one along the line of `X`. -/
lemma lineSum_splittingLine (h : G E t') :
    lineSum A a b f g (splittingLine X) h =
      ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (pairWeil W' V' a b (g, h) f)) := by
  have h_ne : X.k.col () ≠ 0 := fun h_zero ↦ by
    simpa [show X.k = 0 from ext fun i _ ↦ congrFun h_zero i] using X.gram_lk
  have h_span (x : r' → E) : (∃ ξ : Eˣ, ξ • X.k.col () = x) ↔ (E ∙ x) = splittingLine X := by
    rw [splittingLine, eq_comm, span_singleton_eq_span_singleton]
  let spanning : Eˣ ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {splittingLine X} :=
    (ofInjective _ ((smul_left_injective E h_ne).comp val_injective)).trans
      (subtypeEquivRight h_span)
  rw [lineSum, ← spanning.tsum_eq]
  exact tsum_congr fun ξ ↦ constTermAt_smul_k A X ξ.ne_zero

/-- `lineSum A a b f g y h` is the sum, over the rational vectors spanning the subspace `y`, of
their terms `constTermAt A` in the constant term of the datum `pairWeil W' V' a b (g, h) f`. This
sum is unchanged when a rational point `γ` of the unitary group of `V'` moves `y` to `γ • y` and `h`
to `V'.ratEmbed γ * h`, where `V'.ratEmbed γ` is the image of `γ` in the adelic group. -/
lemma lineSum_smul (γ : U V'.J) (y : Submodule E (r' → E)) (h : G E t') :
    lineSum A a b f g (γ • y) (V'.ratEmbed γ * h) = lineSum A a b f g y h := by
  -- `γ` carries the vectors that span `y` to those that span `γ • y`.
  have h_span (x : r' → E) : (E ∙ x) = y ↔ (E ∙ γ • x) = γ • y := by
    rw [← smul_left_cancel_iff γ]
    simp [Subgroup.smul_def, Units.smul_def, smul_span]
  let σ : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y} ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {γ • y} :=
    (toPerm γ).subtypeEquiv h_span
  rw [lineSum, lineSum, ← σ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have h_col : replicateCol Unit (σ x).val = γ.val.val * replicateCol Unit x.val := rfl
  simp only [h_col, constTermAt_eq_integral A a b]
  congr with q
  simpa [Splitting.thetaTerm, rep_apply_apply] using
    A.thetaTerm_ratEmbed_mul V' a b f (lineRadical A q * g) γ (replicateCol Unit x.val) h

/-- The sum of the terms along a line is a measurable function of the point `h`. -/
lemma measurable_lineSum (y : Submodule E (r' → E)) : Measurable (lineSum A a b f g y) := by
  refine .tsum fun x ↦ ?_
  simp only [constTermAt_eq_integral A a b]
  refine StronglyMeasurable.measurable (.integral_prod_left (Continuous.stronglyMeasurable ?_))
  fun_prop [Splitting.thetaTerm]

end Lines

/-- Unfolding along the isotropic lines. Let `F h` be the datum `f` moved by `(g, h)`. In Iwasawa
coordinates `((u, h), κ)` with measure `ν` (ideles `u` modulo `Eˣ`, `h` modulo the rational points,
`κ` in the maximal compact subgroup), let `Θ` be `|u| ^ (rk V + 1)` times the sum over `ξ` in `Eˣ`
of the theta values of `lineTerm A X true ξ` at `F (lineLevi X (u, h) κ)`, which belong to the
vectors `ξ • X.k` that span the isotropic line of `X`. If the term `constTermAt A` of the zero
vector vanishes and `Θ` is integrable, then the integral of the sum of the terms of all rational
vectors, over the group of `V'` modulo its rational points, is `c` times the integral of `Θ`, where
`c ≠ 0` depends only on the splittings `A` and `X`. -/
lemma exists_unfold_constant_term :
    ∃ c ≠ (0 : ℝ), ∀ (a b : AutChar E) (f : 𝒮 (W'.hom V')) (g : G E s'),
      let F (h : G E t') : 𝒮 (W'.hom V') := pairWeil W' V' a b (g, h) f
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * ∑' ξ : Eˣ,
          θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (F (lineLevi X (u, h) * κ)))
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      (∀ h : G E t', constTermAt A 0 (F h) = 0) → Integrable Θ ν →
        ∫ h : G E t', ∑' x : r' → E, constTermAt A (replicateCol Unit x) (F h) ∂V'.quotMeasure =
          c * integral ν Θ := by
  -- Group the terms by the line they span. Only the lines in the orbit of `splittingLine X`
  -- contribute, so the integral unfolds to its stabiliser; then pass to Iwasawa coordinates.
  obtain ⟨c, hc, h_iwasawa⟩ := exists_integral_lineStabilizer X
  refine ⟨c, hc, fun a b f g ↦ ?_⟩
  intro F Θ ν h_zero h_int
  have h_countable : Countable (Submodule E (r' → E)) :=
    Surjective.countable (f := fun S : Finset (r' → E) ↦ span E (S : Set (r' → E)))
      IsNoetherian.noetherian
  let lines : Set (Submodule E (r' → E)) := {y | splittingLine X ∈ orbit (U V'.J) y}
  let Φ : G E t' → ℂ := lineSum A a b f g (splittingLine X)
  have h_radical (x : Matrix r Unit (𝔸 E)) (y : Matrix Unit Unit (𝔸 E)) (h : G E t') :
      Φ (X.radicalElement x y * h) = Φ h := by
    have h_mul : (g, X.radicalElement x y * h) = (1, X.radicalElement x y) * (g, h) := by simp
    simp only [Φ, lineSum_splittingLine, h_mul, ← rep_apply_apply, lineTerm_pairWeil_radicalElement]
  have h_supp (h : G E t') : support (fun y ↦ lineSum A a b f g y h) ⊆ lines :=
    fun y ↦ splittingLine_mem_orbit A X a b f g (h_zero h)
  have hΘ : Θ = fun ((u, h), κ) ↦
      (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * Φ (lineLevi X (u, h) * κ) := by
    simp only [Φ, Θ, F, lineSum_splittingLine]
  obtain ⟨hΦ_int, hΦ_eq⟩ : Integrable Φ ((lineStabilizer X).quotMeasure volume) ∧
      ∫ h, Φ h ∂(lineStabilizer X).quotMeasure volume = c * integral ν Θ := by
    rw [hΘ] at h_int ⊢
    exact h_iwasawa Φ (measurable_lineSum A a b f g _) h_radical
      (fixesLeft_map_stabilizer (lineSum_smul A a b f g) rfl) h_int
  obtain ⟨-, h_unfold, -⟩ := integral_tsum_orbit_of_lt_top_or_integrable (Γ := V'.Γ) (μ := volume)
    (D := lines)
    (S := lineStabilizer X) V'.ratEmbed_injective rfl (measurable_lineSum A a b f g)
    (lineSum_smul A a b f g) rfl (fun _ ↦ .rfl) (.inr hΦ_int)
  calc ∫ h, ∑' x : r' → E, constTermAt A (replicateCol Unit x) (F h) ∂V'.quotMeasure
      = ∫ h, ∑' y : lines, lineSum A a b f g y h ∂V'.quotMeasure := by
        congr with h
        rw [tsum_subtype_eq_of_support_subset (h_supp h)]
        exact ((hasSum_constTermAt A a b).summable.hasSum.tsum_fiberwise _).tsum_eq.symm
    _ = ∫ h, Φ h ∂(lineStabilizer X).quotMeasure volume := h_unfold
    _ = c * integral ν Θ := hΦ_eq

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.RealConeIntegral
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real cone integral

The archimedean Tate integral of a Fock vector over the cone of real isotropic vectors of
`V' = V ⊕ H`, and its convergence in every moment for positive real exponents.

Throughout, `A` and `X` split a hyperbolic plane off `W'` and `V'`, with complements `W` and `V`.

* `PairFock E s t` is the Fock space of `Hom(W, V)` at the infinite places, the type
  `fockSpace (realSigns E (homSigns s t))` that `coneIntegrand` takes values in.
* `lineTermReal A X β a` maps the Fock space of `Hom(W', V')` to that of `Hom(W, V)`; it is the
  archimedean part of the term at `a` in Poisson's formula on the line, on the side that the Boolean
  `β` names.
* `fockMoment N v = ∫ (1 + ‖y‖) ^ N ‖v y‖ dy` is the `N`-th moment of `v`, and `IsSchwartzVector v`
  says that all moments of `v` are finite.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ENNReal _root_.GRHReadable.New.Space
variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)

/-- Convergence of the cone integral. Let `A` and `X` be base-adapted splittings, by one hyperbolic
plane, of `W'` over `W` and of `V'` over `V`. For `p = (k, a)`, with `k` in the maximal compact
subgroup of `U(V')` and `a ∈ (InfinitePlace E → ℂ)ˣ`, `coneIntegrand A X μ β z v p` is the line term
`lineTermReal A X β a` of `k v` (`k` acting through the Weil representation), times
`∏ w, (a w / |a w|) ^ (2 μ w)` and the `z`-th power of the idele norm of `a`. For `z > 0` and a
vector `v` all of whose moments are finite (`IsSchwartzVector v`), this integrand is integrable for
the product Haar measure, and its integral over all `p` again has all moments finite. -/
lemma integrable_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    Integrable (coneIntegrand A X μ β z v) (haar.prod haar) ∧
      IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z v p ∂haar.prod haar) := by
  have h_moment (N : ℕ) : ∫⁻ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      fockMoment N (coneIntegrand A X μ β z v p) ∂haar.prod haar ≠ ⊤ := by
    obtain ⟨φ, hφ, h_le⟩ := exists_integrable_fockMoment_coneIntegrand_le A X μ β hz hv N
    exact ((lintegral_mono h_le).trans_lt hφ.hasFiniteIntegral).ne
  exact isSchwartzVector_integral (continuous_coneIntegrand A X μ β hz v).aestronglyMeasurable
    h_moment

/-- For `z > 0` and a vector `v` all of whose moments are finite, all moments of the integral of the
cone integrand are finite. -/
lemma isSchwartzVector_integral_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneIntegrand A X μ β z v p ∂haar.prod haar) :=
  (integrable_coneIntegrand A X μ β hz hv).right

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FiniteTateIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of `L`-values and Tate's integral at the finite places

This file defines the product `L_*` of partial Hecke `L`-values of a split tame character and the
factor `L♯`, a single value `|L^S(z, ν)|` times powers of the `q_w`. It proves the recursions for
`L_*`, in which `L♯ ^ 2` is the factor. It defines the finite factor `New.Exchange.lineFinFactor` of
the datum along the line. For `x > 1` it computes Tate's integral over the finite ideles as a
partial `L`-value. It also proves a lemma that unfolds a sum over `Eˣ` against the integral over the
idele classes, in the variable `a` or `ā⁻¹` of either side of Poisson's formula.

## Main definitions and results

* `New.Exchange.lValueProd_succ`: The recursion `L_*(z + 1) = L♯(z + 1) ^ 2 * L_*(z)` for natural
  `z`.
* `New.Exchange.integral_finTateIntegrand`: For `x > 1` and a Haar measure `ρ`, Tate's integrand
  `finTateIntegrand 𝔠 x` over the finite ideles is integrable. It is the finite factor times the
  base change of `ν = 𝔠.character` times the `x`-th power of the module. Its integral is the partial
  `L`-value `L^S(x, ν)`, for `S = 𝔠.ramifiedPlaces`, times the `ρ`-volume of the unit ideles
  `idelesUnitOff ∅`.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)` on the product `LocProd 𝔠.ramifiedPlaces` of the completions
  at `𝔠.ramifiedPlaces`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Space _root_.Fintype _root_.Real _root_.Complex _root_.GRHReadable.Set _root_.Set
open _root_.NumberField (InfinitePlace)

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)

/-! ### Products of `L`-values -/

theorem lValueProdInt_neg_natCast (z : ℕ) :
    lValueProdInt 𝔠 (-z) = (lValueProd 𝔠.ramifiedPlaces 𝔠.character z)⁻¹ := by
  simp [lValueProdInt, lValueProd]

/-- For natural `z`, `L_*(-z) = L♯(z + 1) ^ 2 * L_*(-z - 1)`, which computes `L_*` at the
nonpositive integers by downward recursion. Here `L_*` (`lValueProdInt`) is the value for the
character `𝔠.character` and its set `𝔠.ramifiedPlaces` of ramified places, extended to all integers
by `L_*(-e) = L_*(e)⁻¹`. Also `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`). -/
theorem lValueProdInt_neg (z : ℕ) :
    lValueProdInt 𝔠 (-z) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 (-(z + 1)) := by
  rw [← Int.natCast_succ, lValueProdInt_neg_natCast, lValueProdInt_neg_natCast, lValueProd_succ,
    mul_inv, mul_inv_cancel_left₀ (pow_pos (lSharp_pos 𝔠 (by simp)) 2).ne']

/-! ### Tate's integral at the finite places -/

/-! ### Unfolding over the idele classes -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LargeSideConstantTerm
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Removing a plane: the constant term on the side of the large space

Let `W' = W ⊕ H` and `V' = V ⊕ H` be hermitian spaces over the CM field `E`, with `H` a hyperbolic
plane and `W` of even rank. On standard data, the constant term of the theta integral of `(W', V')`
along the new isotropic line of `W'` unfolds to Tate's integral `𝒵(e + 1)`, `e = rk V - rk W / 2`,
for the base change of the character.

Neither side of Poisson's formula on the line has a term at `0`, so `𝒵` is analytic on the real
line. For `x ≥ 1` its value is, up to an explicit factor, `L(x)` times the theta integral of
`(W, V)` at a cone integral (`New.Exchange.exists_zetaIntegral`). This gives the constant term for
`e ≥ 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`) and, through the other side of
Poisson's formula, for `e < 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`).

## Main definitions and results

* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`: for `z = rk V - rk W / 2 ≥ 0`, with
  `rk W = card n` even, a Schwartz vector `v'` and integral `y`, the constant term along `A` of the
  theta integral of `(W', V')` is `γ` times the theta integral of `(W, V)` on
  `cone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`.
* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`: the same for
  `rk V - rk W / 2 = -z - 1 < 0`, at `u = 1`, with `dualCone A X μ (z + 1) v'` in place of the cone.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)`, for `ν = 𝔠.character`, on the product
  `LocProd 𝔠.ramifiedPlaces` of the completions at `𝔠.ramifiedPlaces`.
* `A : W'.Splitting W Unit` is a decomposition `W' = W ⊕ H`; it is `IsBaseAdapted` if its frames are
  orthonormal at the infinite places and integral at the finite places.
* `localDatum W V v Φ 𝔠.readsAt` is the datum on `Hom(W, V)` with real part `v`, the function `Φ` at
  the places of `𝔠.ramifiedPlaces` and the vacuum elsewhere; `thetaLarge W V 𝔠 v Φ` is its theta
  integral over `[U(V)]`.
* `stdRowDatum σ χ y` sends `x` to `χ⁻¹` of the determinant of the matrix with the rows of `y` and
  `x` if that matrix is integral with integral inverse, and to `0` otherwise.
* `New.Exchange.lSharp` (from `Lib.SiegelWeil.Tower.FiniteTateIntegral`) is
  `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` for `ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`.

## Relation to the literature

Known result: the tower property for the constant term of a theta lift along an isotropic line. In
the literature the lifted form is cuspidal, whereas here it is a character, the data are ramified,
and the isotropic orbit survives as a Tate integral. The constant term is therefore the smaller lift
times a factor whose size is given by a Hecke L-value. Source: S. Rallis, On the Howe duality
conjecture, Compositio Math. 51 (1984), Thm I.1.1; for the unitary case, C. Wu, Irreducibility of
theta lifting for unitary groups, J. Number Theory 133 (2013), Prop. 3.1.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Space _root_.Fintype _root_.Real _root_.Complex _root_.GRHReadable.Set _root_.Set

open _root_.NumberField (InfinitePlace)

/-! ### The standard data of a pair with one more plane -/

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
  [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] {s : n → ℤˣ} {s' : n' → ℤˣ}
variable {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} {b : Type} {ν : AutChar E}
  (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A]

/-- For every matrix `y` the datum `planeDatum 𝔠 A σ' v y` (`v` at the real places, the standard
datum of `y` composed with the projection to `W` at the places `𝔠.ramifiedPlaces`) has zero source
term at `0` along the splitting `A` of the plane of `W'`. -/
theorem homSlice_zero_planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) : A.homSlice V' 0 (planeDatum 𝔠 A σ' v y) = 0 := by
  set N : IntegralFrame (LocProd 𝔠.ramifiedPlaces) n' n Unit := adaptedFrame 𝔠.readsAt A
  -- The function is 0 at every `w` with `w * N.K = 0`: on its support the rows of `y * N.dualI` and
  -- `w` form a left invertible matrix, which cannot kill `N.K`.
  have h_zero (w : Matrix r' n' (LocProd 𝔠.ramifiedPlaces)) (hw : w * N.K = 0) :
      stdRowDatum σ' 𝔠.semilocalChar (y * N.dualI) w = 0 := by
    by_contra h_ne
    obtain ⟨-, L, -, hL⟩ : IsPrimitiveMatrix O (((y * N.dualI).fromRows w).submatrix σ'.symm id) :=
      isPrimitiveMatrix_of_stdColDatum_ne_zero .one _ h_ne
    have hK : N.K = 0 := by
      rw [← Matrix.one_mul N.K, ← hL, Matrix.mul_assoc]
      simp [submatrix_id_mul, Matrix.mul_assoc, hw, N.blockRelations.dualI_mul_K]
    simpa [hK] using N.blockRelations.dualK_mul_K
  -- So the function agrees there with the one attached to the zero function on `Hom(W, V')`.
  have h_std (w : Matrix r' n' (LocProd 𝔠.ramifiedPlaces)) (hw : w * N.K = 0) :
      stdRowDatum σ' 𝔠.semilocalChar (y * N.dualI) w = N.stdDatum 0 w := by
    simp [h_zero w hw, IntegralFrame.stdDatum]
  simpa [localDatum, ← Pi.zero_def] using 𝔠.readsAt.homSlice_localDatum A V' (G := 0)
    (stdRowDatum_mem σ' 𝔠.semilocalChar) 0 v fun w hw ↦ h_std w (by simpa using hw)

attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
/-- Let `A` and `X` be base-adapted splittings of a plane off `W'` and `V'`, let `v` be a Schwartz
vector (all Fock moments finite), let `y` be a matrix over the completions at the places
`𝔠.ramifiedPlaces`, and let `g ∈ U(W)` and `σ : b ⊕ r ≃ n`. Then for every character `ψ`, every side
`β` and every `x > 0`, the map that sends `(h, k, a)` to the theta kernel `pairTheta W V ψ ψ` at
`(g, h)` of the datum with real part `coneIntegrand A X μ β x v (k, a)` (the real line term of side
`β` at `a` of `k v`, times `|a| ^ x` and `∏_w (a_w / |a_w|) ^ (2 μ w)`), part
`stdRowDatum σ 𝔠.semilocalChar y` at `𝔠.ramifiedPlaces` and the vacuum elsewhere is integrable. The
measure is the quotient measure on `[U(V)]` times Haar measure on the cone (the maximal compact
subgroup of `U(V')` times the real ideles). -/
theorem integrable_theta_cone [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) (ψ : AutChar E) (β : Bool) {x : ℝ} (hx : 0 < x)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
      (g : G E s) :
    Integrable (fun p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ pairTheta W V ψ ψ
        (localDatum W V (coneIntegrand A X μ β x v p.2) (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)
          (g, p.1))
      (V.quotMeasure.prod (haar.prod haar)) := by
  -- The kernel is bounded on `[U(V)]` by a moment of the real datum.
  let kernel (h : G E t) (w : PairFock E s t) : ℂ :=
    pairTheta W V ψ ψ (localDatum W V w (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt) (g, h)
  obtain ⟨Q, D, hD, h_decay⟩ : ∃ (Q : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (h : G E t) (w : PairFock E s t),
      Fock.fockMoment Q w ≠ ⊤ → ‖kernel h w‖ ≤ D * (Fock.fockMoment Q w).toReal := by
    have h_std : stdRowDatum σ 𝔠.semilocalChar y ∈ schwartzBruhat fun x ↦ HasLeftInv x.transpose :=
      stdRowDatum_mem σ 𝔠.semilocalChar (s := y)
    have ⟨_, _, h_support⟩ := h_std
    obtain ⟨B, Q, C, h_decay⟩ := pairTheta_decay_of_onto W V ψ ψ _ 𝔠.readsAt.disjoint_star
      (𝔠.readsAt.isSchwartzBruhat h_std) (fun _ h ↦ h_support h) 0
    refine ⟨Q, |C * W.height g ^ B|, abs_nonneg _, fun h w hw ↦ ?_⟩
    calc _ ≤ C * (Fock.fockMoment Q w).toReal * W.height g ^ B := by simpa using h_decay w g h hw
      _ ≤ _ := by grw [mul_right_comm, le_abs_self (C * _)]
  obtain ⟨φ, hφ_int, hφ⟩ : ∃ φ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ,
      Integrable φ (haar.prod haar) ∧
      ∀ q, Fock.fockMoment Q (coneIntegrand A X μ β x v q) ≤ ‖φ q‖ₑ :=
    exists_integrable_fockMoment_coneIntegrand_le A X μ β hx hv Q
  have h_bound (h : G E t) (q : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ‖kernel h (coneIntegrand A X μ β x v q)‖ ≤ D * ‖φ q‖ :=
    calc _ ≤ D * (Fock.fockMoment Q (coneIntegrand A X μ β x v q)).toReal :=
        h_decay _ _ ((hφ q).trans_lt enorm_lt_top).ne
      _ ≤ _ := by grw [ENNReal.toReal_mono enorm_ne_top (hφ q), toReal_enorm]
  have h_cont : Continuous (Function.uncurry kernel) := by
    simp only [kernel, pairTheta]
    fun_prop
  -- The bound is integrable; the integrand is measurable as the kernel is continuous.
  refine ((hφ_int.comp_snd _).norm.const_mul D).mono' ?_ (.of_forall fun p ↦ h_bound p.1 p.2)
  exact h_cont.comp_aestronglyMeasurable₂ aestronglyMeasurable_id.comp_fst
    (integrable_coneIntegrand A X μ β hx hv).1.aestronglyMeasurable.comp_snd

/-! ### Tate's integral on the line -/

omit [IsBaseAdapted A] in
/-- Let `rk W = card n` be even, and `u = 1` or `rk V = card n`. The Levi points `(u, g)` of `U(W')`
and `(a, h)` of `U(V')` move the line by `a u`. Move `f` by these points and `k`, take its line term
at `ξ` (`lineTerm A X β ξ`, a datum of `(W, V)`) and multiply the theta value of this term by the
module `|a| ^ (rk V + 1)` of the parabolic subgroup. The result is `ν̃(a u) |a u| ^ (e + 1)` times
`lineValue` at `ξ * poissonVariable β (a u)`, where `lineValue` is the theta kernel at `(g, h)` of
the line term of `k f`. Here `e = rk V - card n / 2` and `ν̃` is the base change of `ν`. The Poisson
variable is `a u`, or its conjugate inverse on the other side of Poisson's formula (`β = false`),
where the exponent is `e`. -/
theorem theta_lineTerm_levi (hn : 2 ∣ card n) {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n)
    (f : 𝒮 (W'.hom V')) (g : G E s) (β : Bool) (ξ : 𝔸 E) (a : (𝔸 E)ˣ) (h : G E t)
    (k : maxCompact E t') :
    (ideleAbs a ^ (card r + 1) : ℝ) * θ (W.hom V) (lineTerm A X β ξ
        (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
          (A.levi (Matrix.GeneralLinearGroup.scalar Unit u, g), lineLevi X (a, h) * k) f)) =
      ν.baseChange.val (a * u) * lineValue ν A X f g β (ξ * poissonVariable E β (a * u)) h k *
        (ideleAbs (a * u) ^ ((card r - card n / 2 : ℤ) + cond β 1 0 : ℝ) : ℝ) := by
  obtain ⟨d, hd⟩ := hn
  have h_point : (if β then ↑(a * u) else star ↑(a * u)⁻¹ : 𝔸 E) = poissonVariable E β (a * u) := by
    cases β <;> simp [poissonVariable_true, poissonVariable_false]
  -- The Levi points move the line term to `a u` and multiply its theta value by a factor `c`.
  let c : ℂ := √(ideleAbs u) ^ (2 * card r + 2) /
    ((ν⁻¹).baseChange.val (a * u) * √(ideleAbs (a * u)) ^ (card n + if β then 0 else 2))
  have h_move : θ (W.hom V) (lineTerm A X β ξ (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
        (A.levi (.scalar Unit u, g), lineLevi X (a, h) * k) f)) =
      c * lineValue ν A X f g β (ξ * poissonVariable E β (a * u)) h k := by
    have h_split : ((A.levi (.scalar Unit u, g), lineLevi X (a, h) * k) : G E s' × G E t') =
        (A.levi (.scalar Unit u, g), lineLevi X (a, h)) * (1, k.val) := by simp
    rw [h_split, ← rep_apply_apply, lineValue, rankTwist_eq_mul_of_splitting A, card_unit, pow_one,
      lineTerm_pairWeil_levi A X hu, spaceChar_rankTwist ⟨d, hd⟩, map_smul, smul_eq_mul, h_point,
      pairTheta]
  -- It remains to compare the factors.
  set e : ℝ := (card r - card n / 2 : ℤ) + cond β 1 0
  have h_module : ideleAbs a ^ (card r + 1) * √(ideleAbs u) ^ (2 * card r + 2) =
      ideleAbs (a * u) ^ e * √(ideleAbs (a * u)) ^ (card n + if β then 0 else 2) := by
    have h_exp : e + 1 / 2 * (card n + if β then 0 else 2 : ℕ) = (card r + 1 : ℕ) := by
      cases β <;> simp [e, hd] <;> ring
    calc _ = ideleAbs (a * u) ^ (card r + 1) := by
          rw [← mul_add_one 2 (card r), pow_mul, sq_sqrt ideleAbs_pos.le, map_mul, mul_pow]
      _ = _ := by
        rw [← rpow_natCast, ← h_exp, rpow_add ideleAbs_pos, sqrt_eq_rpow,
          rpow_mul_natCast ideleAbs_pos.le]
  have h_factor : (ideleAbs a ^ (card r + 1) : ℝ) * c =
      ν.baseChange.val (a * u) * (ideleAbs (a * u) ^ e : ℝ) := by
    have h_ne : (√(ideleAbs (a * u)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_pos.2 ideleAbs_pos).ne'
    rw [← mul_div_assoc, ← ofReal_pow, ← ofReal_mul, h_module]
    simp [circleChar_inv_apply, field]
  rw [h_move, ← mul_assoc, h_factor, mul_right_comm]

omit [IsBaseAdapted A] in
/-- Poisson's formula on the line. Let `E` be a CM field with Weil data, let `A` and `X` split a
hyperbolic plane off `W'` and `V'`, and let `rk W = card n` be even. Let
`lineValue ν A X f g β α h k` be the theta kernel of `(W, V)` at `(g, h)` on the line term at `α` of
`k f`, with characters `ν⁻¹` twisted as in `rankTwist`, in the model `β`. If `lineValue` vanishes at
`0` for both `β`, then for every idele `a` the sum over `ξ ∈ Eˣ` of the `β = true` value at `ξ a`,
times `|a|`, equals the sum over `ξ ∈ Eˣ` of the `β = false` value at `ξ ā⁻¹`. -/
theorem tsum_lineValue_poisson (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (a : (𝔸 E)ˣ) :
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * a) h k) * ideleAbs a =
      ∑' ξ : Eˣ, lineValue ν A X f g false (toAdele ξ.val * poissonVariable E false a) h k := by
  let e : ℤ := card r - card n / 2
  -- The sums over `Eˣ` are sums over `E`.
  have h_units (β : Bool) :
      ∑' ξ : Eˣ, lineValue ν A X f g β (toAdele ξ.val * poissonVariable E β a) h k =
        ∑' ξ : E, lineValue ν A X f g β (toAdele ξ * poissonVariable E β a) h k :=
    Units.val_injective.tsum_eq
      (f := fun ξ : E ↦ lineValue ν A X f g β (toAdele ξ * poissonVariable E β a) h k)
      fun ξ hξ ↦ Ne.isUnit fun hξ_zero ↦ hξ (by simp [hξ_zero, h_zero])
  -- Apply `tsum_lineTerm` to the translate of `f` by the Levi point of `a`.
  have h_poisson :
      ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g true
          (toAdele ξ * poissonVariable E true a) h k) * (ideleAbs a ^ (e + 1 : ℝ) : ℝ) =
        ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g false
          (toAdele ξ * poissonVariable E false a) h k) * (ideleAbs a ^ (e + 0 : ℝ) : ℝ) := by
    let F : 𝒮 (W'.hom V') := pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
      (A.levi (Matrix.GeneralLinearGroup.scalar Unit 1, g), lineLevi X (a, h) * k) f
    have h_levi (β : Bool) :
        (ideleAbs a ^ (card r + 1) : ℝ) * ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) F) =
          ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g β
            (toAdele ξ * poissonVariable E β a) h k) * (ideleAbs a ^ (e + cond β 1 0 : ℝ) : ℝ) := by
      simp only [← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun ξ ↦ ?_
      simpa only [mul_one] using theta_lineTerm_levi A X hn (.inl rfl) f g β (toAdele ξ) a h k
    -- `tsum_lineTerm` is Poisson's formula for the line terms of `F`.
    calc _ = (ideleAbs a ^ (card r + 1) : ℝ) *
          ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) F) := (h_levi true).symm
      _ = _ := by rw [tsum_lineTerm A X false]; exact h_levi false
  have h_ne : (ν.baseChange.val a : ℂ) * (ideleAbs a ^ (e : ℝ) : ℝ) ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _) (ofReal_ne_zero.2 (rpow_pos_of_pos ideleAbs_pos _).ne')
  rw [← h_units, ← h_units, rpow_add_one ideleAbs_pos.ne', add_zero, ofReal_mul,
    poissonVariable_true] at h_poisson
  -- Cancel the common factor `ν̃(a) |a| ^ e`.
  exact mul_left_cancel₀ h_ne (by linear_combination h_poisson)

omit [IsBaseAdapted A] in
/-- Let `rk W` be even and suppose that `lineValue` vanishes at `0` on both sides. Then Tate's
integrand at `x` (for `β = true`) or `1 - x` (for `β = false`) is the sum over `ξ : Eˣ` of
`ν̃(z) |z| ^ x` times `lineValue` on the side `β` at `z`, where `z` is `ξ` times the value at
`a u` of `poissonVariable E β`. -/
theorem zetaIntegrand_eq_tsum (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (u a : (𝔸 E)ˣ)
    (β : Bool) (x : ℝ) :
    zetaIntegrand ν A X f g u (cond β x (1 - x)) ((a, h), k) = ∑' ξ : Eˣ,
      ν.baseChange.val (principalAdeleUnit ξ * poissonVariable E β (a * u)) *
        lineValue ν A X f g β (principalAdeleUnit ξ * poissonVariable E β (a * u) : (𝔸 E)ˣ) h k *
        (ideleAbs (principalAdeleUnit ξ * poissonVariable E β (a * u)) ^ x : ℝ) := by
  -- The character and the module are trivial on principal ideles. For `β = false` the sum is then
  -- turned to the other side by Poisson's formula.
  have h_char (ξ : Eˣ) : ν.baseChange.val (principalAdeleUnit ξ) = 1 := ν.baseChange.prop _ ⟨ξ, rfl⟩
  have h_abs (ξ : Eˣ) : ideleAbs (principalAdeleUnit ξ) = 1 := ideleAbs_toAdele ξ
  simp only [zetaIntegrand, map_mul ν.baseChange.val (principalAdeleUnit _),
    map_mul ideleAbs (principalAdeleUnit _), h_char, h_abs, one_mul, tsum_mul_left, tsum_mul_right,
    baseChange_poissonVariable]
  cases β
  · have h_poisson :
        (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * (a * u : (𝔸 E)ˣ)) h k) *
            ideleAbs (a * u) =
          ∑' ξ : Eˣ, lineValue ν A X f g false
            (principalAdeleUnit ξ * poissonVariable E false (a * u) : (𝔸 E)ˣ) h k :=
      tsum_lineValue_poisson A X hn h_zero (a * u)
    rw [← h_poisson, ideleAbs_poissonVariable_false, Bool.cond_false, rpow_sub ideleAbs_pos,
      rpow_one, inv_rpow ideleAbs_pos.le]
    push_cast
    ring
  · simp [poissonVariable_true]

variable [IsBaseAdapted X]

lemma stdKernelForm_apply (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) (v : PairFock E s t) :
    stdKernelForm 𝔠 W V σ y g h v = pairTheta W V (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n)
      (localDatum W V v (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt) (g, h) :=
  rfl

/-- The integral over `[U(V)]` of the kernel `stdKernelForm` on a real vector `v` is the theta
integral of `(W, V)` on `v` and the standard datum of `y`. -/
lemma integral_stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (v : PairFock E s t) :
    ∫ h : G E t, stdKernelForm 𝔠 W V σ y g h v ∂V.quotMeasure =
      thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g :=
  rfl

/-- The datum factors. For integral `y`, the function of Tate's integral of `planeDatum 𝔠 A σ' v y`
at `α α₀`, where `α₀ = scaleIdele E`, is `l β * γ` times the finite factor `lineFinFactor` shifted
by the uniformiser `ϖ` times the kernel of `(W, V)` on the real line term at `α∞` of `k v`. Here `l`
does not depend on the character, and `|γ| ^ 2 = (∏ q_w)⁻¹`. -/
theorem exists_lineValue_eq [Fintype b] [DecidableEq b]
    (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (μ : InfinitePlace E → ℤ) :
    ∃ l : Bool → ℂˣ, ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ ^ 2 = (∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ))⁻¹ ∧
      ∀ (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)), IsIntMatrix O y →
        ∀ (g : G E s) (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
          lineValue 𝔠.character A X (planeDatum 𝔠 A σ' v y) g β (α * scaleIdele E) h k =
            l β * γ * lineFinFactor 𝔠 ϖ.val α.2 *
              stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
                (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v)) := by
  classical
  obtain ⟨l, h_terms⟩ := exists_lineTerm_localDatum A σ' σ X
  refine ⟨l, fun 𝔠 ↦ ?_⟩
  obtain ⟨γ, hγ, h_term⟩ := h_terms 𝔠.readsAt 𝔠.tameLocalChar
  refine ⟨γ, ?_, fun v y hy g β α h k ↦ ?_⟩
  · simp [hγ, TameLocalChar.ResidueRing, Nat.card_pi, card_ResField]
  -- The finite part of `k` fixes the datum, and its real part moves `v`; then the line term of the
  -- moved datum is read off from `exists_lineTerm_localDatum`.
  have h_int : IsIntMatrix O (y * (adaptedFrame 𝔠.readsAt A).dualI) :=
    hy.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI
  have h_move : pairWeil W' V' (rankTwist 𝔠.character⁻¹ n') (rankTwist 𝔠.character⁻¹ n') (1, k.val)
      (planeDatum 𝔠 A σ' v y) =
      planeDatum 𝔠 A σ' (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v) y := by
    rw [show ((1, k.val) : G E s' × G E t') = (1, k.val.1, 1) * (1, 1, k.val.2) by simp,
      ← rep_apply_apply, pairWeil_stdRowDatum_eq_self σ' h_int k.prop.2 rfl]
    exact pairWeil_integrated_right _ _ k.val.1 v
  have h_line (v' : PairFock E s' t') :
      lineTerm A X β (α * scaleIdele E) (planeDatum 𝔠 A σ' v' y) =
        (l β * γ * lineFinFactor 𝔠 ϖ.val α.2) •
          localDatum W V (lineTermReal A X β α.1 v') (stdRowDatum σ 𝔠.semilocalChar y)
            𝔠.readsAt := by
    -- At `α α₀` the adele in the formula for the line term is `α α₀ α₀⁻¹ = α`.
    simpa only [Units.mul_inv_cancel_right, lineFinFactor, ite_isIntegralUnit_eq_ite_invOnUnits_div]
      using h_term y β v' (α * scaleIdele E)
  rw [lineValue, h_move, h_line, stdKernelForm_apply]
  simp only [pairTheta, map_smul, smul_eq_mul]

variable (𝔠) in
/-- For every side `β` of Poisson's formula on the line, the function of Tate's integral for `f` at
`α α₀`, where `α₀ = scaleIdele E`, is a constant `κ β` times the finite factor of `𝔠` shifted by
the uniformiser `ϖ` times the theta kernel of `(W, V)` on the standard datum of `y` and the real
line term `lineTermReal` at `α∞` of `k v` (the Weil action of the real component of `k` on `v`). -/
def LineValueFactors (σ : b ⊕ r ≃ n) (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
    (g : G E s) (f : 𝒮 (W'.hom V')) (κ : Bool → ℂ) : Prop :=
  ∀ (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
    lineValue 𝔠.character A X f g β (α * scaleIdele E) h k =
      κ β * lineFinFactor 𝔠 ϖ.val α.2 * stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
        (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v))

/-! ### The cone kernel and the unfolded integral -/

section
attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} {y : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
  {g : G E s} {f : 𝒮 (W'.hom V')} {κ : Bool → ℂ} {c : (𝔸f E)ˣ}

/-- If the datum `f` factors along the line (`LineValueFactors`) for the split tame character `𝔠`,
neither side of Poisson's formula on the line has a term at `0`. -/
theorem lineValue_zero_of_factor (h_factor : LineValueFactors 𝔠 A X σ v y g f κ) (β : Bool)
    (h : G E t) (k : maxCompact E t') : lineValue 𝔠.character A X f g β 0 h k = 0 := by
  simpa [lineFinFactor_zero] using h_factor β 0 h k

end

/-! ### Analytic continuation and the constant term -/

/-- Let `A` and `X` split a hyperbolic plane off `W'` and `V'`, let `f` be a datum on `Hom(W', V')`,
`g` a point of `U(W)`, `u` an idele and `ν` a character of `[U(1)]`. Tate's integral `𝒵(x)` is the
integral of `zetaIntegrand ν A X f g u x` over the idele classes, `[U(V)]` and the maximal compact
subgroup of `U(V')` (the measure `zetaMeasure V t'`). If it converges absolutely at `x` and at
`1 - x` for every `x > 1`, then it converges absolutely at every real `x`, and `𝒵` is analytic on
the real line. -/
theorem analyticOnNhd_integral_zetaIntegrand (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    {ν : AutChar E} {f : 𝒮 (W'.hom V')} {g : G E s} {u : (𝔸 E)ˣ}
    (h_right : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t'))
    (h_left : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u (1 - x)) (zetaMeasure V t')) :
    (∀ x : ℝ, Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t')) ∧
      AnalyticOnNhd ℝ (fun x : ℝ ↦ ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand ν A X f g u x p ∂zetaMeasure V t') univ := by
  -- In `x` the integral is a Mellin transform: the integrand at `p = ((a, h), k)` is its value
  -- `T p` at `x = 0` times `N p ^ x`, where `N p = |a u|`.
  let T : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := zetaIntegrand ν A X f g u 0
  let N (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℝ := ideleAbs (p.1.1 * u)
  have h_mellin (x : ℝ) : zetaIntegrand ν A X f g u x = fun p ↦ T p * (N p ^ x : ℝ) := by
    funext p
    simp [T, N, zetaIntegrand]
  simp only [h_mellin] at h_right h_left ⊢
  -- A Mellin transform that converges at both ends `1 - R` and `R` of a strip converges and is
  -- analytic inside it, and `x` lies inside the strip for `R = |x| + 2`.
  have h_strip (x : ℝ) : Integrable (fun p ↦ T p * (N p ^ x : ℝ)) (zetaMeasure V t') ∧
      AnalyticAt ℝ (fun z : ℝ ↦ ∫ p, T p * (N p ^ z : ℝ) ∂zetaMeasure V t') x := by
    obtain ⟨hR, h_mem⟩ : 1 < |x| + 2 ∧ x ∈ Ioo (1 - (|x| + 2)) (|x| + 2) := by grind
    obtain ⟨h_integrable, -, h_analytic⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      (by fun_prop : Measurable N) (h_left _ hR).hasFiniteIntegral (h_right _ hR)
    exact ⟨h_integrable x (Ioo_subset_Icc_self h_mem), h_analytic x h_mem⟩
  exact ⟨fun x ↦ (h_strip x).1, fun x _ ↦ (h_strip x).2⟩

/-- Unfolding. Let the adapted splittings `A` and `X` split a hyperbolic plane off `W'` and `V'`,
let `rk W = card n` be even and `e = rk V - rk W / 2`. There is a constant `c ≠ 0`, independent of
the character, with the following property. Let `𝔠` be a split tame character, `v` a real vector
with finite Fock moments, `y` a matrix at the places `𝔠.ramifiedPlaces` and `(u, g)` a Levi point
with `u = 1` or `rk V = rk W`. If Tate's integral `𝒵(e + 1)` of `planeDatum 𝔠 A σ' v y`, the
integral of `Θ`, converges absolutely, then the constant term along `A` at `(u, g)` of the theta
integral of `(W', V')` on this datum is `c 𝒵(e + 1)`. -/
theorem exists_planeConstantTerm_eq_integral (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ' : b ⊕ r' ≃ n') (hn : 2 ∣ card n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
      {v : PairFock E s' t'}, IsSchwartzVector v → ∀ (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
        (g : G E s)
      {u : (𝔸 E)ˣ}, u = 1 ∨ card r = card n →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ :=
        zetaIntegrand 𝔠.character A X (planeDatum 𝔠 A σ' v y) g u ((card r - card n / 2 : ℤ) + 1)
      Integrable Θ (zetaMeasure V t') →
        planeConstantTerm 𝔠 V' A σ' v y u g =
          c * ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t', Θ p ∂zetaMeasure V t' := by
  classical
  obtain ⟨c, hc, h_unfold⟩ := exists_unfold_constant_term A X
  refine ⟨c, hc, ?_⟩
  intro μ 𝔠 v hv y g u hu Θ h_int
  let F (h : G E t') : 𝒮 (W'.hom V') := pairWeil W' V' (rankTwist 𝔠.character⁻¹ n')
    (rankTwist 𝔠.character⁻¹ n')
    (A.levi (.scalar Unit u, g), h) (planeDatum 𝔠 A σ' v y)
  let Θ₀ (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℂ := (ideleAbs p.1.1 ^ (card r + 1) : ℝ) *
    ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (F (lineLevi X p.1 * p.2)))
  -- The Levi points turn the unfolded integrand into that of Tate's integral.
  have h_integrand : Θ₀ = Θ := by
    funext ⟨⟨a, h⟩, k⟩
    simp only [Θ₀, Θ, zetaIntegrand, ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun ξ ↦
      theta_lineTerm_levi A X hn hu (planeDatum 𝔠 A σ' v y) g true (toAdele ξ.val) a h k
  -- The term `x = 0` of the constant term vanishes.
  have h_zero (h : G E t') : constTermAt A 0 (F h) = 0 := by
    simp only [constTermAt_zero, F, rankTwist_eq_mul_of_splitting A, A.homSlice_levi,
      Matrix.mul_zero, Matrix.zero_mul, homSlice_zero_planeDatum A σ' v y, map_zero, smul_zero]
  rw [← h_integrand] at h_int ⊢
  calc planeConstantTerm 𝔠 V' A σ' v y u g
      = ∫ h, ∑' x : r' → E, constTermAt A (Matrix.replicateCol Unit x) (F h) ∂V'.quotMeasure :=
        integral_thetaIntegral_lineRadical A _ _
          (𝔠.readsAt.isTargetBounded hv (stdRowDatum_mem σ' 𝔠.semilocalChar)) _
    _ = c * ∫ p, Θ₀ p ∂zetaMeasure V t' :=
        h_unfold (rankTwist 𝔠.character⁻¹ n') (rankTwist 𝔠.character⁻¹ n') (planeDatum 𝔠 A σ' v y)
          (A.levi (.scalar Unit u, g)) h_zero h_int

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.EquivariantDifference
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange.SplitTameChar end GRHReadable.New.Exchange.SplitTameChar
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The difference in the exchange identity as an equivariant lift

This file is a step towards the identity between theta integrals over `U(V)` and `U(V')`, where
`rk W = rk V + rk V'`. The identity is taken for matched functions `Φ`, `Ψ` at the ramified places
of the tame character `𝔠`. This file defines the small side `New.Exchange.thetaSmall`. It proves
how `thetaLarge` and `thetaSmall` change under translation at the ramified places, and that both
are invariant under the integral points of `U(W)` that are trivial there. From this it shows that
the difference of the two sides is an equivariant lift.

## Main definitions and results

* `New.Exchange.thetaSmall`: the theta integral for `V'` of the datum `Ψ`.
* `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul`: the difference
  `thetaLarge Φ - c • thetaSmall Ψ` is a linear map of `Ψ` alone, on a `GL_n`-stable space, and is
  equivariant (`New.Exchange.IsEquivariantLift`).

Notions from other files:
* `thetaIntegral S T α β f`: the integral over `[U(T)]` of the theta kernel of the datum `f`.
* `thetaLarge W V 𝔠 v Φ`: the theta integral over `[U(V)]` of the datum `v ⊗ Φ`.
* `localChar P ξ k`: the character `t ↦ ξ t * |t| ^ (k / 2)` of the completions at `P`.
* `sameSectionPairs χ σ`: pairs `(Φ, Ψ)` of Schwartz–Bruhat functions on `a × n` and `n × b`
  matrices, `σ : b ⊕ a ≃ n`, whose values of `localSection χ` at the blocks of `k` differ by
  `χ (det k)`.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

namespace New.Exchange

open _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Pi _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.Fintype _root_.GRHReadable.New.Exchange.SplitTameChar _root_.Matrix.GeneralLinearGroup

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a b : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (W : Space E n s)
  (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

/-- Let `𝔠` be a split tame character: a character `ν = 𝔠.character` of the norm-one ideles, tamely
ramified exactly at a finite set `S = 𝔠.ramifiedPlaces` of places disjoint from its conjugate. Let
`rk W` be even and let `k ∈ U(V)` be finite (`Gf`), supported at `S` and its conjugate, with
component `k_S` at `S`. Consider the datum `localDatum W V v Φ 𝔠.readsAt`: `v` at the infinite
places, the function `Φ` at `S` and the vacuum elsewhere. It lies in the Weil representation
`pairWeil` of `(W, V)` with both characters `ν⁻¹ υ ^ ⌊rk W / 2⌋` (`rankTwist`), `υ` being the
splitting character of the Weil data. Then `k⁻¹` moves it to the same datum with `x ↦ Φ (k_S * x)`
in place of `Φ`, times the value at `det k_S` of `t ↦ ν (t / t̄) |t| ^ (rk W / 2)` (`localChar`).
Here `Φ` is Schwartz–Bruhat on the matrices `x` of full row rank. -/
lemma pairWeil_inv_localDatum (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΦ : Φ ∈ schwartzBruhat fun x ↦ HasLeftInv xᵀ)
    {k : Gf E a} (hk : k ∈ Gf.supportedOn a 𝔠.ramifiedPlaces) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) ((1, 1), 1, k⁻¹)
        (localDatum W V v Φ 𝔠.readsAt) =
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
        (atPlaces 𝔠.ramifiedPlaces k).val.det •
        localDatum W V v (fun x ↦ Φ ((atPlaces 𝔠.ramifiedPlaces k).val * x)) 𝔠.readsAt := by
  rw [𝔠.readsAt.pairWeil_localDatum_of_mem_supportedOn W V _ _ v hΦ (one_mem _) (inv_mem hk)]
  simp [spaceChar_rankTwist hn, atPlaces_star]

/-- Let `𝔠` be a split tame character, with character `ν` of the norm-one ideles and finite set `S`
of ramified places. Let `rk W = card b + rk V` (`σ`) be even, and let `χ` be the character
`t ↦ ν (t / t̄) |t| ^ (rk W / 2)` at `S` (`localChar`). Let `(Φ, Ψ)` be a same-section pair for `χ`
and `σ`: both are Schwartz–Bruhat on matrices of full rank, and for each invertible `k` the coset
sum `localSection χ` of `y ↦ Φ yᵀ` at the transposed rows `a` of `k⁻¹` is `χ (det k)` times that of
`Ψ` at the columns `b` of `k`. By `thetaLarge W V 𝔠 v Φ` is meant the function on `U(W)` that
integrates over `[U(V)]` the theta kernel of the datum `v` at the infinite places, `Φ` at `S`, the
vacuum elsewhere, both characters being `ν⁻¹ υ ^ ⌊rk W / 2⌋` for the splitting character `υ` of the
Weil data. Let `g ∈ U(W)` be finite, supported at `S` and its conjugate, with component `g_S` at
`S`. Then `thetaLarge` of `y ↦ χ (det g_S⁻¹) Φ (y g_S⁻¹)` at `x g` is that of `Φ` at `x` divided by
`(υ |·| ^ (1 / 2)) (det g_S) ^ card b`. -/
lemma thetaLarge_translate_mul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hp : (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ)
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v
        (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
          (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det •
          fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦
            Φ (y * (atPlaces 𝔠.ramifiedPlaces g⁻¹).val)) (x * (1, g)) =
      thetaLarge W V 𝔠 v Φ x / localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det
        ^ card b := by
  obtain ⟨⟨h_sb, -⟩, -⟩ := sameSectionPairs.translate_mem _ σ hp (atPlaces 𝔠.ramifiedPlaces g⁻¹)
  have h_char : (rankTwist 𝔠.character⁻¹ n).spaceChar (card a) = 𝔠.character⁻¹.baseChange * υ ^ card
    b := by
    rw [← spaceChar_rankTwist (n := n) hn]
    simp [AutChar.spaceChar, ← card_congr σ, pow_add, mul_assoc, mul_comm (υ ^ card a)⁻¹]
  -- `pairWeil` undoes the translation; its scalar combines with the factor `χ (det g_S⁻¹)`
  let d : (𝔸 E)ˣ := detOn 𝔠.ramifiedPlaces g.val
  have h_scalar : (((𝔠.character⁻¹.baseChange * υ ^ card b).val d : ℂ)⁻¹ * √(ideleAbs d) ^ card a) *
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
        (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det =
        (localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b)⁻¹ := by
    rw [localChar_det, localChar_det, ← card_congr σ]
    simp [d, mul_pow, zpow_add₀, field]
  rw [thetaLarge, ← thetaIntegral_pairWeil ((1, g), 1, 1),
    𝔠.readsAt.pairWeil_localDatum_of_mem_supportedOn W V _ _ v h_sb hg (one_mem _), h_char,
    div_eq_inv_mul (thetaLarge W V 𝔠 v Φ x), ← h_scalar, ← thetaIntegral_smul, mul_smul]
  simp [d, localDatum, atPlaces_star, ← Pi.smul_def, -smul_eq_mul, -localChar_det]

/-- By `thetaSmall W V' 𝔠 v' Ψ` is meant the function on `U(W)` that integrates over `[U(V')]` the
theta kernel of the datum `v'` at the infinite places and `y ↦ Ψ yᵀ` at the conjugates of the
ramified places `S` of `𝔠`; the space `V'` has rank `card b`. Let `g ∈ U(W)` be finite, supported at
`S` and its conjugate, with component `g_S` at `S`. If `y ↦ Ψ (g_S y)` is Schwartz–Bruhat, its
`thetaSmall` at `x g` is `thetaSmall Ψ` at `x` divided by `(υ |·| ^ (1 / 2)) (det g_S) ^ card b`,
where `υ` is the splitting Hecke character of the Weil data. -/
lemma thetaSmall_translate_mul (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces)
    (hΨ : (fun y : Matrix n b (LocProd 𝔠.ramifiedPlaces) ↦
      Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) ∈
      schwartzBruhat HasLeftInv) (x : G E s) :
    thetaSmall W V' 𝔠 v' (fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) (x * (1, g)) =
      thetaSmall W V' 𝔠 v' Ψ x / localChar 𝔠.ramifiedPlaces υ 1
        (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b := by
  have hg_star : g ∈ Gf.supportedOn n (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E))) := by
    simp +contextual [Gf.mem_supportedOn.1 hg]
  -- `pairWeil` undoes the translation, up to a scalar in the determinant `d̄⁻¹` on the conjugates
  let d : (𝔸 E)ˣ := detOn 𝔠.ramifiedPlaces g.val
  have h_scalar : (((upsilonU1 ^ card b : AutChar E).spaceChar (card b)).val (star d⁻¹) : ℂ)⁻¹ *
      √(ideleAbs (star d⁻¹)) ^ card b =
        (localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b)⁻¹ := by
    simp [d, AutChar.spaceChar, υ_star, sq, mul_pow, field]
  rw [thetaSmall, ← thetaIntegral_pairWeil ((1, g), 1, 1),
    𝔠.readsAt.star.pairWeil_localDatum_of_mem_supportedOn W V' _ _ v'
      hΨ.transpose_mem_schwartzBruhat hg_star (one_mem _),
    thetaIntegral_smul, detOn_preimage_star g, div_eq_inv_mul (thetaSmall W V' 𝔠 v' Ψ x),
      ← h_scalar]
  simp [d, thetaSmall, atPlaces_star, -coe_comp]

/-- For Schwartz–Bruhat `Φ`, `thetaLarge Φ` is right invariant under the integral points `k` of
`U(W)` that are trivial at the ramified places of `𝔠`. -/
lemma thetaLarge_mul_of_mem_stdLevel (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat fun x : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦ HasLeftInv xᵀ)
    {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v Φ (x * (1, k)) = thetaLarge W V 𝔠 v Φ x := by
  have h_one : k.val.val.map (evalPlaces 𝔠.ramifiedPlaces) = 1 :=
    congrArg Units.val (atPlaces_eq_one_of_mem_trivialOn hk_triv)
  rw [thetaLarge, ← thetaIntegral_pairWeil ((1, k), 1, 1),
    𝔠.readsAt.pairWeil_localDatum_of_mem_stdLevel hΦ hk_int (one_mem _)]
  simp [rankTwist, character_detFin_eq_of_mem_stdLevel, atPlaces_eq_one_of_mem_trivialOn, h_one,
    hk_int, hk_triv]

/-- For Schwartz–Bruhat `Ψ`, `thetaSmall Ψ` is right invariant under the integral points `k` of
`U(W)` that are trivial at the ramified places of `𝔠`. -/
lemma thetaSmall_mul_of_mem_stdLevel (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : Ψ ∈ schwartzBruhat HasLeftInv) {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaSmall W V' 𝔠 v' Ψ (x * (1, k)) = thetaSmall W V' 𝔠 v' Ψ x := by
  rw [thetaSmall, ← thetaIntegral_pairWeil ((1, k), 1, 1),
    𝔠.readsAt.star.pairWeil_localDatum_of_mem_stdLevel hΨ.transpose_mem_schwartzBruhat hk_int
      (one_mem _)]
  simp [-coe_comp, rankTwist, character_detFin_eq_of_mem_stdLevel,
    atPlaces_eq_one_of_mem_trivialOn,
    atPlaces_star, hk_int, hk_triv]

/-- Let `rk W = rk V' + rk V` be even and `v` have all moments finite. Let `ν` be the character of
`𝔠`, `S` its ramified places, and let `thetaLarge W V 𝔠 v Φ` be the theta integral over `[U(V)]` of
the datum `v` at the infinite places and `Φ` at `S`, as a function on `U(W)`. A same-section pair
`(Φ, Ψ)` for `χ t = ν (t / t̄) |t| ^ (rk W / 2)` consists of Schwartz–Bruhat functions on `a × n`
and `n × b` matrices at `S` whose coset sums `localSection χ` at complementary blocks of each
invertible `k` differ by the factor `χ (det k)`. On these pairs `thetaLarge Φ` is a linear function
of `Ψ`. -/
lemma exists_linear_thetaLarge (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) {v : PairFock E s t}
    (hv : IsSchwartzVector v) :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
        (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ →
          T Ψ = thetaLarge W V 𝔠 v Φ := by
  let ρ : AutChar E := rankTwist 𝔠.character⁻¹ n
  -- `Λ` is linear and is the theta integral on data of polynomial growth
  obtain ⟨Λ, hΛ⟩ := exists_linear_thetaIntegral W V ρ ρ
  let D : (Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] 𝒮 (W.hom V) :=
    IsLinearMap.mk' (localDatum W V v · 𝔠.readsAt)
      ⟨by simp [localDatum, ← add_def], by simp [localDatum, ← Pi.smul_def, -smul_eq_mul]⟩
  -- the theta integral does not see the action of `U(V)` on the datum
  have h_invariant (g : GL a (LocProd 𝔠.ramifiedPlaces))
      (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (hΦ : Φ ∈ schwartzBruhat fun x ↦ HasLeftInv xᵀ) :
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n) g.val.det • Λ
        (D fun x ↦ Φ (g.val * x)) = Λ (D Φ) := by
    obtain ⟨k, hk, rfl⟩ := 𝔠.exists_atPlaces_eq g
    have h_bdd : IsTargetBounded W V (D Φ) := 𝔠.readsAt.isTargetBounded hv hΦ
    have h_move : pairWeil W V ρ ρ ((1, 1), 1, k⁻¹) (D Φ) =
        localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
          (atPlaces 𝔠.ramifiedPlaces k).val.det •
          D fun x ↦ Φ ((atPlaces 𝔠.ramifiedPlaces k).val * x) :=
            pairWeil_inv_localDatum W V 𝔠 hn v hΦ hk
    ext x
    rw [← map_smul, ← h_move, hΛ h_bdd, Prod.mk_one_one,
      hΛ (h_bdd.pairWeil_one_left ρ ρ (1, k⁻¹)), thetaIntegral_pairWeil, mul_one]
  -- so `Λ (D Φ) = T Ψ` on same-section pairs, for a linear `T`
  obtain ⟨T, hT⟩ := sameSectionPairs.exists_linear_factor _ σ (Λ ∘ₗ D) h_invariant
  refine ⟨T, fun Φ Ψ hp ↦ (hT Φ Ψ hp).trans (hΛ ?_)⟩
  obtain ⟨⟨h_sb, -⟩, -⟩ := hp
  exact 𝔠.readsAt.isTargetBounded hv h_sb

/-- Let `𝔠` be a split tame character, with character `ν` of the norm-one ideles and finite set `S`
of ramified places, and let `υ` be the splitting Hecke character of the Weil data. Let
`rk W = rk V' + rk V` be even, `v`, `v'` real data with all moments finite, `c ∈ ℂ`. There are a
space `M` of functions on matrices at `S` and a linear map `𝒟` with (a) and (b). (a) `M` consists of
Schwartz–Bruhat functions and is stable under translation. `𝒟` maps `M` to automorphic functions on
`U(W)`. It is equivariant at `S` for the inverse of `υ ^ card b |·| ^ (card b / 2)` of the
determinant. It is invariant under the integral points elsewhere (`IsEquivariantLift`). (b) Let `Ψ`
be locally constant with a matched function `Φ`: both are supported on blocks of integral invertible
`k`, where their values differ by `𝔠.semilocalChar (det k)`, for the character
`𝔠.semilocalChar : t ↦ ν (t / t̄)` at `S`. Then `Ψ` lies in `M`, and
`𝒟 Ψ = thetaLarge Φ - c • thetaSmall Ψ`. -/
lemma exists_isEquivariantLift_eq_thetaLarge_sub_smul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n)
    {v : PairFock E s t}
    {v' : PairFock E s t'} (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v') (c : ℂ) :
    ∃ (M : Submodule ℂ (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ))
      (𝒟 : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ),
      -- (a) `𝒟` is an equivariant map from `M` to automorphic functions
      IsEquivariantLift 𝔠 W M 𝒟 ∧
      -- (b) on the second member of a pair of matched functions it is the difference of the two
      -- sides
      ∀ {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
        {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ},
        IsLocallyConstant Ψ → AreMatched O σ 𝔠.semilocalChar Φ Ψ →
          Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by
  -- Let `M` be the space of second members of same-section pairs `(Φ, Ψ)`. The theta integral of
  -- `Φ` for `V` depends only on `Ψ`, linearly; subtract `c` times the theta integral of `Ψ` for
  -- `V'`. The laws of `IsEquivariantLift` hold for each of the two integrals.
  let χ : MulChar (LocProd 𝔠.ramifiedPlaces) ℂ :=
    localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
  obtain ⟨T, hT⟩ := exists_linear_thetaLarge W V 𝔠 σ hn hv
  obtain ⟨T', hT'⟩ := exists_linear_thetaSmall W V' 𝔠 hv'
  have h_sb {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
      (hp : (Φ, Ψ) ∈ sameSectionPairs χ σ) : (Φ ∈ schwartzBruhat fun x ↦ HasLeftInv xᵀ) ∧
        Ψ ∈ schwartzBruhat HasLeftInv := (Submodule.mem_inf.1 hp).1
  have h_diff {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
      (hp : (Φ, Ψ) ∈ sameSectionPairs χ σ) :
      (T - c • T') Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hT Φ Ψ hp, hT' Ψ (h_sb hp).right]
  refine ⟨(sameSectionPairs χ σ).map (.snd ℂ _ _), T - c • T', ⟨?_, ?_, ?_, ?_⟩,
    fun {Φ Ψ} hΨ ⟨h_left, h_right, h_eq⟩ ↦ ?_⟩
  · rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩
    exact (h_sb hp).right
  · -- both theta integrals are automorphic
    rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩
    obtain ⟨h_cont, h_inv⟩ : IsAutFunction W (thetaLarge W V 𝔠 v Φ) :=
      (𝔠.readsAt.isTargetBounded hv (h_sb hp).left).isAutFunction_thetaIntegral
    obtain ⟨h_cont', h_inv'⟩ : IsAutFunction W (thetaSmall W V' 𝔠 v' Ψ) :=
      (𝔠.readsAt.star.isTargetBounded hv'
        (h_sb hp).right.transpose_mem_schwartzBruhat).isAutFunction_thetaIntegral
    rw [LinearMap.snd_apply, h_diff hp]
    exact ⟨by fun_prop, fun γ hγ x ↦ by simp [h_inv γ hγ x, h_inv' γ hγ x]⟩
  · -- the translate of a same-section pair by the inverse of the component of `g` at
    -- `𝔠.ramifiedPlaces` is again a same-section pair
    rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩ g hg
    have hq : (χ (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det • fun x ↦
      Φ (x * (atPlaces 𝔠.ramifiedPlaces g⁻¹).val),
        fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) ∈ sameSectionPairs χ σ := by
      simpa only [map_inv (atPlaces 𝔠.ramifiedPlaces), inv_inv] using
        sameSectionPairs.translate_mem χ σ hp (atPlaces 𝔠.ramifiedPlaces g⁻¹)
    refine ⟨⟨_, hq, rfl⟩, fun x ↦ ?_⟩
    simp only [LinearMap.snd_apply, h_diff hp, h_diff hq, Pi.sub_apply, Pi.smul_apply]
    rw [thetaSmall_translate_mul W V' 𝔠 v' hg (h_sb hq).right,
      thetaLarge_translate_mul W V 𝔠 σ hn v hp hg, sub_div, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  · rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩ k ⟨hk_int, hk_triv⟩ x
    simp only [LinearMap.snd_apply, h_diff hp, Pi.sub_apply, Pi.smul_apply]
    rw [thetaLarge_mul_of_mem_stdLevel W V 𝔠 v (h_sb hp).left hk_int hk_triv,
      thetaSmall_mul_of_mem_stdLevel W V' 𝔠 v' (h_sb hp).right hk_int hk_triv]
  · -- matched functions form a same-section pair: on integral units the factor `|·| ^ (n / 2)` of
    -- `χ` is `1`
    have h_char (k : GL n (LocProd 𝔠.ramifiedPlaces)) (hk : k ∈ intGL n O) :
      χ k.val.det = 𝔠.semilocalChar k.val.det := by
      obtain ⟨k, rfl⟩ := hk
      simp only [χ, ← val_det_apply, GeneralLinearGroup.map_det]
      simp [localChar_apply_of_isUnit]
    have h_match : (Φ, Ψ) ∈ sameSectionPairs χ σ :=
      AreMatched.mem_sameSectionPairs (𝔠.tameLocalChar _)
      ⟨h_left, h_right, fun k hk ↦ by rw [h_eq k hk, h_char k hk]⟩ hΨ
    exact ⟨⟨_, h_match, rfl⟩, h_diff h_match⟩

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parabolic theta terms, equal ranks, and the exchange identity for the large triple

The theta kernel of the dual pair (U(X), U(V)) is unfolded along a splitting of X over W₁ with an
isotropic frame. It becomes a sum of terms `New.Space.Splitting.thetaTerm` indexed by rational
matrices. Take a standard datum v ⊗ Φ, with v real and Φ an explicit function at the finite places
A. Its terms are computed at points n(c, z) m(q, g) of the parabolic subgroup. They are expressed
through the theta functional `New.Exchange.thetaOnRealData` of the smaller pair (W₁, V). For
V = V' ⊕ W₁ this functional factors as a product. Let `𝔠` be a tamely ramified character,
`V = V' ⊕ W₁`, and `X` equal to `W₁` plus a hyperbolic space. Then the identity between the theta
integrals `New.Exchange.thetaLarge` and `New.Exchange.thetaSmall` for standard data follows from an
identity of periods over `[U W₁]`, under conditions on the rank of `W₁`, the signs and the data,
when `W₁` splits off a hyperbolic plane.

## Main definitions and results

* `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero`: the terms are integrable
  (`hasIntegrableTerms_localDatum_of_eq_stdDatum`), each is an explicit factor times a value of
  `New.Exchange.thetaOnRealData` (`thetaTerm_localDatum_of_eq_stdDatum`), and the Fourier
  coefficient of the theta integral at `j • T` (`j` the purely imaginary element of the Weil data)
  vanishes if some signs represent the Gram matrices of all points with non-zero real slice but do
  not represent the matrix T (`centreCoeff_thetaIntegral_localDatum_eq_zero`).
* `New.Exchange.thetaOnRealData_boxProd_eq_mul`: on a product of real data, the functional of the
  datum built from a vector for (W₁, V') and a vector for (W₁, W₁) is the one for (W₁, V') times the
  theta kernel `New.pairTheta` of the pair (W₁, W₁).
* `New.Exchange.thetaLarge_eq_apply_one_of_even_rank`: if `W₁` has even rank and splits off a
  hyperbolic plane, the theta integral of `(W₁, W₁)` on the datum `χ⁻¹ ∘ det` is constant.
* `New.Exchange.RowColExchangeIdentity`: the two theta integrals are proportional on the standard
  data `New.stdRowDatum` and `New.stdColDatum`, with a condition on the size of the factor.
* `New.Exchange.IsPeriodIdentity`: the identity of periods over `[U W₁]` between real slices.
* `New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity`,
  `New.Exchange.rowColExchangeIdentity_of_periods`: the identity for `V = V' ⊕ W₁`, where `X` is
  `W₁` plus a hyperbolic space, follows from an identity of periods over `[U W₁]`, for one character
  and for all characters, when `W₁` splits off a hyperbolic plane.

Notions from other files:
* `New.Space.integrated`: the bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the
  Fock space, f in 𝒮(V), y over real vectors in Fock coordinates.
* `New.Exchange.IntegralFrame.stdDatum`: for a frame with blocks K, I, L and a function G, the
  function y ↦ G(y (K|I)) on integral y, and 0 elsewhere.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

/-!
## Terms of a standard datum at a point of the parabolic subgroup

`New.Exchange.namedVector` is the vector given by a function at the places A, read through π
(`New.Exchange.ReadsAt`), and the vacuum elsewhere. `New.Exchange.realSlice` is the slice of a real
datum for (X, V) at a point of Hom(isotropic frame, V), a real datum for (W₁, V).
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Fintype _root_.Prod _root_.GRHReadable.New.SemilocalField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} (W₁ : Space E n s) (D : X.Splitting W₁ b)
  (V : Space E a t)

variable {W₁} in
/-- The real slice of `v` along `D` vanishes at every adelic matrix `x` whose Gram matrix for the
standard form with signs `t` is not represented by the signs `t'` at the infinite places. -/
def SlicesVanishOutside [IsBaseAdapted D] (t' : b → ℤˣ) (v : PairFock E r t) : Prop :=
  ∀ x : Matrix a b (𝔸 E), realSlice D V x v ≠ 0 → RepresentedBy t' (xᴴ * stdForm E t * x)

/-!
## A product formula for the theta functional on real data
-/

end New.Exchange

/-!
## Equal ranks, and the exchange identity for the large triple from an identity of periods

`[U W]` is the quotient of the adelic unitary group of `W` by its rational points. Integrals over it
are taken against the measure `W.quotMeasure`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.RingHom _root_.RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- The identity of periods over `[U W₁]` for a tame character `𝔠` of weight `μ` (an integer for
each infinite place) and real data `v` of `(X, V' ⊕ W₁)` and `v'` of `(X, V')`, with weight function
`ρ` and period `I₀`. For each real point `h` there is `p` in `U V' × U W₁` with the following
property for all invertible `B`, characters `β`, vectors `f`, matrices `x` and points `g`, `y`. Take
the slice of `v` at `(p h)⁻¹ (B, 0)`, where `p` is read at the infinite places, and move it by `p h`
in the real Weil representation `realPairWeil`, in which `p h` acts by its Fock operator times
`∏_w det ^ (⌊n / 2⌋ - μ w)`. Integrate over `u ∈ [U W₁]` its theta functional for the vector
`f ⊠ (χ⁻¹ ∘ det)` at `(x, 0)` and `(g, y ⊕ u)`, with characters `γ` and `γ β`. The result is
`ρ h * I₀ / (ν(z / z̄) |z|^(n/2))` times the theta functional for `f` at `x` and `(g, y)`, with
characters `γ` and `β`, of the slice of `v'` at `B`. Here `z` is the idele equal to `det B` at the
infinite places and to `1` at the finite places, `ν` is `𝔠.character`, `n` is the rank of `W₁`, and
`γ = rankTwist ν⁻¹ n` is `ν⁻¹ υ ^ ⌊n / 2⌋` with `υ` the splitting character of the Weil data. -/
def IsPeriodIdentity (v : PairFock E r (t' ⊕ᵥ s)) (v' : PairFock E r t')
    (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) : Prop :=
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ n
  ∀ h : GInf E (t' ⊕ᵥ s), ∃ p : G E t' × G E s,
    ∀ (B : GL b (𝔸 E)) (β : AutChar E) (f : 𝒮 (W₁.hom V')) (x : Matrix b n (𝔸 E)) (g : G E s)
      (y : G E t'),
      ∫ u : G E s, thetaOnRealData W₁ (V'.sum W₁) γ (γ * β)
          (Space.boxProd (homSigns_sum_target signs_comp_refl) f
            (namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
          (fromRows x 0) (g, G.sum (y, u))
          (realPairWeil (fun w : NumberField.InfinitePlace E ↦ card n / 2 - μ w) 0
            (1, (G.sum p).1 * h) (realSlice D (V'.sum W₁)
              (G.adeleMatrix ((G.sum p).1 * h, 1)⁻¹ * fromRows B.val (0 : Matrix n b (𝔸 E))) v))
          ∂W₁.quotMeasure =
        ρ h * I₀ / (𝔠.character.baseChange.val (realIdele (infiniteDet B)) *
            √(ideleAbs (realIdele (infiniteDet B))) ^ card n) *
          thetaOnRealData W₁ V' γ β f x (g, y) (realSlice D V' B v')

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RealVectors
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`

Construction of the data at the real places for the identity `New.Exchange.RowColExchangeIdentity`
between the theta integrals of the pairs `(X, V' ⊕ W₁)` and `(X, V')`, where `X` splits over `W₁`.

* `New.Exchange.exists_isSchwartzVector_realSlice_eq`: a Schwartz Fock vector whose slices are a
  bump function times `realWeil 1 v`, scaled so that its slice at 0 for the opposite splitting is
  `v`.
* `New.Exchange.exists_contDiff_witt`: a local form of Witt's theorem for spans: frames near a
  nondegenerate frame `x` lie in the span of a unitary image of `x` that depends smoothly on them.
* `New.Exchange.exists_rowColExchangeIdentity_sum`: two vectors for which
  `New.Exchange.RowColExchangeIdentity` holds for these two pairs, one of them with a prescribed
  slice at 0.

Notions from other files:
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ with dual isotropic frames l, k and
  an isometric embedding i of V₀; `New.Space.Splitting.symm` exchanges k and l. It is adapted
  (`New.Exchange.IsBaseAdapted`) if the frames are orthonormal at the infinite places and integral
  at the finite ones.
* `New.PairFock E s t`: the Fock space of matrices whose `(i, j)` coordinate has the sign
  `t i * s j`, repeated at every infinite place. These signs are `New.homSigns s t`, and repeating
  them at every place is `New.realSigns`.
* `New.realPairWeil γ γ'`: the Weil representation on this Fock space, restricted to a pair of
  unitary groups at the infinite places, twisted by the powers of the determinants with exponents
  `γ` on the second and `-γ'` on the first.
* `New.Exchange.IsSchwartzVector`: all moments of the Fock vector are finite.
* `New.Exchange.realSlice`: the slice of a vector in the mixed Schrödinger–Fock model of an adapted
  splitting.
* `New.Exchange.RowColExchangeIdentity`: two theta integrals are proportional on admissible data,
  with a formula for the absolute value of the factor.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work. See
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.Filter _root_.ContDiff _root_.Matrix.Norms.Elementwise _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space.Splitting _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Fock.MixedModel _root_.Matrix.GeneralLinearGroup _root_.ENNReal _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.New.U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

/-- The real slice at an adelic matrix `x` is the slice at its coordinates at infinity. -/
lemma realSlice_eq_slice_placeMatrices_symm (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    (V : Space E a t) (x : Matrix a b (𝔸 E)) :
    realSlice D V x =
      (isAdapted_homSource D V).mixedModel.slice ((placeMatrices E a b).symm (atRealPlace x)) :=
  rfl

/-- Let `σ` be smooth with compact support, `z` and `k` smooth maps on frames, and `v`, `v₁`
Schwartz vectors (all moments finite) in the Fock spaces `PairFock` of `(W₁, V')` and `(W₁, W₁)`.
Then some Schwartz vector `Φ` in the Fock space of `(X, V' ⊕ W₁)` has slice
`exchangeSection σ k j M κ v v₁ y x` at every adelic matrix with infinite components `x`, for
`y = z ∘ x`. -/
lemma exists_isSchwartzVector_exchangeSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ_cpt : HasCompactSupport σ)
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (hk : ContDiff ℝ ∞ fun y : Matrix (b ⊕ n) b ℂ ↦ (k y : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    {z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ} (hz : ContDiff ℝ ∞ z)
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) {v : PairFock E s t'} {v₁ : PairFock E s s}
    (hv : IsSchwartzVector v) (hv₁ : IsSchwartzVector v₁) :
    ∃ Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s))),
      IsSchwartzVector Φ ∧
      ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ =
        exchangeSection σ k j M κ v v₁ (z ∘ atRealPlace x) (atRealPlace x) := by
  let C := placeMatrices E (b ⊕ n) b
  let S (y : Matrix (b ⊕ n) b ℂ) : Matrix (b ⊕ n) (b ⊕ n) ℂ := k y
  replace hk : ContDiff ℝ ∞ S := hk
  let w (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) := unitaryMovedFrame k (z ∘ x) x
  -- The scalar of the section, times the determinant factor of `realPairWeil`.
  let τ (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : ℂ := (σ (z ∘ x) * σ (w x)) •
    ((∏ p, star (w x p).toRows₁.det ^ (M p * 2)) * κ *
      ((∏ p, (S (z (x p))).det ^ j) * ∏ p, star (S (z (x p))).det ^ M p))
  have section_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) :
      exchangeSection σ k j M κ v v₁ (z ∘ x) x = τ x • realWeil (pairHomInf (1, k ∘ z ∘ x))
        (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁) := by
    simp [exchangeSection, τ, w, S, realPairWeil, ← smul_assoc, -real_smul, zpow_sub₀, division_def,
      inv_eq_conj, GeneralLinearGroup.det_ne_zero, prod_mul_distrib]
  -- `τ` is `σ * σ` times a polynomial in the entries of `x` and `k (z x)` and their conjugates.
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    have w_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : w x = fun p ↦
        signMatrix (t' ⊕ᵥ s) * (S (z (x p)))ᴴ * signMatrix (t' ⊕ᵥ s) * x p :=
      funext fun p ↦ congrArg (· * x p) (U.coe_inv IsHermitianInvolution.mul_self _)
    simp [τ, w_eq, comp_def, det_apply, -real_smul, Matrix.mul_assoc]
    fun_prop
  -- On the support, `x = k y * w x` with `y = z ∘ x` and `w x` in the support of `σ`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine ((hσ_cpt.prod hσ_cpt).image_of_continuous
      (C.symm ∘ fun (p, q) v ↦ S (p v) * q v)).closure_of_subset fun x hx ↦ ?_
    have hσ_ne : σ (z ∘ C x) ≠ 0 ∧ σ (w (C x)) ≠ 0 := mul_ne_zero_iff.1 (left_ne_zero_of_smul hx)
    exact ⟨(z ∘ C x, w (C x)), closure_prod_eq.le (subset_closure hσ_ne),
      by simp [S, w, unitaryMovedFrame]⟩
  -- The entries of the unitary matrix are entries of `k (z x)` or `0`.
  have u_smooth : ContDiff ℝ ∞ fun x ↦ (pairHomInf (1, k ∘ z ∘ C x) : USign
      (realSigns E (homSigns s (t' ⊕ᵥ s)))).val.val := by
    refine contDiff_pi' fun p ↦ contDiff_pi' fun q ↦ ?_
    suffices ContDiff ℝ ∞ fun x ↦
        if p.1 = q.1 then if p.2.2 = q.2.2 then S (z (C x p.1)) p.2.1 q.2.1 else 0 else 0 by
      simpa [pairHomInf, blockDiagonal_apply, pairHom, S, Matrix.one_apply]
    split_ifs <;> fun_prop
  obtain ⟨Φ, hΦ, hΦ_slice⟩ := exists_isSchwartzVector_slice_eq
    (isAdapted_homSource D (V'.sum W₁)).mixedModel
    τ_smooth τ_cpt u_smooth (isSchwartzVector_realBoxProd _ hv hv₁)
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  rw [realSlice_eq_slice_placeMatrices_symm, hΦ_slice, section_eq, Function.comp_apply,
    C.apply_symm_apply]

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RemovingPlanes
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Change of point and sign, and descent of the exchange identity by removing hyperbolic planes

This file records how forms and theta integrals behave under passage to opposite signs and under
change of point. It also descends the exchange identity `New.Exchange.RowColExchangeIdentity`
between theta integrals from a pair of large spaces to the pair with hyperbolic planes removed. For
any number of planes there is a space with an adapted splitting over a given space `W`.

## Main definitions and results

* `New.Exchange.isForm_neg_iff_and_integral_neg`: passing to the opposite signs (`G.neg`, the
  identity on matrices) preserves forms of a given type and integrals over the quotient, if it
  matches the rational points of the two spaces.
* `New.Exchange.exists_thetaLarge_thetaSmall_eq_circle_mul`: triples of spaces with the same signs
  have the same integrals `thetaLarge` and `thetaSmall`, up to one translation and numbers of
  modulus one.
* `New.Exchange.RowColExchangeIdentity.cone`: the identity descends along one plane of adapted
  splittings, to the cone integral of the real vector, if `rk W` is even and `rk V ≥ rk W / 2`;
  `New.Exchange.RowColExchangeIdentity.dualCone` is the case `rk V < rk W / 2`, on the other side of
  Poisson's formula.
* `New.Exchange.exists_rowColExchangeIdentity_removing_planes`: the identity descends along the
  planes of an adapted splitting, if `rk W` is even and `V'` has as many more negative signs than
  `V` as planes.

Notions from other files:
* `New.Exchange.RowColExchangeIdentity W V U μ σ x y ℓ`: the real vectors `x`, `y` are Schwartz
  vectors (all their weighted norms are finite), and for every tame character `𝔠` of weight `μ` the
  theta integrals `thetaLarge` over `[U(V)]` and `thetaSmall` over `[U(U)]` are proportional on
  standard data, with a factor `c` such that `D |c| ^ 2` is
  `lValueProdInt 𝔠 (rk V - rk W / 2) * ℓ 𝔠` for a constant `D` that does not depend on `𝔠`. The
  bijection `σ : b ⊕ r ≃ n` of the index sets of `U`, `V`, `W` orders the rows of the standard data.
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Exchange.realSlice A U x`: the slice at `x` of a real vector for `(W', U)` in the mixed model
  of the splitting `A` of `W'` over `W`, a real vector for `(W, U)`; at `x = 0` it is the zero term.
* `New.stdColDatum χ z`: the standard datum `y ↦ χ⁻¹(det (z y))`, supported on the integral `y` for
  which this determinant is a unit.

## Relation to the literature

See `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

namespace New.Exchange

/-! ## Forms and theta integrals under change of point and sign -/

/-!
## Descent of the exchange identity along hyperbolic planes

The identity passes from `(W ⊕ H, V ⊕ H, U)` to `(W, V, U)` by taking constant terms along the new
isotropic line. On the side of `U` only the zero vector contributes
(`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`); on the side of `V ⊕ H` the constant term is a
cone integral. Throughout, `New.Exchange.realSlice A U 0` gives the zero term along `A` of real
data.
-/

section RemovingPlanes

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Fock _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock.MixedModel

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' p b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {u : b → ℤˣ} {W : Space E n s} {W' : Space E n' s'}

/-- Let `A`, `B` be adapted splittings of `W'` over `W`, and suppose that (`hBA`) the isotropic
frame `B.k` consists of the columns `e` of `A.k` and the inclusions `B.i`, `A.i` of `W` are equal.
Then `A`, `B` have the same zero term (`realSlice` at `0`) on real vectors for `(W', U)`. -/
lemma realSlice_zero_congr (U : Space E b u) (A : W'.Splitting W p) [IsBaseAdapted A]
    {B : W'.Splitting W r} {e : r → p} (hBA : B.k = A.k.submatrix id e ∧ B.i = A.i)
    [IsBaseAdapted B] :
    realSlice A U 0 = realSlice B U 0 := by
  -- The columns of `B.k` are columns of the isotropic frame `A.k`, so `B.k` is orthogonal to `A.k`.
  obtain ⟨h_frame, h_incl⟩ := hBA
  have h_orth : B.kᴴ * W'.J * A.k = 0 := by
    rw [h_frame]
    exact congrArg (·.submatrix e id) A.gram_kk
  simp [realSlice, matrixToVec_zero, ← Pi.zero_def, IsAdapted.mixedModel,
    A.zeroTerm_homSource_congr U h_orth h_incl]

/-- Let `A` split `card p` hyperbolic planes off `W'`, with complement `W`, and let `B` split
`card r` planes off `W`, with complement `V'`, both adapted. For a vector `y` of the Fock space of
`(W', U)`, the zero term along the composite splitting is the zero term along `B` of its zero term
along `A`. -/
lemma realSlice_zero_comp (U : Space E b u) (V' : Space E r' t') (A : W'.Splitting W p)
    (B : W.Splitting V' r) [IsBaseAdapted A] [IsBaseAdapted B] (y : PairFock E s' u) :
    realSlice (A.comp B) U 0 y = realSlice B U 0 (realSlice A U 0 y) := by
  -- Compare the adelic data with these real parts; for adelic data zero terms compose.
  refine eq_of_integrated_zeroTerm_eq (isAdapted_homSource (A.comp B) U) fun f ↦
    (zeroTerm_integrated (isAdapted_homSource (A.comp B) U) y f).symm.trans ?_
  -- The zero term of a datum with the vacuum as real part has the vacuum as real part.
  have h_vac : (A.homSource U).zeroTerm ((W'.hom U).projReal f) =
      (W.hom U).projReal ((A.homSource U).zeroTerm ((W'.hom U).projReal f)) := by
    simpa [slice_vac] using zeroTerm_integrated (isAdapted_homSource A U) Fock.vacVector f
  rw [zeroTerm_homSource_comp, zeroTerm_homSource_comp,
    zeroTerm_integrated (isAdapted_homSource A U), zeroTerm_integrated (isAdapted_homSource B U),
    ← h_vac]
  simp only [realSlice, matrixToVec_zero, Pi.zero_apply, Prod.fst_zero, ← Pi.zero_def]

section OnePlane

/-- One plane, the side of `U`. Let `A` split one hyperbolic plane off `W'`, with complement `W`,
and be adapted. Let `y` be a real Schwartz vector and `z` an integral matrix at the ramified places
of `𝔠`. The constant term along `A`, at the point `(1, g)` of the Levi subgroup, of the theta
integral for `(W', U)` of `y` and the standard datum of `z ∘ pr_W` is the constant `vacuumFactor`
times the theta integral for `(W, U)` of the zero term `realSlice A U 0 y` and the standard datum of
`z`. -/
lemma integral_thetaSmall_lineRadical_eq_mul_thetaSmall (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {y : PairFock E s' u}
    (hy : IsSchwartzVector y) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (g : G E s) :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      thetaSmall W' U 𝔠 y (stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI))
        (lineRadical A q * A.levi (1, g)) ∂radicalMeasure =
      (vacuumFactor (isAdapted_homSource A U)).val *
        thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar z) g := by
  classical
  -- The constant term is a sum over rational vectors `x` of `U`, of which only the isotropic ones
  -- contribute. The term `x = 0` is the right side; the others vanish, since the standard datum
  -- lives on matrices of full rank. Both sides are integrals over `[U(U)]`; compare at `h`.
  let f' : 𝒮 (W'.hom U) := localDatum W' U y
    (fun w ↦ stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) 𝔠.readsAt.star
  simp only [thetaSmall, rankTwist_eq_mul_of_splitting A]
  have h_bounded : IsTargetBounded W' U f' :=
    𝔠.readsAt.star.isTargetBounded hy (stdColDatum_mul_transpose_mem_schwartzBruhat A 𝔠 hz)
  rw [integral_thetaIntegral_lineRadical A _ _ h_bounded, thetaIntegral, ← integral_const_mul]
  congr with h
  let α : AutChar E := rankTwist 𝔠.character n
  let β : AutChar E := WeilData.upsilonU1 ^ card b
  let F : 𝒮 (W'.hom U) := pairWeil W' U (α * WeilData.upsilonU1 ^ card Unit) β (A.levi (1, g), h) f'
  have h_levi (x : Matrix b Unit (𝔸 E)) :
      A.homSlice U x F = pairWeil W U α β (g, h) (A.homSlice U (h⁻¹.adeleMatrix * x) f') := by
    rw [A.homSlice_levi]
    simp
  -- The slices of `f'` are multiples of data for `(W, U)` with the standard datum of `z`.
  have h_slice (x : Matrix b Unit (𝔸 E)) : ∃ (c : ℂ) (v : PairFock E s u), A.homSlice U x f' =
      c • localDatum W U v (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) 𝔠.readsAt.star := by
    rw [← smul_inv_smul (WeilData.scaleIdele E) x]
    exact ⟨_, _, homSlice_localDatum_stdColDatum U A 𝔠 y hz _⟩
  have h_nonzero (x : b → E) (hx : x ≠ 0) : constTermAt A (replicateCol Unit x) F = 0 := by
    -- `constTermAt` is zero by definition at an anisotropic vector.
    by_cases! h_iso : (replicateCol Unit x)ᴴ * U.J * replicateCol Unit x ≠ 0
    · exact ite_eq_right h_iso
    -- An isotropic `x` is the frame of a splitting `X` of `U`.
    obtain ⟨m, s₀, U₀, X, hX⟩ := exists_splitting U (.of_ne_zero hx) h_iso
    have h_term : constTermAt A X.k F =
        θ (W.hom U₀) ((X.homTarget W).zeroTerm (A.homSlice U X.kAdelic F)) := by
      simpa [lineTerm] using constTermAt_smul_k A X one_ne_zero (f := F)
    obtain ⟨c, v, h_eq⟩ := h_slice (h⁻¹.adeleMatrix * X.kAdelic)
    simp only [← hX, h_term, h_levi, h_eq, map_smul, theta_zeroTerm_stdColDatum_eq_zero U X 𝔠 hz,
      smul_zero]
  refine (tsum_eq_single 0 h_nonzero).trans ?_
  have h_zero : A.homSlice U 0 f' = (vacuumFactor (isAdapted_homSource A U)).val •
      localDatum W U (realSlice A U 0 y) (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ)
        𝔠.readsAt.star := by
    simpa [f', IsIntMatrix] using homSlice_localDatum_stdColDatum U A 𝔠 y hz 0
  rw [replicateCol_zero, constTermAt_zero, h_levi, Matrix.mul_zero, h_zero]
  simp [α, β, pairTheta]

/-- The exchange identity `RowColExchangeIdentity W V U μ σ x y ℓ` says that `x`, `y` are Schwartz
vectors of the Fock spaces of `(W, V)`, `(W, U)` and that there is a real `D` such that, for every
tame character `𝔠` of `[U(1)]` of weight `μ`, the theta integral of `(W, V)` at `x` is `c` times
that of `(W, U)` at `y` on standard data (rows ordered by the bijection `σ`), where
`D |c| ^ 2 = L(rk V - rk W / 2) ℓ(𝔠)` and `L = lValueProdInt 𝔠` is a product of `L`-values of `𝔠`.
It depends on `V` only through its signs: the theta integrals of two spaces `V`, `V₁` with the same
signs differ by a factor of modulus one. -/
lemma RowColExchangeIdentity.congr_second_space (U : Space E b u)
    {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (V₁ : Space E r t) {σ : b ⊕ r ≃ n}
    {x : PairFock E s t} {y : PairFock E s u} (h_rel : RowColExchangeIdentity W V U μ σ x y ℓ) :
    RowColExchangeIdentity W V₁ U μ σ x y ℓ := by
  obtain ⟨hx, hy, D, h_rel⟩ := h_rel
  refine ⟨hx, hy, D, fun 𝔠 ↦ ?_⟩
  obtain ⟨a, h_move⟩ : ∃ a : Circle, ∀ (v : PairFock E s t)
      (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s),
      thetaLarge W V₁ 𝔠 v Φ g = a * thetaLarge W V 𝔠 v Φ g := by
    simpa using exists_thetaLarge_eq_mul_thetaLarge W W V₁ V 1 1 (by simp) 𝔠
  -- The factor `c` for `V` is replaced by `a * c`, which has the same modulus.
  obtain ⟨c, h_norm, h_eq⟩ := h_rel 𝔠
  refine ⟨a * c, by simpa [Circle.norm_coe] using h_norm, fun z hz ↦ funext fun g ↦ ?_⟩
  simp [h_move, h_eq z hz, mul_assoc]

/-- The exchange identity `RowColExchangeIdentity W V U μ σ x y ℓ` says: for every split tame
character `𝔠` of `[U(1)]` of weight `μ`, the theta integral `thetaLarge` of `(W, V)` at the Fock
vector `x` is `c` times the theta integral of `(W, U)` at `y` on standard data, with
`D |c| ^ 2 = L(rk V - rk W / 2) ℓ(𝔠)` for a `D` independent of `𝔠` and the product of `L`-values
`L = lValueProdInt 𝔠`. The standard datum `stdRowDatum σ χ w` is `χ⁻¹ ∘ det` of the matrix with the
rows of `w` and of the argument, ordered by `σ`, where that matrix is integrally invertible over the
product `LocProd` of the completions at the ramified places, and zero elsewhere.

Let `A` and `X` be splittings `W' = W ⊕ H` and `V' = V ⊕ H`, where `H` is a hyperbolic plane, both
adapted (frames orthonormal at infinite, integral at finite places). Suppose that for every `𝔠` the
constant term along `A` of the theta integral of `(W', V')` (`planeConstantTerm`) is `γ ≠ 0` times
the theta integral of `(W, V)` at the cone integral of `x` with exponent `z > 0` on the side `β` of
Poisson's formula (the integral of `coneIntegrand` over the maximal compact subgroup for `V'` and
the torus at the infinite places: `β = true` gives `cone`, `β = false` gives `dualCone`), where
`|γ| ^ 2 L(e) = C L(e + 1)` for `e = rk V - rk W / 2`. The constant term is formed from the standard
datum of `w dualI` (`dualI` is the projection to `W`) at `(1, g)`, the other side from that of `w`
at `g`, for integral matrices `w` and adelic unitary `g`. Then the identity for `(W', V', U)` at
`x`, `y` gives the identity for `(W, V, U)`, with the same `ℓ`, at the cone integral of `x` and the
zero term `realSlice A U 0 y`, the value of `y` at `0` in the mixed model of `A`. -/
lemma RowColExchangeIdentity.of_planeConstantTerm_eq (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t}
    (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} {β : Bool}
    {z : ℝ} (hz_pos : 0 < z) {C : ℝ} {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_term : ∀ 𝔠 : SplitTameChar E μ, ∃ γ ≠ (0 : ℂ),
      ‖γ‖ ^ 2 * lValueProdInt 𝔠 (card r - card n / 2) =
        C * lValueProdInt 𝔠 (card r - card n / 2 + 1) ∧
      ∀ w : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O w → ∀ g : G E s,
        planeConstantTerm 𝔠 V' A σ' x w 1 g =
          γ * thetaLarge W V 𝔠
            (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
              coneIntegrand A X μ β z x q ∂.prod .haar .haar)
            (stdRowDatum σ 𝔠.semilocalChar w) g)
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ
      (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z x q ∂.prod .haar .haar)
      (realSlice A U 0 y) ℓ := by
  obtain ⟨hx, hy, D, h_rel⟩ := h_rel
  let κ : ℂˣ := vacuumFactor (isAdapted_homSource A U)
  refine ⟨isSchwartzVector_integral_coneIntegrand A X μ β hz_pos hx,
    isSchwartzVector_slice _ _ hy, D * C / ‖κ.val‖ ^ 2, fun 𝔠 ↦ ?_⟩
  obtain ⟨γ, hγ_ne, hγ, h_const⟩ := h_term 𝔠
  obtain ⟨c, hc : D * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card r' - card n' / 2) * ℓ 𝔠, h_eq⟩ := h_rel 𝔠
  refine ⟨c * κ / γ, ?_, fun w hw ↦ funext fun g ↦ mul_left_cancel₀ hγ_ne ?_⟩
  · have h_rank : (card r' - card n' / 2 : ℤ) = card r - card n / 2 + 1 := by
      grind [A.card_eq, X.card_eq, card_unit]
    calc D * C / ‖κ.val‖ ^ 2 * ‖c * κ / γ‖ ^ 2 = C * (D * ‖c‖ ^ 2) / ‖γ‖ ^ 2 := by simp [field]
      _ = C * lValueProdInt 𝔠 (card r - card n / 2 + 1) * ℓ 𝔠 / ‖γ‖ ^ 2 := by
          rw [hc, h_rank, mul_assoc]
      _ = lValueProdInt 𝔠 (card r - card n / 2) * ℓ 𝔠 := by
          rw [← hγ]
          field
  · -- Take constant terms along `A` of the identity for `(W', V', U)`.
    rw [← h_const w hw g]
    calc planeConstantTerm 𝔠 V' A σ' x w 1 g
      _ = c * ∫ q, thetaSmall W' U 𝔠 y
          (stdColDatum 𝔠.semilocalChar (w * (adaptedFrame 𝔠.readsAt A).dualI))
          (lineRadical A q * A.levi (1, g)) ∂radicalMeasure := by
        simp only [planeConstantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul, map_one,
          h_eq _ (hw.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI)]
      _ = c * (κ * thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar w) g) := by
        rw [integral_thetaSmall_lineRadical_eq_mul_thetaSmall U A 𝔠 hy hw]
      _ = γ * ((c * κ / γ) •
          thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar w)) g := by
        rw [Pi.smul_apply, smul_eq_mul]
        field

end OnePlane

end RemovingPlanes

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.TheoremForPartners
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exchange of theta integrals for matched functions and for data modulo an ideal

The exchange identity compares the theta integrals to U(W) from two spaces of complementary ranks.
For matched functions at the ramified places of a tame character, it holds with a constant whose
absolute value is expressed, up to a factor free of the character, through L-values and the ratio
`New.Exchange.equalRankThetaRatio`. This ratio is the squared absolute value of the theta integral
in equal rank, divided by the product of L-values `L_*` at half the rank of the space. For a
suitable Schwartz vector it is a nonzero constant that does not depend on the character. Together
these give the exchange theorem for finite data given by functions on matrices over `O_E / 𝔪`.

## Main definitions and results

* `New.Exchange.exchange_of_matches`: the exchange identity, with the constant measured by
  `New.Exchange.lValueProdInt` and `New.Exchange.equalRankThetaRatio`.
* `New.Exchange.exists_equalRankThetaRatio_eq_const`: the value of that ratio on `H ⊕ W`, for `W` of
  rank `2 k + 2 q` with `q` negative signs and `k ≤ μ`.
* `New.Exchange.exchange_theorem`, `New.Exchange.exchange_identity`: the exchange theorem, for one
  choice and for all choices of splitting characters.

Notions from other files:
* `New.PairFock E s t` is the Fock space of real data for a pair of spaces with signs `s`, `t`. A
  vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N v`
  are finite.
* `New.Exchange.thetaIntegral S T a b f` is the function g ↦ ∫ θ^{S,T}_{a,b}(f)(g,h) dh on U(S), the
  integral of the theta kernel `New.pairTheta` over [U(T)]. `New.Exchange.thetaLarge` and
  `New.Exchange.thetaSmall` are its cases for a datum v ⊗ Φ: Φ is read at the ramified places of a
  tame character, or Φ of the transpose is read at their conjugates.
* `New.Exchange.SplitTameChar.semilocalChar` is the character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as
  an idele supported on S, extended by 0 to non-invertible elements.
* `New.Exchange.lValueProd` is the number `L_*(e)` = (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e}
  |L^S(z, ν)|²; `New.Exchange.lValueProdInt` extends it to integers by `L_*(-e) = L_*(e)⁻¹`.
* `υ` is the splitting character of the Weil data, `upsilonU1` its restriction to the norm-one
  ideles, and `rankTwist a n` is the character `a υ ^ ⌊|n| / 2⌋` of [U(1)].
* `AreMatched O σ χ Φ Ψ` says that `Φ` and `Ψ` are supported on the last rows of `k⁻¹` and the first
  columns of `k`, for `k` invertible over `O` and split by `σ`, and differ there by `χ (det k)`.
* `stdRowDatum σ χ z` and `stdColDatum χ z` are the standard functions of an integral matrix `z`:
  they send `x` to `χ⁻¹` of the determinant of `z` stacked on `x`, respectively of `z * x`, and to
  zero where this is not defined over the integers.
* `localDatum S T v Φ r` is the vector with real part `v`, the function `Φ` at the places that `r`
  reads, and the vacuum elsewhere; `modDatum S T 𝔪 Φ v` is the same for a function `Φ` modulo `𝔪`.

## Relation to the literature

Let V and V' be hermitian spaces of type `New.Space` over a CM field with `New.WeilData` whose ranks
and negative signs add up to those of W, which has q negative signs, with 2q + 2 ≤ rk W and rk
V − rk V' = 2e ≥ 0, and let the weights μ satisfy rk W ≤ 2μ + 2q. Then theta integrals over U(V) and
U(V') agree on matched ramified data up to a nonzero constant c, so theta lifts can be exchanged.
Only |c|² is given, up to an uncomputed factor: it is sized by the conductor and the Hecke L-values
at 1,…,e. Equal theta lifts of characters of complementary groups are known for trivial characters
(Siegel–Weil) and for O(3), O(1) to Mp(2). Related work: Snitz, Theta correspondence of automorphic
characters, J. Number Theory 122 (2007), arXiv math/0509486; Erez, Morphisms of global theta lifts
of non-trivial automorphic characters of orthogonal groups, arXiv 2401.13469, 2024; Gan–Qiu–Takeda,
The regularized Siegel–Weil formula (second term identity) and the Rallis inner product formula,
2014.
-/

noncomputable section

namespace New.Exchange

/-!
## The exchange identity for matched functions

`New.Exchange.exchange_of_matches` compares the theta integrals to U(W) from two spaces V and U of
complementary ranks. The identity at the top of the tower descends by removing planes
(`exists_rowColExchangeIdentity_of_even_rank`), passes from standard data to all matched functions
(`thetaLarge_eq_smul_of_areMatched`), and is translated from `(W, U⁻)` back to `(U, W)`
(`exists_mul_thetaSmall_adjointDatum_eq_mul_integral`).
-/

section ExchangeCore

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] {n r b : Type} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}

/-- Let `W` have even rank, split by `σ` into `b` and `r`, let `𝔠` be a tame character: a character
`ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places, and put `γ = rankTwist ν⁻¹ n = ν⁻¹ υ ^ (rk W / 2)`. There is
a number `d` of modulus one with the following property. Let `Ψ` be a Schwartz–Bruhat function on
left invertible matrices that is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹`
and `Ψ` on the first columns of `k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`,
and there `Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `U⁻ = flipSpace U` be the opposite space and
`y^ad = adjointDatum y` the image of `y` under passage to adjoint maps. Then for `g` in the adelic
group `U(W) = G E s`, `γ (det g)` times `thetaSmall`, the theta integral of `(W, U⁻)` over `[U(U⁻)]`
with characters `ν υ ^ (rk W / 2)`, `υ ^ rk U`, real part `y^ad` and `x ↦ Ψ xᵀ` at the conjugates of
`S`, is `d` times the integral over the quotient `[U(U)]` of the theta kernel `pairTheta` of
`(U, W)` with characters `γ`, `γ`, real part `y` and `Ψ` at `S`. -/
lemma exists_mul_thetaSmall_adjointDatum_eq_mul_integral (W : Space E n s) (U : Space E b u)
    (σ : b ⊕ r ≃ n)
    (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        ∀ g : G E s,
        (rankTwist 𝔠.character⁻¹ n).val g.det * thetaSmall W (flipSpace U) 𝔠 (adjointDatum y) Ψ g =
          d * ∫ h : G E u, pairTheta U W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
            (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by
  -- The flip changes the theta kernel by a constant `d` and the datum by a constant `a`.
  obtain ⟨d, hd, h_flip⟩ :=
    exists_pairTheta_flip star_normNegOne_mul_self rfl U W (flipSpace U) 1
      (by simp [flipSpace, G.adeleMatrix_one, ← ext_iff]) (rankTwist 𝔠.character⁻¹ n)
  obtain ⟨a, ha, h_datum⟩ := exists_localDatum_adjointDatum_eq_smul W U σ 𝔠 y
  refine ⟨a * d, by rw [norm_mul, ha, hd, mul_one], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  obtain ⟨k, hk⟩ := h_even
  -- `G.neg` carries the integral over `[U(U⁻)]` to the one over `[U(U)]`; compare the characters.
  have h_neg (F : G E (-u) → ℂ) :
      ∫ h : G E (-u), F h ∂(flipSpace U).quotMeasure =
        ∫ h : G E u, F (G.neg h) ∂U.quotMeasure :=
    (isForm_neg_iff_and_integral_neg U (flipSpace U) (neg_mem_flipSpace_Gamma_iff U)).2 F
  rw [thetaSmall, thetaIntegral, h_datum Φ Ψ hΨ hΦΨ, h_neg, ← integral_const_mul,
    ← integral_const_mul]
  congr with h
  -- As `card n = 2 * k`, the characters of the two kernels differ by `γ (det g)`.
  rw [mul_assoc, ← h_flip _ _ h g h.neg (by simp [G.adeleMatrix_neg, G.adeleMatrix_one])]
  simp [pairTheta, pairWeil, pairChar_apply, circleChar_inv_apply, G.det_neg, rankTwist, hk,
    pow_mul', field]

end ExchangeCore

/-!
## The value of the equal rank theta integral

For `W₀ = H ⊕ W` of even rank and a Schwartz vector `v`, the theta integral of `(W₀, W₀)` on `v` and
the datum `χ⁻¹(det)` is a constant `I₀(v)`. Let `rk W = 2 k + 2 q`, where `q` is the number of
negative signs of `W`, and `k ≤ μ`. We find `v` with `|I₀(v)| ^ 2 = C L_*(rk W₀ / 2)`, where `C ≠ 0`
does not depend on the character (`exists_equalRankThetaRatio_eq_const`). The value for the standard
positive definite `W` (`exists_equalRankThetaRatio_const_ne_zero`) is carried up one hyperbolic
plane at a time; the ratio depends only on the signs of `W₀` (`equalRankThetaRatio_eq_of_signs_eq`).

Let `J` be positive definite of rank `2 k`, `k ≤ μ`, and `Y = H ⊕ J`. For a space `X` write
`r_X(v) = |I(v)(1)| ^ 2 / L_*(rk X / 2)` (`equalRankThetaRatio`), where `I(v)` is the theta integral
of `(X, X)`. Put `L_*(-k) = L_*(k)⁻¹`.

1. Non-vanishing (`exists_equalRankThetaRatio_ne_zero`). Fix the character, and suppose `r_Y(v) = 0`
   for all `v`. The periods that compute the Fourier coefficients for `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` are
   then zero, so this theta integral vanishes on standard data at every Schwartz vector
   (`thetaLargeVanishes_of_equalRankThetaRatio_eq_zero`). Vanishing descends along the `2 k + 1`
   planes to `(J, 0)` (`ThetaLargeVanishes.of_add_planes`, which uses the functional equation of
   `L`). But there the integral of the vacuum is a volume, not zero.
2. The identity used twice (`exists_equalRankThetaRatio_sq_eq`). Fix `v` for `(Y, Y)`. The identity
   for `(J, J, 0)` gives `y` such that `I(y)` is a constant `c₁` times a volume, with
   `B |c₁| ^ 2 = L_*(k) r_Y(v)`. The identity for `(J, 0, J)`, with `y` on the right, gives a number
   `ξ` and `c₂` with `C |c₂| ^ 2 = L_*(-k) r_Y(v)`. Integrating the theta kernel of `y` over both
   groups, in both orders, gives `ξ = c₁ c₂`. So `r_Y(v) ^ 2 = B C |ξ| ^ 2`, where `B`, `C`, `ξ` do
   not depend on the character.
3. The first floor (`exists_equalRankThetaRatio_const_ne_zero`). For the `v` that step 1 gives for
   one character, `r_Y(v) ≥ 0` is one nonzero number for all characters.
4. Adding a plane (`exists_equalRankThetaRatio_add_plane`). Let `W' = W ⊕ H` and `rk W = 2 d`. Given
   `v` for `(W, W)`, choose `v'` for `(W', W')` whose cone integral has the theta integrals of `v`.
   The constant function `I(v')` equals its constant term `κ I(v)(1)`, and `|κ| ^ 2` is a constant
   times `L_*(d + 1) / L_*(d)`.
-/

/-!
## The exchange theorem for data modulo an ideal

`New.Exchange.exchange_theorem` exchanges a theta integral over `[U(V)]` for one over `[U(V')]`, for
finite data given by functions on matrices over `O_E / 𝔪`. It is deduced from
`New.Exchange.exchange_of_matches`, the same exchange for data on the completions at the primes of
`𝔪`, and the value `New.Exchange.exists_equalRankThetaRatio_eq_const`.
-/

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleCombinations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Graded lattices, integrality away from q and admissible combinations of translates

This file provides tools for the computations at the finite places of the seesaw. A grading
(`New.Grading`) presents a hermitian space `V` as `X` plus a string of `s` basis vectors, and
`New.gradedLatticeBasis` is an explicit basis of a lattice in it, unimodular when `N = π π̄`.
Integrality lemmas handle numbers integral away from `q` and `l`-adic units.
`New.Seesaw.IsAdmissibleCombination v A n d p B z` says that `z = ∑ r(x) v(x)` with `r` finitely
supported in `A`, denominator `d` away from `n`, and size `B` when `p` holds. Moved vacua
(translates of the vacuum vector of the Weil representation, moved by a finite unitary element) and
the values of the operators `V.schrodingerOp` attached to functions modulo `𝔪` are such
combinations of translates.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.isUnimodular_gradedLatticeBasis_gram`: if `N = π π̄`, the Gram matrix of
  `New.gradedLatticeBasis` is hermitian and invertible over every subring.
* `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix`: for `N > 0` the form is
  congruent over `ℂ` to a diagonal of signs, `(s + 1) / 2` of them negative.
* `New.Seesaw.IsAdmissibleCombination.bind`: substitution; denominators and sizes multiply. The
  rules for scalars, bilinear maps and pure tensors follow from it.
* `New.Seesaw.isAdmissibleCombination_weil_vacElem`,
  `New.Seesaw.isAdmissibleCombination_schrodingerOp`: moved vacua and the values of
  `V.schrodingerOp` are admissible combinations of translates.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.gradedGram e N`: the Gram matrix of X plus a string of length s: the identity on X; string
  vectors a, b with a + b = s − 1 pair to 1, or to −N if a = b.
* `New.finMultiplier`: for g in the finite adelic unitary group `New.Gf`,
  Δ_f(g) = υ(det u)|det u|^(−1/2), with υ the splitting character of the Weil data and u a chosen
  invertible matrix with uÔⁿ = Ôⁿ ∩ g⁻¹Ôⁿ.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Lattices of graded spaces and admissible coefficients

* `New.Seesaw.IsSplitSquarefree`: `N = π π̄`, where `π` is a uniformiser at the places of `P` and a
  unit elsewhere, and no place of `P` has its conjugate in `P`.

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

/-! ## Integrality away from q and above a prime l -/

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

section AdmissibleComb

open _root_.Finsupp _root_.GRHReadable.Function _root_.Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

namespace New.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of the
`v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum `∑ r x • v x` over points of
`A` in which each `d * r x` is integral at the primes coprime to `n` and, if `p` holds,
`∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a combination, and let `z'` be
one of the `v' y`, `y ∈ A'`, with denominator `d'` and size `B'`. For a bilinear map `b`, the value
`b z z'` is an admissible combination of the `b (v x) (v' y)`, `(x, y) ∈ A × A'`, with denominator
`d d'` and size `B |B'|`. -/
lemma map_bilinear {v' : α' → Z'} {d' : ℕ} {B' : ℝ} {z' : Z'}
    (hz : IsAdmissibleCombination v A n d p B z) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W) (hz' : IsAdmissibleCombination v' A' n d' p B' z') :
    IsAdmissibleCombination (fun x : α × α' ↦ b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|)
      (b z z') := by
  -- Expand `z` in the first variable, then `z'` in the second.
  have h_left : IsAdmissibleCombination (fun x ↦ b (v x) z') A n d p B (b z z') :=
    hz.map (b.flip z')
  refine h_left.bind d' B' (fun x hx ↦ ?_) dvd_rfl fun _ ↦ le_rfl
  exact (hz'.map (b (v x))).bind_one fun y hy ↦ single (x, y) ⟨hx, hy⟩

end New.Seesaw.IsAdmissibleCombination

end AdmissibleComb

open _root_.GRHReadable.Function _root_.Function in
/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of vectors
`w x`, over a set of indices `x`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • w x` over that set in which each `d * r x` is integral at the primes coprime to `n` and, if
`p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let each `f i`, `i < m`, be such a
combination of the vectors `v i (s, t)` with `s ∈ A (2 i)` and `t ∈ A (2 i + 1)`. Then the pure
tensor `f (m - 1) ⊗ ⋯ ⊗ f 0` is an admissible combination, over the families `y` with all
`y j ∈ A j`, of the pure tensors of the `v i (y (2 i), y (2 i + 1))`, with denominator `d ^ m` and
size `|B| ^ m`. -/
lemma New.Seesaw.IsAdmissibleCombination.pure {n : ℕ} {p : Prop} {α : ℕ → Type*} {F : ℕ → Type}
    [∀ j : ℕ, AddGroup (α j)] [∀ j : ℕ, AddCommGroup (F j)] [∀ j : ℕ, Module ℂ (F j)]
    {v : ∀ i : ℕ, α (2 * i) × α (2 * i + 1) → F i} {A : ∀ j : ℕ, AddSubgroup (α j)}
    {f : ∀ i : ℕ, F i} (d : ℕ) (B : ℝ) (m : ℕ)
    (hf : ∀ i < m, IsAdmissibleCombination (v i) (A (2 * i) ×ˢ A (2 * i + 1)) n d p B (f i)) :
    IsAdmissibleCombination
      (fun y : ∀ j : ℕ, α j ↦ TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m)
      {y : (j : ℕ) → α j | ∀ j : ℕ, y j ∈ A j} n (d ^ m) p (|B| ^ m) (TensorChain.pure f m) := by
  induction m with
  | zero =>
    -- The empty tensor is `1` for every family, in particular for `y = 0`.
    rw [pow_zero, pow_zero]
    exact single 0 (by simp)
  | succ m ih =>
    -- Tensor the first `m` factors with the last (`map_bilinear`), then merge a point `s` for the
    -- former and a pair `t` for the latter by updating the coordinates `2 m`, `2 m + 1` of `s`.
    let w (y : ∀ j : ℕ, α j) : TensorChain F m :=
      TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m
    have h_tensor : IsAdmissibleCombination
        (fun x : (∀ j : ℕ, α j) × α (2 * m) × α (2 * m + 1) ↦ v m x.2 ⊗ₜ[ℂ] w x.1)
        ({y | ∀ j : ℕ, y j ∈ A j} ×ˢ A (2 * m) ×ˢ A (2 * m + 1)) n (d ^ m * d) p (|B| ^ m * |B|)
        (f m ⊗ₜ[ℂ] TensorChain.pure f m) :=
      (ih fun i hi ↦ hf i (by lia)).map_bilinear (TensorProduct.mk ℂ _ _).flip (hf m (by lia))
    -- By definition, the pure tensor of length `m + 1` is `f m ⊗ₜ` the one of length `m`.
    rw [pow_succ, pow_succ]
    refine h_tensor.of_eq_isOfFinOrder_smul fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
    let y : ∀ j : ℕ, α j := update (update s (2 * m) t.1) (2 * m + 1) t.2
    have h_init : w y = w s := TensorChain.pure_congr (by grind)
    refine ⟨1, .one, y, by grind [SetLike.mem_coe], ?_⟩
    change v m t ⊗ₜ[ℂ] w s = (1 : ℂ) • v m (y (2 * m), y (2 * m + 1)) ⊗ₜ[ℂ] w y
    simp [h_init, y]

/-!
## Moved vacua as admissible combinations

A translate of the vacuum moved by a finite unitary element is a multiple of a sum, over lattice
classes, of translates of the vacuum times roots of unity.
-/

/-!
## Values of `schrodingerOp` as admissible combinations

By finite Fourier inversion, the operator attached to a function modulo `𝔪` sends a vector to an
admissible combination of translates.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

/-! ## Determinant count and character exponent at each infinite place -/

namespace New.Data

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`New.Data.signsW` and whose doubled parameter is `New.Data.paramW`; here `1 ≤ j ≤ m`.
-/

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- For c ≠ 0 and a tame character ϑ, the finite places of E dividing the modulus
`D.twistModulus ϑ c` are exactly the chosen places (`New.Data.IsChosen`) together with the places in
the set Q of ϑ. -/
lemma places_twistModulus {c : ℕ} [NeZero c] (ϑ : D.TameChar) :
    (D.twistModulus ϑ c).places = {w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q := by
  simp [Rows.places_levelModulus, levelPlaces, range_chosenPlace]

end TwistTameness

end New.Data

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.RowChain
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Units

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- For s in 𝖦, a chosen element of K₀ on Y_m reducing to diag(s, 1) at the chosen places above p₀,
p₁ and to 1 at Q. -/
def firstBlockLift (ϑ : D.TameChar) (s : D.chosenGL) :
    stdLevel D.E (BlockIndex D.RowIndex (Fin D.t) D.m) :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s)

end New.Data

end RowChain

end
end GRHReadable
end


