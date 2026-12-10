-- Prove2me | Definitions.hex_1e.hex_3b.Def_GRHReadableT145
-- name    : GRHReadableT145
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:44:12.767359+00:00
-- url     : https://prove2.me/theorems/1e3b5736-09ca-55a1-86db-12ec99b27a5a
-- title:
--   Definitions bundle GRHReadableT145 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 88 declarations of that development: 25 definitions, 1 inductive type or structure, 3 instances and 59 theorems. The definitions and types are `GRHReadable.New.Data.FormX`, `GRHReadable.New.Data.HasFields`, `GRHReadable.New.Data.cyclotomicConductor`, `GRHReadable.New.Data.entrySign`, `GRHReadable.New.Data.piNPlaces`, `GRHReadable.New.DescentPair.IsOrthogonalToFalseLifts`, `GRHReadable.New.DescentPair.IsTestForm`, `GRHReadable.New.DescentPair.chosenGLRep`, `GRHReadable.New.DescentPair.conjKernel`, `GRHReadable.New.DescentPair.falseLiftsAt`, `GRHReadable.New.DescentPair.formAction`, `GRHReadable.New.DescentPair.groupAlgAction`, `GRHReadable.New.DescentPair.heckePolyOnForms`, `GRHReadable.New.DescentPair.identityBlockIndicator`, `GRHReadable.New.DescentPair.levelChar`, `GRHReadable.New.DescentPair.liftHeckeRoot`, `GRHReadable.New.DescentPair.normalizedDescent`, `GRHReadable.New.DescentPair.rankDiff`, `GRHReadable.New.Exchange.IsConjKernelPair`, `GRHReadable.New.LevelPlaces.LevelForm.integralForms`, `GRHReadable.New.LevelPlaces.TwistGL`, `GRHReadable.New.LevelPlaces.twistResidue`, `GRHReadable.New.LevelPlaces.twistResidueLift`, `GRHReadable.New.Selmer.crystallineLoss`, `GRHReadable.New.Space.periodPairing`, `GRHReadable.New.fockRowSubst`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Cuspidality`, `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.Adelic.AutomorphicForms.UnipotentRadical`, `Lib.General.Algebra.LevelModulus`, `Lib.Weil.CompactLift.DefiniteThetaLift`, `Lib.Weil.Lift`, `Lib.Weil.Seesaw`, `New.Congruences.LocalLoss.Basic`, `New.Derivatives.Field.ChosenPlaces`, `New.Determinant.AuxiliaryForms.RegularParameters`, `New.OneLift.TestedForms`, `New.Reduction.Data.AdmissibleData`, `New.Reduction.Data.Existence`, `New.Reduction.Data.LevelAndTwists`, `New.Reduction.Data.Magnitudes`, `New.UpperBound.Objects.AuxiliaryPair`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.LabelsAndIndexTypes`, `New.UpperBound.Objects.LiftChains`.
--
--   **Imports.** It imports the bundles `GRHReadableT126`, `GRHReadableT127` and `GRHReadableT128` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT158`, `GRHReadableT159`, `GRHReadableT160`, `GRHReadableT161`, `GRHReadableT162`, `GRHReadableT163`, `GRHReadableT166` and `GRHReadableT167`; the statements `GRHReadable.New.Data.exists_log_norm_inner_trivialLift_eq` and `GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_05.hex_9a.Def_GRHReadableT126
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_24.hex_28.Def_GRHReadableT128

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.UnipotentRadical
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The mean along a unipotent radical vanishes; reduction in the radical

This file defines the adelic unipotent radical `New.unipotentRadical` of the stabiliser of the
span of the columns of an isotropic adelic matrix. A bounded continuous function that is fixed by
right convolution with a cusp kernel `e` (`New.IsCuspKernel`) and invariant under the rational
points of the radical, of finite covolume, has mean zero along the radical. From this it derives a
bound by the oscillation for such functions. It also gives the matrix algebra for the reduction
step, `New.Reduction.radicalElem` and `New.Reduction.IsIntBounded`, which moves an adelic point of a
unipotent radical close to `1` by a rational element.

## Main definitions and results

* `New.Space.integral_unipotentRadical_eq_zero`: the mean along the radical vanishes.
* `New.unipotentRadical`: the points `g` of the adelic unitary group that fix the span `A` of the
  columns of `a` pointwise and satisfy `uᴴ J (g v) = uᴴ J v` for all `u`, `v` in `A^⊥`, where
  `J = stdForm E s`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places (in the coordinates x⁻¹ X this
  form is the adelic matrix `stdForm E s`); `V.Γ` is its group of rational points in the adelic
  group G = G_∞ × G_f, and `V.move g` has the point xg.
* `New.realConv`: R(k)F(g) = ∫ k(x) F(gx) dx over G_∞ (`New.GInf`, one copy of U(diag s) for each
  infinite place of E), for k on G_∞ and F on G.
* `New.IsCuspKernel`: a minimal idempotent for convolution on G_∞ that decays polynomially and is
  reproduced by a compactly supported function.
* `New.dilationGroup a`: the pairs (g, c) such that g is the scalar c on the columns of a and
  wᴴ J (g v) = wᴴ J v for all v, w orthogonal to these columns.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.Cuspidality` for sources.
-/

/-! ## The mean along a unipotent radical vanishes -/

/-!
## Unipotent radical elements and bounded adelic matrices

Algebra for the reduction step, which moves an adelic point of a unipotent radical close to `1` by a
rational element. The algebra is done for square matrices over a commutative ring `R` with
involution and a hermitian unit `J`.

* `New.Reduction.IsIntBounded`: adelic matrices that are integral at the finite places and of
  operator norm at most `r` at the infinite ones, with the behaviour of the bound under `star`,
  multiples, products and differences.
-/

section UnipotentReduction

open _root_.RightActions _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Subgroup _root_.Subgroup

namespace New.Reduction

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
  {J a y e : Matrix n n R}

-- In this namespace `simp` unfolds `New.Reduction.radicalElem`.
attribute [scoped simp] radicalElem

/-- Reduction in the radical of an isotropic matrix `a`. Let `J` be hermitian and invertible,
`aᴴ J a = aᴴ J y = 0` and `y e + 2 b s aᴴ J = 1`, so that the columns of `y` span `a^⊥`, and let
`u` fix `a` and act trivially on `a^⊥ / a`. Let `r` be any map on matrices; think of `r c` as a
lattice point near `c`, and of `s` as a scaling. Then there are matrices `c`, `d` and an element `x`
of `U J` with matrix `radicalElem J ((a (r d) - y (r c)) s aᴴ)` such that `x` fixes `a` and acts
trivially on `a^⊥ / a`, and `x u` is `radicalElem J ((y (c - r c) - a (d - r d)) s aᴴ)`. -/
lemma exists_radicalElem_mul_eq {u : U J} (hu : (u, 1) ∈ dilationGroup a) (hJ : Jᴴ = J)
    (hJ_unit : IsUnit J) (b s : Matrix n n R) (r : Matrix n n R → Matrix n n R)
    (ha : aᴴ * (J * a) = 0) (hy : aᴴ * (J * y) = 0) (h_split : y * e + 2 * b * s * aᴴ * J = 1) :
    ∃ (c d : Matrix n n R) (x : U J),
      (x : Matrix n n R) = radicalElem J ((a * r d - y * r c) * s * aᴴ) ∧
      (x, 1) ∈ dilationGroup a ∧
      (x : Matrix n n R) * (u : Matrix n n R) =
        radicalElem J ((y * (c - r c) - a * (d - r d)) * s * aᴴ) := by
  -- `u` is `radicalElem J (z aᴴ)` with `z = y c s`, and `x` is `radicalElem J (w aᴴ)`. The
  -- product has the parameter `w + z - a wᴴ J z`, and `d` is chosen so that `wᴴ J z = d s`.
  let c : Matrix n n R := e * (u - 1 - a * (b * s)ᴴ * J * u) * b
  let d : Matrix n n R := -(y * r c * s)ᴴ * J * y * c
  let w : Matrix n n R := (a * r d - y * r c) * s
  have hu_eq : (u : Matrix n n R) = radicalElem J (y * c * s * aᴴ) := by
    simpa only [c, mul_assoc] using eq_radicalElem_of_mem_dilationGroup hu hJ hJ_unit ha hy
      (b := b * s) (by simpa only [mul_assoc] using h_split)
  have hw : aᴴ * (J * w) = 0 := by simp [w, ← mul_assoc, ha, hy, sub_mul, mul_sub]
  have hz : aᴴ * (J * (y * c * s)) = 0 := by simp [form_mul_eq_zero hJ hy, mul_assoc]
  have hd : wᴴ * J * (y * c * s) = d * s := by
    simp [w, d, form_mul_eq_zero hJ hy, sub_mul, mul_assoc]
  have h_param : w + y * c * s - a * (d * s) = (y * (c - r c) - a * (d - r d)) * s := by
    noncomm_ring [w]
  let x : U J := U.of hJ_unit (radicalElem J (w * aᴴ)) (gram_radicalElem hJ ha hw)
  have hx : (x : Matrix n n R) = radicalElem J (w * aᴴ) := rfl
  refine ⟨c, d, x, hx, mem_dilationGroup_of_eq_radicalElem hJ ha hw hx, ?_⟩
  rw [hx, hu_eq, radicalElem_mul hJ ha hw hz, hd, h_param]

variable {E : Type*} [Field E] [CMType E]

variable {r : ℝ} {a b : Matrix n n (𝔸 E)} {t : ℝ}

lemma IsIntBounded.nsmul (ha : IsIntBounded r a) (M : ℕ) : IsIntBounded (M * r) (M • a) :=
  ⟨nsmul_mem ha.1 M, fun w ↦ by grw [map_nsmul, norm_nsmul_le, ha.2 w]⟩

end New.Reduction

end UnipotentReduction
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Cuspidality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Reduction end GRHReadable.New.Reduction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidality bounds, unipotent reduction, rapid decay and finite dimension of forms

This file studies forms of type `e` (`New.Space.IsForm`) on the adelic unitary group of a hermitian
space `V`, for a cusp kernel `e` (`New.IsCuspKernel`). At a point with a short lattice vector,
short vectors span a cusp: a rational isotropic subspace whose radical is covered by its rational
points times a small real ball and a level. A bounded continuous function that is fixed by `e` and
invariant under the rational points of a unipotent radical, of finite covolume, has mean zero along
the radical (`New.Space.integral_unipotentRadical_eq_zero`, in
`Lib.Adelic.AutomorphicForms.UnipotentRadical`). The rational points are cocompact in the radical
of a rational isotropic subspace, so forms are cuspidal. Forms then decay faster than every power
of the height, and those of a fixed level span a finite-dimensional space.

## Main definitions and results

* `New.Space.exists_cuspFrame`: let `N ≠ 0` be a natural number in the different of `E`, `M ≠ 0` and
  `0 < δ ≤ 1`. If the first minimum is less than `(δ / (M κ²))ⁿ`, with `κ = New.cuspConst E n N`,
  short lattice vectors span a rational isotropic subspace `A ≠ 0` and its orthogonal
  (`New.Space.CuspFrame`), and `N_A` lies in `(Γ ∩ N_A) Z_δ J(M)` (`New.Space.RadicalCovered`),
  where `Z_δ` is the real ball of radius `δ` about `1` and `J(M)` is the principal level `M`.
* `New.Space.IsCuspidal`, `New.Space.IsForm.isCuspidal`: cuspidal functions; forms are cuspidal.
* `New.Space.IsCuspidal.norm_le_of_firstMinimum_lt`: at such a point `g`, a cuspidal function of
  level `M` is at most its oscillation under real right translations of size `δ`.
* `New.Space.exists_norm_mul_height_pow_le`, `New.Space.IsForm.mem_rapidFunctions`: forms decay
  faster than every power of the height, uniformly at a fixed level.
* `New.Space.finite_levelSpace`: the forms of a fixed level span a finite-dimensional space.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places (in the coordinates x⁻¹ X this
  form is the adelic matrix `stdForm E s`); `V.Γ` is its group of rational points in the adelic
  group G = G_∞ × G_f, and `V.move g` has the point xg.
* `New.realConv`, `New.Space.IsForm`: R(k)F(g) = ∫ k(x) F(gx) dx over G_∞ (`New.GInf`, one copy of
  U(diag s) for each infinite place of E), for k on G_∞ and F on G. For integrable e, a form of
  type e is a bounded automorphic function fixed by R(e). Here e is a cusp kernel
  (`New.IsCuspKernel`): a minimal idempotent for convolution on G_∞ that decays polynomially and
  is reproduced by a compactly supported function.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.unipotentRadical` (in `Lib.Adelic.AutomorphicForms.UnipotentRadical`): the adelic unipotent
  radical of the stabiliser of the span of the columns of an isotropic matrix.
* `New.Reduction.radicalElem` (in `Lib.Adelic.AutomorphicForms.UnipotentRadical`): the matrix
  `1 + 2 (T - Tᴴ - Tᴴ J T) J`; for hermitian `J` and `T = w aᴴ` with `aᴴ J a = aᴴ J w = 0`, it
  preserves `J`, fixes `a` and acts trivially on `a^⊥ / a`.

## Relation to the literature

Known results: cusp forms decay rapidly, and those of a fixed type and level make up a space of
finite dimension. Here a form is a bounded function reproduced by an integrable minimal idempotent,
with no differential equation. Cuspidality is used as a bound by the oscillation along unipotent
orbits, with an explicit depth, and the cusp is spanned by the shortest vectors of a sorted
Minkowski basis.

Sources: A. Borel, Automorphic forms on reductive groups (Park City lectures), IAS/Park City Math.
Ser. 12 (2007) 7-39, sections 7.6-7.9 and 8.3-8.4; I. Satake, Caractérisation de l'espace des
Spitzenformen, Sém. H. Cartan 10 (1957/58), exp. 9 bis; R. Godement, Série de Poincaré et
Spitzenformen, ibid., exp. 10; R. Godement, The spectral
decomposition of cusp forms, Proc. Sympos. Pure Math. 9 (1966) 225-234; S. Miller and W. Schmid, On
the rapid decay of cuspidal automorphic forms, Adv. Math. 231 (2012), arXiv 1106.2149; G. Muić,
Smooth cuspidal automorphic forms and integrable discrete series, arXiv 1610.05483 (cuspidality
through N. Wallach, On the constant term of a square integrable automorphic form, 1984).
-/

/-! ## The cusp of a point with a short vector; cuspidal functions -/

namespace New

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Submodule _root_.GRHReadable.New.G

open _root_.GRHReadable.New.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

namespace Space

variable {W : Space E n s} {X Y : Matrix n n E}

lemma adelicCoords_injective (W : Space E n s) : Function.Injective W.adelicCoords :=
  fun _ _ h_eq ↦ map_injective (toAdele (E := E)).injective (W.x⁻¹.isUnit.mul_left_cancel h_eq)

lemma adelicCoords_evalInf_ne_zero (hX : X ≠ 0) (w : InfinitePlace E) :
    (W.adelicCoords X).map (evalInf w) ≠ 0 := fun h_zero ↦
  hX (ext_col fun j ↦ W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
    (funext fun i ↦ congrFun₂ h_zero i j))

/-- If the columns of `X` are lattice vectors of length at most `l`, the adelic coordinates of `X`
are integral at the finite places and of operator norm at most `n² l` at the infinite ones. -/
lemma isIntBounded_adelicCoords {l : ℝ} (hX : ∀ j : n, X.col j ∈ W.latticeBall l) :
    IsIntBounded (Fintype.card n * Fintype.card n * l) (W.adelicCoords X) :=
  ⟨fun i j ↦ (hX j).1 i, fun w ↦ l2_opNorm_le_of_apply fun i j ↦
    (PiLp.norm_apply_le (W.archCoords (X.col j)) (w, i)).trans (hX j).2⟩

/-- If a rational point `ν` of `U(J)` embeds into the adelic radical of the span `A` of the columns
of `X`, it fixes `A` and `A^⊥ / A` pointwise over `E`. -/
lemma mem_dilationGroup_of_ratEmbed_mem_radical {ν : U W.J} (hν : W.ratEmbed ν ∈ W.radical X) :
    (ν, 1) ∈ dilationGroup (m := n) X := by
  obtain ⟨h_fixes, h_trivial⟩ := mem_unipotentRadical_iff.1 hν
  have h_act (v : Matrix n n E) :
      (W.ratEmbed ν).adeleMatrix * W.adelicCoords v = W.adelicCoords ((ν : Matrix n n E) * v) := by
    simp [adelicCoords, adeleMatrix_ratEmbed, mul_assoc]
  refine mk_one_mem_dilationGroup_iff.2 ⟨W.adelicCoords_injective ?_, fun v w hv hw ↦ ?_⟩
  · rw [← h_act, h_fixes]
  · refine map_injective (toAdele (E := E)).injective ?_
    change (wᴴ * (W.J * (ν * v))).map toAdele = (wᴴ * (W.J * v)).map toAdele
    rw [← adelicCoords_gram, ← adelicCoords_gram, ← h_act]
    exact h_trivial _ _ (adelicCoords_gram_eq_zero hv) (adelicCoords_gram_eq_zero hw)

end Space

/-- A short lattice vector gives a cusp. Let `W` be a space over the CM field `E` in dimension `n`.
Let `1 ≤ κ`, `0 ≤ θ * κ ≤ 1` and `8 f n · rd ≤ κ`, where `f` is the number of infinite places and
`rd` is the root discriminant of `E`. If the first minimum of `W` (cut off at `1`) is below `θ ^ n`,
there is a cusp of size `θ * κ` (`New.Space.CuspFrame`): a nonzero rational isotropic subspace `A`,
with `A` spanned by lattice vectors of length at most `x` and `A^⊥` spanned by lattice vectors of
length at most `y`, where `x * y ≤ θ * κ`. -/
lemma Space.nonempty_cuspFrame (W : Space E n s) {θ κ : ℝ}
    (h_short : W.firstMinimum < θ ^ Fintype.card n) (hκ : 1 ≤ κ) (hθκ_nonneg : 0 ≤ θ * κ)
    (hθκ_le : θ * κ ≤ 1) (h_discr : 8 * (Core.numInfPlaces E * card n) * rootDiscr E ≤ κ) :
    Nonempty (W.CuspFrame (θ * κ)) := by
  -- Take a short vector `ξ` and a Minkowski basis `y` of lengths `α 0 ≤ … ≤ α k`, `k + 1 = #n`.
  -- As `‖ξ‖ * α k ≥ 1`, the other lengths have a small product; pair them from both ends.
  obtain ⟨ξ, hξ, hξ_ne, hξ_short⟩ : ∃ ξ ∈ W.baseLattice, ξ ≠ 0 ∧ ‖W.archCoords ξ‖ < θ ^ card n := by
    by_contra! h_long
    exact h_short.not_ge
      (W.le_firstMinimum_iff.2 ⟨pow_le_one₀ (by nlinarith) (by nlinarith), h_long⟩)
  have hn : Nonempty n := (Function.ne_iff.mp hξ_ne).nonempty
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card n = k + 1 := Nat.exists_eq_succ_of_ne_zero card_ne_zero
  obtain ⟨y, hy_indep, hy_mem, α_mono, α_prod⟩ : ∃ y : Fin (k + 1) → n → E,
      LinearIndependent E y ∧ (∀ j : Fin (k + 1), y j ∈ W.baseLattice) ∧
      (Monotone fun j : Fin (k + 1) ↦ ‖W.archCoords (y j)‖) ∧
      ∏ j : Fin (k + 1), ‖W.archCoords (y j)‖ ≤ κ ^ (k + 1) :=
    W.exists_basis_prod_norm_le hk hκ h_discr
  set α : Fin (k + 1) → ℝ := fun j ↦ ‖W.archCoords (y j)‖
  have h_last : 1 ≤ ‖W.archCoords ξ‖ * α (Fin.last k) :=
    W.one_le_norm_mul_of_span_eq_top hξ hξ_ne
      (hy_indep.span_eq_top_of_card_eq_finrank' (by simp [hk])) hy_mem fun j ↦ α_mono j.le_last
  have h_prod : ∏ j : Fin k, α j.castSucc < (θ * κ) ^ (k + 1) :=
    calc _ ≤ (∏ j : Fin k, α j.castSucc) * (‖W.archCoords ξ‖ * α (Fin.last k)) :=
          le_mul_of_one_le_right (by positivity) h_last
      _ = ‖W.archCoords ξ‖ * ∏ j : Fin (k + 1), α j := by rw [Fin.prod_univ_castSucc, mul_left_comm]
      _ ≤ ‖W.archCoords ξ‖ * κ ^ (k + 1) := by gcongr
      _ < θ ^ card n * κ ^ (k + 1) := by gcongr
      _ = (θ * κ) ^ (k + 1) := by rw [hk, mul_pow]
  obtain ⟨i, hi_le, hi_lt⟩ :
      ∃ i : Fin k, α i.castSucc ≤ α i.rev.castSucc ∧ α i.castSucc * α i.rev.castSucc < θ * κ :=
    exists_le_rev_and_mul_rev_lt (m := fun j ↦ α j.castSucc) hθκ_nonneg <|
      calc (∏ j : Fin k, α j.castSucc) ^ 2 < ((θ * κ) ^ (k + 1)) ^ 2 := by gcongr
        _ = (θ * κ) ^ ((k + 1) * 2) := (pow_mul ..).symm
        _ ≤ (θ * κ) ^ k := pow_le_pow_of_le_one hθκ_nonneg hθκ_le (by omega)
  -- The columns of `X j` are `y 0, …, y j`, the last one repeated.
  let e : n ≃ Fin (k + 1) := equivFinOfCardEq hk
  let X (j : Fin k) : Matrix n n E := (of fun a : n ↦ y (min (e a) j.castSucc))ᵀ
  have h_col (j : Fin k) (a : n) : (X j).col a ∈ W.latticeBall (α j.castSucc) :=
    ⟨hy_mem _, α_mono (min_le_right ..)⟩
  -- Lattice vectors whose lengths have product below `1` are orthogonal.
  have h_orth (j : Fin k) (hj : α j.castSucc ≤ α i.rev.castSucc) : (X i)ᴴ * (W.J * X j) = 0 := by
    refine funext₂ fun a b ↦ form_eq_zero_of_norm_mul_lt_one (h_col i a).1 (h_col j b).1 ?_
    calc _ ≤ α i.castSucc * α i.rev.castSucc :=
          mul_le_mul (h_col i a).2 ((h_col j b).2.trans hj) (norm_nonneg _) (norm_nonneg _)
      _ < 1 := hi_lt.trans_le hθκ_le
  -- The `k - i` independent columns of `X i.rev` lie in the orthogonal of the `i + 1` independent
  -- columns of `X i`, which has dimension `k - i`; so they span it.
  have h_range : (X i.rev).mulVecLin.range = ((X i)ᴴ * W.J).mulVecLin.ker := by
    refine eq_of_le_of_finrank_le (by simp [h_orth i.rev le_rfl, SetLike.le_def, mul_assoc]) ?_
    have star_indep : LinearIndependent E fun j : Fin (k + 1) ↦ star (y j) :=
      hy_indep.map_of_injective_injective star (starAddEquiv : (n → E) ≃+ (n → E)).toAddMonoidHom
        (by simp) (by simp) (by simp)
    have rank_left : ((X i)ᴴ * W.J).rank = i + 1 :=
      (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 W.isUnit_J)).trans
        (rank_of_apply_min e star_indep i.castSucc)
    have rank_right : (X i.rev).rank = i.rev + 1 :=
      (rank_transpose _).trans (rank_of_apply_min e hy_indep i.rev.castSucc)
    rw [← card_sub_rank_eq_finrank_ker, rank_left, ← rank, rank_right, hk, Fin.val_rev]
    omega
  exact ⟨{
    isotropicCols := X i, perpCols := X i.rev, lengthX := α i.castSucc, lengthY := α i.rev.castSucc
    ne_zero := fun h_zero ↦ hy_indep.ne_zero _ (funext fun a ↦ congrFun₂ h_zero a hn.some)
    isotropic := h_orth i hi_le, orthogonal := h_orth i.rev le_rfl
    spans := exists_mul_add_mul_eq_one h_range.ge
    col_isotropicCols_mem := h_col i, col_perpCols_mem := h_col i.rev
    lengthX_le := hi_le, length_mul_le := hi_lt.le }⟩

/-- If `T` is integral at the finite places and of operator norm at most `δ / (6 M)` at the infinite
ones, with `0 < δ ≤ 1`, a point `x` with matrix `radicalElem (stdForm E s) (M • T)`, where
`radicalElem J T = 1 + 2 (T - Tᴴ - Tᴴ J T) J`, has real part within `δ` of `1` and finite part in
the principal level `M`. -/
lemma dist_le_and_mem_principalLevel_of_adeleMatrix_eq {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) {T : Matrix n n (𝔸 E)} (hT : IsIntBounded (δ / 6 / M) T) {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (M • T)) :
    dist x.1 1 ≤ δ ∧ x.2 ∈ principalLevel n M := by
  -- We have `x - 1 = M • Z` with `Z` integral and of size `δ / M`.
  have s_small : IsIntBounded 1 (stdForm E s) := by
    simp [IsIntBounded, stdForm, pi_norm_le_iff_of_nonneg, abs_unit_intCast]
  let Z : Matrix n n (𝔸 E) := 2 • ((T - Tᴴ - Tᴴ * stdForm E s * M • T) * stdForm E s)
  have Z_small : IsIntBounded (δ / M) Z := by
    -- The sizes add up to `(2 * δ / 3 + δ ^ 2 / 18) / M`, and `δ ≤ 1`.
    refine ((((hT.sub hT.star).sub ((hT.star.mul s_small).mul (hT.nsmul M))).mul s_small).nsmul
      2).mono ?_
    field_simp
    push_cast
    linarith
  have hZ : x.adeleMatrix - 1 = M • Z := by
    simp [hx, Z, M.cast_comm, radicalElem, two_mul, mul_sub, sub_mul, add_mul, mul_assoc]
  have x_small : IsIntBounded δ (x.adeleMatrix - 1) := by
    simpa only [hZ, mul_div_cancel₀ δ (Nat.cast_ne_zero.2 hM)] using Z_small.nsmul M
  refine ⟨dist_pi_le_iff'.2 fun w ↦ ?_, mem_stdLevel.2 fun i j ↦ ?_,
    fun i j ↦ ⟨(Z i j).2, Z_small.1 i j, ?_⟩⟩
  · change dist (x.adeleMatrix.map (evalInf w)) 1 ≤ δ
    simpa [Matrix.map_sub, ← dist_eq_norm] using x_small.2 w
  · simpa [Matrix.one_apply, apply_ite Prod.snd] using add_mem x_small.1 (one_mem _) i j
  · simpa [Matrix.one_apply, apply_ite] using congrArg Prod.snd (congrFun₂ hZ i j)

/-- Every adelic matrix is near a rational matrix. If `N ≠ 0` lies in the different of `E`, there is
a rounding map `f : 𝔸 E → E` such that every matrix `c` differs from its entrywise rounding by a
matrix that is integral at the finite places and of operator norm at most `n² (2 r)² N` at the
infinite ones, `r` being the number of infinite places. -/
lemma exists_isIntBounded_sub_map {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ f : 𝔸 E → E, ∀ c : Matrix n n (𝔸 E), IsIntBounded
      (card n * card n * ((2 * Core.numInfPlaces E) ^ 2 * N)) (c - c.map (toAdele ∘ f)) := by
  have h_near (c : 𝔸 E) : ∃ a : E, c.2 - algebraMap E (𝔸f E) a ∈ Ô E ∧ ∀ w : InfinitePlace E,
      ‖c.1 w - Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * ‖Φ w (N : 𝓞 E)‖ :=
    exists_principal_near_of_mem_differentIdeal NeZero.out hN_diff c.1 c.2
  choose f f_int f_near using h_near
  exact ⟨f, fun c ↦ ⟨fun i j ↦ f_int (c i j),
    fun w ↦ l2_opNorm_le_of_apply fun i j ↦ by simpa using f_near (c i j) w⟩⟩

/-- If `Y e + 2 M b Xᴴ J = 1` over `E`, so that the orthogonal of the columns of
`X` lies in the span of those of `Y`, the same relation holds for their images in the adelic frame
of `W`, in which the form is `stdForm E s`. -/
lemma Space.adelicCoords_mul_add_mul_eq_one (W : Space E n s) {X Y e b : Matrix n n E} {M : ℕ}
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1) :
    W.adelicCoords Y * (e.map toAdele * W.x.val) +
      2 * W.adelicCoords b * M * (W.adelicCoords X)ᴴ * stdForm E s = 1 := by
  -- Map the rational identity to the adeles and conjugate it by the point of `W`.
  simpa [Space.adelicCoords, M.cast_comm, W.map_J, Matrix.map_add, Matrix.map_natCast,
      diagonal_natCast, two_mul, mul_add, add_mul, mul_assoc]
    using congrArg (fun Z : Matrix n n E ↦ W.x⁻¹.val * Z.map toAdele * W.x.val) h_one

/-- Let `p` and `a` be the adelic coordinates of rational matrices `P` and `X`. A point `x` with
matrix `radicalElem (stdForm E s) (p aᴴ)` is a rational point of `W`. -/
lemma Space.mem_Gamma_of_adeleMatrix_eq_radicalElem (W : Space E n s) (P X : Matrix n n E)
    {x : G E s}
    (hx : x.adeleMatrix = radicalElem (stdForm E s) (W.adelicCoords P * (W.adelicCoords X)ᴴ)) :
    x ∈ W.Γ :=
  W.mem_Gamma_iff_range.2 (mem_ratMatrices.1 ⟨_, (W.map_radicalElem P X).trans (by rw [hx])⟩)

/-- Reduction by a rational point. Let `Xᴴ J X = Xᴴ J Y = 0` and `Y e + 2 M b Xᴴ J = 1` over `E`,
so that the columns of `X` span an isotropic subspace `A` and those of `Y` span `A^⊥`, and let `a`,
`y` be the adelic coordinates of `X`, `Y`. Let `r` be any map from adelic to rational matrices (a
rounding). For `u` in the radical `N_A` there are adelic matrices `c`, `d` and a rational point `γ`
of `N_A` such that `γ u` is `radicalElem` of `M (y (c - r c) - a (d - r d)) aᴴ`. -/
lemma Space.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem (W : Space E n s)
    {X Y e b : Matrix n n E} {M : ℕ}
    (hX : Xᴴ * (W.J * X) = 0) (hXY : Xᴴ * (W.J * Y) = 0)
    (h_one : Y * e + algebraMap E (Matrix n n E) (2 * M) * b * (Xᴴ * W.J) = 1)
    (r : Matrix n n (𝔸 E) → Matrix n n E) {u : G E s} (hu : u ∈ W.radical X) :
    ∃ c d : Matrix n n (𝔸 E), ∃ γ ∈ W.Γ ⊓ W.radical X,
      (γ * u).adeleMatrix = radicalElem (stdForm E s)
      (M • ((W.adelicCoords Y * (c - (r c).map toAdele) -
        W.adelicCoords X * (d - (r d).map toAdele)) * (W.adelicCoords X)ᴴ)) := by
  obtain ⟨c, d, x, hx, hx_rad, hx_mul⟩ :=
    exists_radicalElem_mul_eq hu conjTranspose_stdForm isUnit_stdForm
    (W.adelicCoords b) M (fun c ↦ (r c).map toAdele) (Space.adelicCoords_gram_eq_zero hX)
    (Space.adelicCoords_gram_eq_zero hXY) (W.adelicCoords_mul_add_mul_eq_one h_one)
  obtain ⟨γ, rfl⟩ : ∃ γ : G E s, γ.toUnitary = x := toUnitary.surjective x
  -- The parameter of `γ` is rational.
  have h_param : W.adelicCoords ((X * r d - Y * r c) * M) =
      (W.adelicCoords X * (r d).map toAdele - W.adelicCoords Y * (r c).map toAdele) * M := by
    simp [Space.adelicCoords, Matrix.map_sub, Matrix.map_natCast, diagonal_natCast, mul_sub,
      sub_mul, mul_assoc]
  refine ⟨c, d, γ, ⟨W.mem_Gamma_of_adeleMatrix_eq_radicalElem _ X (by rwa [h_param]), hx_rad⟩, ?_⟩
  rwa [nsmul_eq_mul, ← mul_assoc, M.cast_comm, adeleMatrix_mul]

/-- Reduction in the radical of a cusp. Let `N ≠ 0` lie in the different of `E`, let `M ≠ 0` and
`0 < δ ≤ 1`, and let `κ = New.cuspConst E n N = 8 f n · rd + 48 n⁶ f² N + 1` (`f` the number of
infinite places, `rd` the root discriminant of `E`). Let `A` be a cusp of `W` of size `δ / (M κ)`: a
nonzero rational isotropic subspace, spanned by the columns of `A.isotropicCols`, with `A` spanned
by lattice vectors of length at most `x` and `A^⊥` spanned by lattice vectors of length at most `y`,
where `x * y ≤ δ / (M κ)`. Then the radical `N_A` lies in `(Γ ∩ N_A) Z_δ K(M)`
(`New.Space.RadicalCovered`), where `Γ` is the group of rational points of `W`, `Z_δ` is the real
ball of radius `δ` about `1`, and `K(M)` is the principal level `M`. -/
lemma Space.CuspFrame.radicalCovered {W : Space E n s} {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (A : W.CuspFrame (δ / (M * cuspConst E n N))) :
    W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by
  -- A rational point of the radical, with parameters near those of `u`, leaves only the small
  -- remainders as parameters of the product.
  intro u hu
  have hκ : 1 ≤ cuspConst E n N := one_le_cuspConst E n N
  obtain ⟨X, Y, lenX, lenY, hX_ne, hX, hXY, ⟨coeffY, coeffX, h_spans⟩, hX_col, hY_col, hlen_le,
    h_prod⟩ := A
  have hlenX : 0 ≤ lenX := (norm_nonneg _).trans (hX_col (Function.ne_iff.1 hX_ne).choose).2
  have hlenY : 0 ≤ lenY := hlenX.trans hlen_le
  obtain ⟨round, h_approx⟩ := exists_isIntBounded_sub_map (n := n) hN_diff
  -- Reduce `u` in the radical with the factor `M` in all parameters, so that the remainder is
  -- divisible by `M`; for this, write `coeffX` as a multiple of `2 * M`.
  obtain ⟨coeffX, rfl⟩ : ∃ b : Matrix n n E, coeffX = algebraMap E (Matrix n n E) (2 * M) * b :=
    (IsUnit.map _ (by simpa)).dvd
  obtain ⟨c, d, γ, hγ, hγu⟩ :=
    W.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem hX hXY h_spans (fun c ↦ c.map round) hu
  -- The remainder is small because `lenX * lenY` is: this uses the second summand of `cuspConst`.
  have T_small : IsIntBounded (δ / 6 / M) ((W.adelicCoords Y * (c - c.map (toAdele ∘ round)) -
      W.adelicCoords X * (d - d.map (toAdele ∘ round))) * (W.adelicCoords X)ᴴ) := by
    have X_small : IsIntBounded (card n * card n * lenX) (W.adelicCoords X) :=
      Space.isIntBounded_adelicCoords hX_col
    have Y_small : IsIntBounded (card n * card n * lenY) (W.adelicCoords Y) :=
      Space.isIntBounded_adelicCoords hY_col
    refine (((Y_small.mul (h_approx c)).sub (X_small.mul (h_approx d))).mul X_small.star).mono ?_
    have h_const : 48 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N ≤ cuspConst E n N :=
      le_add_of_nonneg_of_le (by positivity [rootDiscr_pos E]) (le_add_of_nonneg_right zero_le_one)
    calc _ = 4 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N * ((lenY + lenX) * lenX) := by ring
      _ ≤ 4 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N * ((lenY + lenY) * lenX) := by gcongr
      _ = 48 * card n ^ 6 * Core.numInfPlaces E ^ 2 * N / 6 * (lenX * lenY) := by ring
      _ ≤ cuspConst E n N / 6 * (δ / (M * cuspConst E n N)) := by gcongr
      _ = δ / 6 / M := by field_simp
  exact ⟨γ, hγ, dist_le_and_mem_principalLevel_of_adeleMatrix_eq hM hδ_pos hδ_le T_small hγu⟩

/-- A point with a short vector lies high in a cusp. Let `N ≠ 0` lie in the different of `E`, let
`M ≠ 0` and `0 < δ ≤ 1`. Suppose the first minimum (cut off at 1) of the lattice of `W` is less than
`(δ / (M κ²))ⁿ`, where `κ = New.cuspConst E n N`. Then there is a cusp `A` of size `δ` whose radical
`N_A` lies in `(Γ ∩ N_A) Z_δ J(M)`. Such a cusp is a nonzero rational isotropic subspace, spanned by
the columns of `A.isotropicCols`, with `A` and `A^⊥` spanned by lattice vectors of lengths at most
`a`, `b` where `a b ≤ δ`. Here `Γ` is the group of rational points of `W`, `Z_δ` is the real ball of
radius `δ` about `1` and `J(M)` is the principal level `M`. For `W = V.move g` this is the inclusion
`N_A g ⊆ (Γ ∩ N_A) g Z_δ J(M)`. -/
theorem Space.exists_cuspFrame (W : Space E n s) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1) (h_short : W.firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n) :
    ∃ A : W.CuspFrame δ, W.RadicalCovered A.isotropicCols δ (principalLevel n M) := by
  have hκ : 1 ≤ cuspConst E n N := one_le_cuspConst E n N
  have h_le : δ / (M * cuspConst E n N) ≤ δ :=
    div_le_self hδ_pos.le (one_le_mul_of_one_le_of_one_le (mod_cast hM.pos) hκ)
  have h_size : δ / (M * cuspConst E n N ^ 2) * cuspConst E n N = δ / (M * cuspConst E n N) := by
    field_simp
  obtain ⟨A⟩ : Nonempty (W.CuspFrame (δ / (M * cuspConst E n N))) := by
    rw [← h_size]
    exact W.nonempty_cuspFrame h_short hκ (by positivity) (h_size.trans_le (h_le.trans hδ_le))
      (le_add_of_nonneg_right (by positivity))
  exact ⟨{ A with length_mul_le := A.length_mul_le.trans h_le },
    A.radicalCovered hN_diff hM hδ_pos hδ_le⟩

/-- Let `A ≠ 0` be the rational isotropic subspace spanned by the columns of `X`, let `J` be a
compact open subgroup of `Gf E n` inside the standard level, called a level, and let
`N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`New.Space.RadicalCovered`), with `Z_δ` the real ball of radius `δ`
about `1`. A bounded continuous function `F` that is fixed by a cusp kernel `e` and by `J`, and left
invariant under the rational points of the radical `N_A`, is bounded at `g y`, for `y` real, by its
oscillation `D` on `g Z_δ y`. -/
theorem Space.norm_le_of_oscillation [Nonempty n] (he : IsCuspKernel B e) {X : Matrix n n E}
    (hX_ne : X ≠ 0) (hX : Xᴴ * (V.J * X) = 0) {J : Subgroup (Gf E n)} [hJ : IsLevel J] {δ : ℝ}
    {g : G E s} (h_cover : (V.move g).RadicalCovered X δ J) (h_cont : Continuous F) {T : ℝ}
    (hT : ∀ x : G E s, ‖F x‖ ≤ T) (h_fix : realConv e F = F) (h_level : HasLevel F J)
    (h_inv : ∀ ν : U V.J, (ν, 1) ∈ dilationGroup (m := n) X →
      ∀ x : G E s, F (V.ratEmbed ν * x) = F x) (y : GInf E s) {D : ℝ}
    (hD : ∀ z : GInf E s, dist z 1 ≤ δ → ‖F (g * (z * y, 1)) - F (g * (y, 1))‖ ≤ D) :
    ‖F (g * (y, 1))‖ ≤ D := by
  have hK : IsCompact (Metric.closedBall (1 : GInf E s) δ ×ˢ (J : Set (Gf E n))) :=
    (isCompact_closedBall 1 δ).prod hJ.isCompact
  refine (V.move g).norm_le_of_dist_le he (Space.adelicCoords_gram_eq_zero (W := V.move g) hX)
    (Space.adelicCoords_evalInf_ne_zero hX_ne) hK h_cover h_cont hT h_fix ?_ y ?_
  · rintro _ ⟨⟨ν, rfl⟩, hν⟩ x
    have h_move : g * ((V.move g).ratEmbed ν * x) = V.ratEmbed ν * (g * x) := by
      rw [V.ratEmbed_move g ν, mul_assoc, mul_assoc, mul_inv_cancel_left]
    change F (g * ((V.move g).ratEmbed ν * x)) = F (g * x)
    rw [h_move]
    exact h_inv ν (Space.mem_dilationGroup_of_ratEmbed_mem_radical (W := V.move g) hν) _
  · rintro ⟨z, k⟩ ⟨hz, hk⟩
    have h_split : g * ((z, k) * (y, 1)) = g * (z * y, 1) * (1, k) := by simp [mul_assoc]
    rw [h_split, h_level k hk, dist_eq_norm]
    exact hD z hz

end New

/-! ## Rapid decay, finite dimension at each level, and projection to type `e` -/

section FiniteDimension

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {V : Space E n s} {e : GInf E s → ℂ} {F : G E s → ℂ} {B : ℕ}

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Rapid decay in a cusp. For a cusp kernel `e` and `j ≥ 0` there is `δ₀ > 0` with the following
property. Let `J` be a level, `W` a space, and let `A ≠ 0` be a rational isotropic subspace of it,
spanned by the columns of `X`, with `N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`New.Space.RadicalCovered`; `N_A`
is the unipotent radical, `Γ` the group of rational points, `Z_δ` the real ball of radius `δ` about
`1`). If a continuous function `f` bounded by `T` is left invariant under `Γ ∩ N_A` and fixed by
`J` and by `e`, then `|f g| ≤ (δ / δ₀) ^ j T`. -/
theorem exists_norm_le_of_radicalCovered (he : IsCuspKernel B e) [Nonempty n] (j : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (J : Subgroup (Gf E n)) [IsLevel J] (W : Space E n s) (g : G E s) (δ : ℝ) (X : Matrix n n E)
      (_hδ : 0 ≤ δ) (_hX_ne : X ≠ 0) (_hX_iso : Xᴴ * (W.J * X) = 0)
      (_h_cover : (W.move g).RadicalCovered X δ J) (f : G E s → ℂ) (T : ℝ) (_h_cont : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_h_level : HasLevel f J)
      (_h_inv : ∀ ν : U W.J, (ν, 1) ∈ dilationGroup (m := n) X →
        ∀ x : G E s, f (W.ratEmbed ν * x) = f x),
      ‖f g‖ ≤ (δ / δ₀) ^ j * T := by
  -- The mean of `f` along the radical vanishes, so `f (g z)` is bounded by an oscillation, which is
  -- small as long as `δ ‖z‖ ^ 2` is; the other real `z` get a small weight. So every bound for
  -- `|f (g z)| ‖z‖ ^ (-2 j)` can be halved until it reaches `(δ / δ₀) ^ j T`.
  let size (z : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖
  have one_le_size (z : GInf E s) : 1 ≤ size z := (le_prod_opNorm z).1
  have size_mul_le (z v : GInf E s) : size (z * v) ≤ size z * size v := prod_opNorm_mul_le z v
  have weight_pos (z : GInf E s) : 0 < size z ^ (2 * j) := by positivity [one_le_size z]
  obtain ⟨δ₀, hδ₀, h_osc⟩ := exists_norm_sub_le_half he (2 * j)
  refine ⟨δ₀, hδ₀, fun J _ W g δ X hδ hX_ne hX h_cover f T h_cont h_bound h_fix h_level h_inv ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := (norm_nonneg _).trans (h_bound 1)
  suffices h_weighted : ∀ z : GInf E s, ‖f (g * (z, 1))‖ / size z ^ (2 * j) ≤ (δ / δ₀) ^ j * T by
    simpa [Prod.mk_one_one, size] using h_weighted 1
  refine le_of_halving (B := T)
    (fun z ↦ (div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_size z))).trans (h_bound _))
    (by positivity) fun C hC₀ hC z ↦ ?_
  rcases le_total (size z ^ 2 * δ) δ₀ with h_small | h_large
  · -- Halving: `g x z = g z u` with `u = z⁻¹ x z` in `Z_{δ₀}`.
    refine .inl ((div_le_iff₀ (weight_pos z)).2 (norm_le_of_oscillation he hX_ne hX h_cover
      h_cont h_bound h_fix h_level h_inv z fun x hx ↦ ?_))
    have h_near : dist (z⁻¹ * x * z) 1 ≤ δ₀ :=
      ((dist_conj_one_le z x).trans (by gcongr)).trans h_small
    have h_conj : g * (x * z, 1) = g * (z, 1) * (z⁻¹ * x * z, 1) := by simp [mul_assoc]
    have h_growth (v : GInf E s) :
        ‖f (g * (z, 1) * (v, 1))‖ ≤ C * size z ^ (2 * j) * size v ^ (2 * j) :=
      calc _ = ‖f (g * (z * v, 1))‖ := by rw [mul_assoc, Prod.mk_mul_mk z, one_mul]
        _ ≤ C * size (z * v) ^ (2 * j) := (div_le_iff₀ (weight_pos _)).1 (hC _)
        _ ≤ C * (size z * size v) ^ (2 * j) := by grw [size_mul_le z v]
        _ = C * size z ^ (2 * j) * size v ^ (2 * j) := by rw [mul_pow, mul_assoc]
    rw [h_conj, div_mul_eq_mul_div]
    exact h_osc f T _ (g * (z, 1)) _ h_cont h_bound h_fix (by positivity) h_growth h_near
  · -- For the other `z` the weight is at most `(δ / δ₀) ^ j`.
    have h_weight : 1 ≤ (δ / δ₀) ^ j * size z ^ (2 * j) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (by rwa [div_mul_eq_mul_div, one_le_div hδ₀, mul_comm])
    refine .inr ((div_le_iff₀ (weight_pos z)).2 ?_)
    grw [h_bound, mul_right_comm, ← h_weight, one_mul]

/-- For an open subgroup `J` there is `κ > 0` such that for every space `V` and point `g` there is
`δ > 0` with `δ ^ n = κ / V.height g` and, if `δ ≤ 1` (the height is at least `κ`), a cusp `A` of
size `δ` at `g` whose radical satisfies `N_A g ⊆ (Γ ∩ N_A) g Z_δ J` (`New.Space.RadicalCovered`). -/
theorem exists_cuspFrame_of_height [Nonempty n] (J : OpenSubgroup (Gf E n)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Space E n s) (g : G E s), ∃ δ : ℝ, 0 < δ ∧
      δ ^ Fintype.card n * V.height g = κ ∧
      (δ ≤ 1 → ∃ A : (V.move g).CuspFrame δ, (V.move g).RadicalCovered A.isotropicCols δ J) := by
  obtain ⟨M, hM, hMJ⟩ := exists_principalLevel_subset J.mem_nhds_one
  let N : ℕ := absNorm (differentIdeal ℤ (𝓞 E))
  let c : ℝ := M * cuspConst E n N ^ 2
  have hc : 0 < c := by positivity [one_le_cuspConst E n N]
  refine ⟨2 * c ^ Fintype.card n, by positivity, fun V g ↦ ?_⟩
  have h_pos : 0 < V.height g := V.height_pos g
  obtain ⟨δ, hδ_pos, hδ⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ^ Fintype.card n = 2 * c ^ Fintype.card n / V.height g :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero⟩
  refine ⟨δ, hδ_pos, by rw [hδ, div_mul_cancel₀ _ h_pos.ne'], fun hδ_le ↦ ?_⟩
  have h_short : (V.move g).firstMinimum < (δ / c) ^ Fintype.card n :=
    calc _ < 2 * (V.move g).firstMinimum := lt_two_mul_self (V.move g).firstMinimum_pos
      _ = (δ / c) ^ Fintype.card n := by simp [div_pow, hδ, height, field]
  obtain ⟨A, h_cover⟩ := (V.move g).exists_cuspFrame (absNorm_mem _) hM hδ_pos hδ_le h_short
  exact ⟨A, fun u hu ↦ (h_cover u hu).imp fun γ ⟨hγ, h_inf, h_fin⟩ ↦ ⟨hγ, h_inf, hMJ h_fin⟩⟩

/-- Forms of a fixed level decay uniformly against every power of the height. Let `e` be a cusp
kernel of order `B` (a minimal idempotent on `G_∞` with ‖x‖^(B+1) e(x) integrable, ‖x‖^B e(x)
bounded, and α ∗ e = e for some continuous compactly supported α), `K` an open subgroup of `G_f`,
and `A : ℕ`. Then there is `R` such that every form `F` of type `e` (bounded automorphic, fixed by
right convolution with `e`) that is right `K`-invariant and bounded by `c` has
`‖F g‖ * V.height g ^ A ≤ c * R` for all `g`, where `V.height g` is the reciprocal of the first
minimum, cut off at 1, of `V.move g`. -/
theorem exists_norm_mul_height_pow_le (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) (A : ℕ) :
    ∃ R : ℝ, ∀ {F : G E s → ℂ} {c : ℝ} (_h_form : V.IsForm e F) (_h_level : HasLevel F K)
      (_h_bound : ∀ g : G E s, ‖F g‖ ≤ c) (g : G E s), ‖F g‖ * V.height g ^ A ≤ c * R := by
  -- High in the cusp use rapid decay with `δ ^ n = κ / V.height g`; elsewhere the height is at most
  -- `κ`.
  cases isEmpty_or_nonempty n
  · -- If `n` is empty the lattice has no nonzero vector, so the height is `1`.
    exact ⟨1, by simp +contextual [height, firstMinimum, funext_iff]⟩
  let J : OpenSubgroup (Gf E n) := K ⊓ ⟨stdLevel E n, isOpen_stdLevel⟩
  have : IsLevel J.toSubgroup := ⟨inf_le_right, J.isOpen⟩
  obtain ⟨δ₀, hδ₀, h_decay⟩ := exists_norm_le_of_radicalCovered he (Fintype.card n * A)
  obtain ⟨κ, hκ, h_cusp⟩ := exists_cuspFrame_of_height (s := s) J
  refine ⟨(κ / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A, fun {F c} hF h_level hc g ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ, h_frame⟩ := h_cusp V g
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc 1)
  have h_bound : ‖F g‖ ≤ (δ / (δ₀ ⊓ 1)) ^ (Fintype.card n * A) * c := by
    rcases le_total δ 1 with hδ_le | hδ_ge
    · obtain ⟨cusp, h_cover⟩ := h_frame hδ_le
      have h_cusp_bound : ‖F g‖ ≤ (δ / δ₀) ^ (Fintype.card n * A) * c :=
        h_decay J V g δ cusp.isotropicCols hδ_pos.le cusp.ne_zero cusp.isotropic h_cover F c
          hF.continuous hc
          (hF.realConv_eq he.integrable) (fun k hk ↦ h_level k hk.1) fun ν _ ↦ hF.rat_mul _ ⟨ν, rfl⟩
      grw [h_cusp_bound, (inf_le_left : δ₀ ⊓ 1 ≤ δ₀)]
    · refine (hc g).trans (le_mul_of_one_le_left hc₀ (one_le_pow₀ ?_))
      exact (one_le_div (by positivity)).2 (inf_le_right.trans hδ_ge)
  calc ‖F g‖ * V.height g ^ A ≤ (δ / (δ₀ ⊓ 1)) ^ (Fintype.card n * A) * c * V.height g ^ A :=
        mul_le_mul_of_nonneg_right h_bound (pow_nonneg (V.height_pos g).le A)
    _ = c * ((δ ^ Fintype.card n * V.height g) / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A := by ring
    _ = c * (κ / (δ₀ ⊓ 1) ^ Fintype.card n) ^ A := by rw [hδ]

/-- Let `V` be a hermitian space over the CM field `E`, and let `e` be a cusp kernel of order `B` on
`G_∞`. Such a kernel is a minimal idempotent `e` such that (a) `‖x‖^(B+1) e(x)` is integrable, (b)
`α ∗ e = e` for some continuous compactly supported `α`, and (c) `‖x‖^B e(x)` is bounded, where
`‖x‖ = ∏_w ‖x_w‖`. Then every form `F` of type `e` for `V` (a bounded automorphic function on `G`
fixed by right convolution with `e`) lies in `V.rapidFunctions`, i.e. decays rapidly: `|F|` times
any power of the height is bounded. -/
theorem IsForm.mem_rapidFunctions (he : IsCuspKernel B e) (hF : V.IsForm e F) :
    F ∈ V.rapidFunctions := by
  obtain ⟨K, h_level⟩ := hF.exists_level
  obtain ⟨c, hc⟩ := hF.bounded
  refine ⟨hF.toIsAutomorphic, fun A ↦ ?_⟩
  obtain ⟨R, h_decay⟩ := V.exists_norm_mul_height_pow_le he K A
  exact ⟨c * R, h_decay hF h_level hc⟩

/-- Let `e` be a cusp kernel of order `B` on the archimedean unitary group `G_∞`: a minimal
idempotent with ‖x‖^(B+1) e(x) integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous
compactly supported α. Let `K` be an open subgroup of the finite adelic unitary group `G_f`. Then
the forms of type `e` for `V` (bounded automorphic functions fixed by right convolution with `e`)
that are right invariant under `K` make up a finite-dimensional complex vector space. -/
theorem finite_levelSpace (he : IsCuspKernel B e) (K : OpenSubgroup (Gf E n)) :
    Module.Finite ℂ (levelSpace (V.formRep e) K.toSubgroup) := by
  -- A form of level `K` exceeds half its bound only at height at most `2 * R`, so inside `Γ * C`
  -- with `C` compact (`mahler_criterion`). Cover `C` by neighbourhoods of finitely many
  -- points `a⁻¹`, `a ∈ t`, on which such a form is within half its bound of `F a⁻¹`. If it
  -- vanishes at all `a⁻¹`, every bound can be halved, so it is zero.
  obtain ⟨R, h_decay⟩ := V.exists_norm_mul_height_pow_le he K 1
  obtain ⟨C, C_compact, hC⟩ := V.mahler_criterion (2 * R)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates C_compact
    ⟨1, mem_interior_iff_mem_nhds.2 (eventually_norm_realConv_sub_le K he.integrable one_half_pos)⟩
  have h_vanish {F : G E s → ℂ} (hF : V.IsForm e F) (h_level : HasLevel F K)
      (h_zero : ∀ a ∈ t, F a⁻¹ = 0) (g : G E s) : ‖F g‖ ≤ 0 := by
    obtain ⟨M₀, hM₀⟩ := hF.bounded
    refine le_of_halving hM₀ le_rfl (fun M hM_nonneg hM g ↦ .inl ?_) g
    by_contra! h_big
    -- From `M / 2 < ‖F g‖` and `‖F g‖ * V.height g ≤ M * R`.
    have h_height : V.height g ≤ 2 * R := by nlinarith [V.height_pos g, h_decay hF h_level hM g]
    obtain ⟨γ, hγ, hγg⟩ : ∃ γ ∈ V.Γ, γ * g ∈ C := hC g h_height
    obtain ⟨a, ha, h_near⟩ := mem_iUnion₂.1 (ht hγg)
    have h_close : ‖realConv e F (a⁻¹ * (a * (γ * g))) - realConv e F a⁻¹‖ ≤ 1 / 2 * ‖M‖ :=
      h_near M hF.isBoundedMeasurable h_level a⁻¹ fun x _ ↦ hM _
    rw [hF.realConv_eq he.integrable, inv_mul_cancel_left, hF.rat_mul γ hγ, h_zero a ha, sub_zero,
      Real.norm_of_nonneg hM_nonneg] at h_close
    linarith
  -- So evaluation at the points `a⁻¹`, `a ∈ t`, is an injective linear map into `t → ℂ`.
  let ev : levelSpace (V.formRep e) K.toSubgroup →ₗ[ℂ] t → ℂ :=
    .pi fun a : t ↦ .proj (a : G E s)⁻¹ ∘ₗ (Submodule.subtype _).domRestrict _
  refine .of_injective ev ((injective_iff_map_eq_zero ev).2 ?_)
  rintro ⟨⟨F, hF⟩, h_level⟩ h_ev
  obtain rfl : F = 0 := funext fun g ↦ norm_le_zero_iff.1
    (h_vanish hF (mem_levelSpace_formRep_iff.1 h_level) (fun a ha ↦ congrFun h_ev ⟨a, ha⟩) g)
  rfl

/-- Let `e` be a cusp kernel of order `B` on `G_∞`: a minimal idempotent with ‖x‖^(B+1) e(x)
integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous compactly supported α. Let `F` be
automorphic for `V` (continuous, left `Γ`-invariant, right invariant under an open subgroup of
`G_f`), with `x ↦ e(x) F(g (x, 1))` integrable for every `g`. Then the convolution `realConv e F`,
`g ↦ ∫ e(x) F(g x) dx`, is a form of type `e`: automorphic, bounded, and fixed by right convolution
with `e`. -/
theorem isForm_realConv (he : IsCuspKernel B e) (hF : V.IsAutomorphic F)
    (h_int : ∀ g : GInf E s × Gf E n, Integrable fun x : GInf E s ↦ e x * F (g * (x, 1))) :
    V.IsForm e (realConv e F) := by
  -- Truncate `F` to the set where `‖F‖ ≤ t`. The averages of the truncations are forms of level `K`
  -- and tend pointwise to `realConv e F`. The forms of level `K` make up a finite-dimensional,
  -- hence closed, space `W` of functions, so `realConv e F` lies in it.
  obtain ⟨h_cont, h_rat, K, h_level⟩ := hF
  let trunc (t : ℝ) : G E s → ℂ := indicator {g : G E s | ‖F g‖ ≤ t} F
  let W : Submodule ℂ (G E s → ℂ) :=
    (Submodule.subtype _ ∘ₗ (levelSpace (V.formRep e) K).subtype).range
  have : Module.Finite ℂ (levelSpace (V.formRep e) K.toSubgroup) := V.finite_levelSpace he K
  have trunc_mem (t : ℝ) : realConv e (trunc t) ∈ W := by
    have h_bound (g : G E s) : ‖trunc t g‖ ≤ |t| := by grind [indicator, norm_zero]
    refine exists_form_eq_realConv K
      ⟨h_cont.stronglyMeasurable.indicator (h_cont.norm.measurable measurableSet_Iic), |t|, h_bound⟩
      (fun γ hγ g ↦ ?_) (fun k hk g ↦ ?_) he.toIsIdempotentKernel
    · simp only [trunc, indicator, mem_ofPred_eq, h_rat γ hγ g]
    · simp only [trunc, indicator, mem_ofPred_eq, h_level k hk g]
  have tendsto_avg :
      Filter.Tendsto (fun t : ℝ ↦ realConv e (trunc t)) .atTop (nhds (realConv e F)) := by
    refine tendsto_pi_nhds.2 fun g ↦ ?_
    -- The sets where `‖F (g * (x, 1))‖ ≤ t` exhaust the group, and the integrand is integrable.
    have h_cover : AECover volume .atTop fun t : ℝ ↦ {x : GInf E s | ‖F (g * (x, 1))‖ ≤ t} :=
      ⟨.of_forall fun x ↦ Filter.eventually_ge_atTop _, by measurability⟩
    refine (h_cover.integral_tendsto_of_countably_generated (h_int g)).congr fun t ↦ ?_
    simp [trunc, realConv, indicator, ← integral_indicator (h_cover.measurableSet t)]
  obtain ⟨⟨⟨Φ, hΦ_form⟩, hΦ_level⟩, rfl : Φ = realConv e F⟩ : realConv e F ∈ W :=
    W.closed_of_finiteDimensional.mem_of_tendsto tendsto_avg (.of_forall trunc_mem)
  exact hΦ_form

end New.Space

end FiniteDimension
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.MvPolynomial _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.GRHReadable.New.«GL» _root_.GRHReadable.Finset _root_.Finset

namespace LevelPlaces

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- A form is spherical (fixed by every element of `New.maxCompactAt n w`) at every place `w` such
that neither `w` nor `w̄` is a place of `S`. -/
lemma LevelForm.mem_sphericalAt {w : FinPlace E} (hS : w ∉ S.places.conjClosure) :
    φ.val ∈ sphericalAt (algFormRep κ e) w := by
  intro k
  simp [φ.algFormRep_eq_self_of_mem (maxCompactAt_le_levelOf hS k.2)]

instance instInnerProductSpaceComplexLevelForm : InnerProductSpace ℂ (S.LevelForm H χ κ e) := .ofCore _

end InnerProduct

namespace LevelForm

section Sizes

variable (φ φ' : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

/-! ### Archimedean and l-adic sizes of inner products -/

/-- The forms integral at j : ℂ → ℂ_l: the module, over the valuation ring `New.embValRing` of j, of
the forms φ whose value φ(g) has gauge `New.weylGauge` at most 1 for every g. -/
def integralForms : Submodule embValRing (S.LevelForm H χ κ e) :=
  -- the preimage of `integralFormsAt ⊤ 1` under `toSmoothForm`, with a plainer carrier
  Submodule.copy ((integralFormsAt ⊤ 1).comap (toSmoothForm.restrictScalars embValRing))
    {φ : S.LevelForm H χ κ e | ∀ g : Gf E n, weylGauge κ e g (φ g) ≤ 1} (by
      ext φ
      change _ ↔ True ∧ ∀ g : Gf E n, weylGauge κ e (g * 1) (φ g) ≤ 1
      simp)

end Sizes

/-! ### Coordinates of a form -/

end LevelForm

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.LevelModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Level moduli, residue data as Schwartz–Bruhat functions, and descent in positive degree

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `New.modDatum` of indicator functions of classes. Finally it proves a lemma
of algebra: if ∏ (T - a i) = 0 with all a i ≠ 0 and ∏ (S T^k - α i a i^k) = 0 for every k > 0, then
∏ (S - α i) = 0.

## Main definitions and results

* `New.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `New.isSchwartzBruhat_residueDatum`: the function `New.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`New.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `New.Rows.liftFn_eq_residueDatum`, `New.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `New.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `New.exists_rho_finVec_vacElem_eq_sum_modDatum`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `New.modDatum` of the indicator
  functions of classes modulo `𝔪`, with values of `New.stdLattice.selfDualAddChar` as coefficients.
* `New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow`: the lemma of algebra just stated, for S and T in a
  ring that commute with the image of a ring homomorphism from a field K.

Notions from other files:
* `New.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`New.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`New.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `New.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.New.Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

variable [IsCMField E] (S : LevelPlaces E)

/-- The modulus M·Q is the product of the chosen places and the twist places of S. -/
lemma LevelPlaces.ideal_levelModulus_one :
    (S.levelModulus 1).ideal =
      ∏ i : S.ChosenIndex ⊕ S.TwistIndex, ((S.chosenPlace ⊕ᵥ S.twistPlace) i).asIdeal := by
  simp [LevelPlaces.levelModulus]

variable {S}

/-- If the ideal of 𝔪 is the product of the primes u i, then every u i divides 𝔪. -/
lemma Modulus.mem_places_of_ideal_eq_prod {𝔪 : Modulus E}
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) (i : ι) : u i ∈ 𝔪.places :=
  h𝔪.trans_le (prod_places_le_iff.2 ⟨i, rfl⟩)

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

end New

/-!
## Relations for S T^k in positive degree give the relation for S
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts of forms: products of minors, edges, arrows between spaces of forms

This file studies theta lifts between spaces of automorphic forms on unitary groups. Over the reals,
`Ω` assigns operators on a Fock space to the points of a pair of real unitary groups, and `e`, `e'`
are kernels on the two groups; the forms of parameter `l` are those of type `New.typeKernel l s`. A
half edge relates `e` to `e'` through a Fock vector `Φ` and its lifts; an edge does so in both
directions. Edges together with finite data give arrows, data for which the global lift sends forms
to forms. The lift is equivariant under the finite points. The transposed lift is the lift for the
swapped kernel, and the descent `y' ↦ conj (transposed lift of conj y')` is the adjoint of the lift.

## Main definitions and results

* `New.isJointHighest_prod_det_pow_staircaseWeight`: a product of powers of nested minors, one nest
  for each sign, is nonzero, harmonic for both groups, and a highest weight vector for the rows and
  for the columns.
* `New.ParamsCorrespond`, `New.jointHarmonic`: parameters `l`, `l'` that correspond at every
  infinite place, and a chosen product of joint harmonics (`New.IsJointHarmonic`) for them.
* `New.IsHalfEdge`, `New.IsEdge`: `e` is a cusp kernel, and the integral of `⟨Φ, Ω (x, 1) Φ⟩`
  against `conj e` is not zero. The lift with `Φ` of a form of type `e` is a form of type `e'` once
  it has a level. The lift with each polynomial Fock vector is a real convolution of it. An edge has
  this both ways.
* `New.ParamsCorrespond.isEdge_jointHarmonic`: for corresponding parameters the chosen product is
  an edge for the real Weil representation.
* `New.formLift`, `New.IsArrow`: the lift on forms, and the data φ for which it sends forms of type
  e to forms of type e'.
* `New.IsEdge.isArrow`, `New.IsEdge.isForm_star_lift_swap`: an edge tensored with any finite datum
  gives arrows in both directions, and the descent sends forms of type e' to forms of type e.

Notions from other files:
* `New.Space`, `New.Space.lift`: a hermitian space with a point, given by a matrix J over E and x in
  GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places; the theta
  lift h ↦ ∫_{[S]} θ(ω(g, h)φ) y(g) dg of y with datum φ.
* `New.Space.IsForm`, `New.typeKernel`: a form of type e is a bounded automorphic function that
  right convolution (`New.realConv`) with e fixes; `typeKernel l s` is the product over the infinite
  places of the kernels `dsKernel` with parameters l.
* `New.Fock.fockSpace`, `New.Fock.polyVector`, `New.Fock.piTensor`: the Fock space on ℂ^ι with its
  L¹ norm, the vector (polynomial times Gaussian) of a polynomial, and the product of Fock vectors
  in separate variables.
* `New.integratedRep`: for a representation π of U(diag ε) by bounded operators and a function f,
  the operator π(f) with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists.

## Relation to the literature

Known result: Joint harmonics and global theta lifts between discrete series types. Here the
parameter has large gaps, and the types are given by integrable projector kernels. The lift is shown
to carry forms fixed by one kernel to forms fixed by the other, in both directions, without Howe
duality. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990); Howe, JAMS 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8.
-/

noncomputable section

/-!
## Products of minors

Explicit harmonic highest vectors in the polynomial (Fock) model: polynomials in variables
`X (a, c)`, with rows `a : n`, all of sign `1`, and columns `c : r` of signs `s c`.
-/

namespace New

/-!
## Edges: archimedean data for theta lifts

* `New.isHalfEdge_of_oscillatorPair`: a tensor product of joint harmonics for oscillator pairs is a
  half edge.
-/

section Edge

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.MvPolynomial _root_.GRHReadable.New.Fock _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.Complex _root_.CompactlySupported _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E n n' ι : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] [DecidableEq ι]
  {s : n → ℤˣ} {t : n' → ℤˣ} (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ) {η : ι → ℤˣ}
  (Ω : GInf E s × GInf E t → fockSpace (realSigns E η) →L[ℂ] fockSpace (realSigns E η))
  (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (Φ : fockSpace (realSigns E η))

/-! ### Corresponding parameters and the chosen joint harmonic -/

variable {γ γ' l l'}

variable {Ω}

/-! ### Products of joint harmonics are edges -/

section Oscillator

variable {π : InfinitePlace E → USign s →* fockSpace η →L[ℂ] fockSpace η}
  {π' : InfinitePlace E → USign t →* fockSpace η →L[ℂ] fockSpace η}
  {Φ : InfinitePlace E → MvPolynomial ι ℂ} [Nonempty n]

/-- The lift of a form of type `-l` sees only the part of type `l` of the real vector. Here
`Ω (x, 1)` acts on pure tensors through the oscillator pairs `π w`, `π' w`, joint harmonics for
`l w`, `l' w` exist, and the real points act through `Ω` on the theta kernel: the lift with a pure
tensor is unchanged when each factor is replaced by its projection `π w (dsKernel (l w))`. -/
theorem lift_piTensor_integratedRep {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    (v : InfinitePlace E → fockSpace η) (f : 𝒮 V) (g : G E t) :
    S.lift Θ (V.integrated (piTensor
      fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) f) y g =
      S.lift Θ (V.integrated (piTensor v) f) y g := by
  -- Insert `y = realConv e y` for `e = typeKernel (-l) s` and move the real variable to the datum.
  let e : GInf E s → ℂ := typeKernel (-l) s
  let φ : 𝒮 V := V.integrated (piTensor v) f
  have cusp : IsCuspKernel 0 e := isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ
  have y_cont : Continuous y := hy.continuous
  have e_inv (x : GInf E s) : typeKernel l s x⁻¹ = e x := by
    simp [e, typeKernel, ((hΦ _).hasLargeGap le_rfl).isIdempotentKernel_dsKernel.apply_inv,
      ← conj_dsKernel_neg (hΦ _).hasGap_row]
  have h_real (x : GInf E s) : V.integrated (Ω (x, 1) (piTensor v)) f = Θ.ω ((x, 1), 1) φ :=
    (hΘ x 1 (piTensor v) f).symm
  -- At each point the lift is a continuous functional `L g` of the datum, with bounded integrand.
  obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (ψ : 𝒮 V) (g : G E t), S.lift Θ ψ y g = L g ψ :=
    Θ.exists_clm_lift (hy.mem_rapidFunctions cusp)
  obtain ⟨C, A, hC⟩ : ∃ (C : ℝ) (A : ℕ), ∀ (ψ : 𝒮 V) (a : G E s) (g : G E t),
      ‖Θ.θ (Θ.ω (a, g) ψ) * y a‖ ≤ S'.height g ^ A * |C| * ‖ψ‖ :=
    Θ.exists_norm_theta_mul_le (hy.mem_rapidFunctions cusp)
  -- The double integral converges absolutely, as `typeKernel l s x • ω (x, 1) φ` is integrable.
  have h_orbit : Integrable fun x : GInf E s ↦ typeKernel l s x • Θ.ω ((x, 1), 1) φ := by
    simpa only [ContinuousLinearMap.flip_apply, h_real] using
      (integral_typeKernel_smul_piTensor hp hΦ hΩ_left v (V.integrated.flip f)).1
  let F (x : GInf E s) (a : G E s) : ℂ := e x * (Θ.θ (Θ.ω (a, g) φ) * y (a * (x, 1)))
  have h_bound (x : GInf E s) (a : G E s) :
      ‖F x a‖ ≤ S'.height g ^ A * |C| * ‖typeKernel l s x⁻¹ • Θ.ω ((x⁻¹, 1), 1) φ‖ := by
    refine (hC _ (a * (x, 1)) g).trans' ?_
    simp [F, e_inv, Prod.mk_one_one, rep_apply_apply, mul_assoc]
  have h_int : Integrable F.uncurry (volume.prod S.quotMeasure) :=
    ((h_orbit.norm.comp_inv.const_mul _).comp_fst _).mono' (by fun_prop)
      (.of_forall fun p ↦ h_bound p.1 p.2)
  calc _ = ∫ x : GInf E s, typeKernel l s x * S.lift Θ (Θ.ω ((x, 1), 1) φ) y g := by
        simpa [hL, h_real] using
          (integral_typeKernel_smul_piTensor hp hΦ hΩ_left v (L g ∘L V.integrated.flip f)).2.symm
    _ = ∫ x : GInf E s, ∫ a : G E s, F x a ∂S.quotMeasure := by
        -- substitute `x⁻¹` for `x`, then move `(x⁻¹, 1)` from the datum to `y`
        rw [← integral_inv_eq_self]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have h_move : S.lift Θ (Θ.ω ((x⁻¹, 1), 1) φ) y = S.lift Θ φ fun a ↦ y (a * (x, 1)) := by
          simp [Θ.lift_omega_left hy.toIsAutomorphic]
        simp only [F, e_inv, h_move]
        simp only [Space.lift, integral_const_mul]
    _ = ∫ a : G E s, (∫ x : GInf E s, F x a) ∂S.quotMeasure := integral_integral_swap h_int
    _ = S.lift Θ φ (realConv e y) g := by
        simp only [F, Space.lift, realConv, ← integral_const_mul, mul_left_comm]
    _ = S.lift Θ φ y g := by rw [hy.realConv_eq cusp.integrable]

variable [Nonempty n']

/-- Let `Ω` act on pure tensors through the oscillator pairs `π w`, `π' w` and on the theta kernel
through its real points, let `y` be a form of type `-l`, and write `p w = π w (dsKernel (l w))`. Let
`k w` be continuous, with integrable moment of order `card ι`, and
`π' w (k w) (p w (Φ w)) = p w (v w)`. Fix a finite datum `f`. If `F` is the lift of `y` with
`V.integrated Φ₀ f`, where `Φ₀` is the tensor of the Fock vectors of the joint harmonics `Φ w`, then
`x ↦ (∏ w, k w (x w)) * F (g * (x, 1))` is integrable, and its integral is the lift of `y` with the
tensor of the `v w`, at `g`. -/
theorem integral_mul_lift_eq_lift_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w))
    {V : Space E ι η} {S : Space E n s} {S' : Space E n' t} {y : G E s → ℂ} {f : 𝒮 V}
    (Θ : ThetaKernel (𝒮 V) S S') (hΘ : Θ.HasRealPart Ω) (hy : S.IsForm (typeKernel (-l) s) y)
    {k : InfinitePlace E → USign t → ℂ} {v : InfinitePlace E → fockSpace η}
    (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (k_int : ∀ w : InfinitePlace E,
      Integrable fun g : USign t ↦ k w g * ‖(g : Matrix n' n' ℂ)‖ ^ card ι)
    (hk_proj : ∀ w : InfinitePlace E, integratedRep (π' w) (k w)
      (integratedRep (π w) (dsKernel (l w)) (polyVector η (Φ w))) =
        integratedRep (π w) (dsKernel (l w)) (v w)) (g : G E t) :
    let F : G E t → ℂ :=
      S.lift Θ (V.integrated (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) f) y
    Integrable (fun x : GInf E t ↦ (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1))) ∧
      ∫ x : GInf E t, (∏ w : InfinitePlace E, k w (x w)) * F (g * (x, 1)) =
        S.lift Θ (V.integrated (piTensor v) f) y g := by
  -- The lift sees only the projected vector, so this is the local identity under the lift.
  intro F
  let p (w : InfinitePlace E) : fockSpace η →L[ℂ] fockSpace η :=
    integratedRep (π w) (dsKernel (l w))
  obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (φ : 𝒮 V) (g : G E t), S.lift Θ φ y g = L g φ :=
    Θ.exists_clm_lift (hy.mem_rapidFunctions (isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ))
  let pΦ : fockSpace (realSigns E η) := piTensor fun w ↦ p w (polyVector η (Φ w))
  let M (x : GInf E t) : ℂ := (∏ w, k w (x w)) * L g (V.integrated (Ω (1, x) pΦ) f)
  have h_mean : Integrable M ∧ ∫ x, M x = L g (V.integrated (piTensor fun w ↦ p w (v w)) f) := by
    simpa [M, pΦ, p, hk_proj, hΩ_right, ContinuousMultilinearMap.map_smul_univ] using
      integral_piTensor_eq_integratedRep (fun w ↦ (hp w).column_rep.unitary_rep) k k_cont k_int
        (fun w ↦ p w (polyVector η (Φ w))) (L g ∘L V.integrated.flip f)
  -- Translating the lift by `(x, 1)` is acting on the real vector by `Ω (1, x)`.
  have h_translate (x : GInf E t) : F (g * (x, 1)) = L g (V.integrated (Ω (1, x) pΦ) f) :=
    calc F (g * (x, 1)) = S.lift Θ (V.integrated pΦ f) y (g * (x, 1)) :=
          (lift_piTensor_integratedRep hp hΦ hΩ_left Θ hΘ hy _ f _).symm
      _ = L g (V.integrated (Ω (1, x) pΦ) f) := by
          rw [lift_mul_right, ← hL, ← hΘ 1 x pΦ f, Prod.mk_one_one]
  have h_target : S.lift Θ (V.integrated (piTensor v) f) y g =
      L g (V.integrated (piTensor fun w ↦ p w (v w)) f) := by
    rw [← hL, lift_piTensor_integratedRep hp hΦ hΩ_left Θ hΘ hy]
  simpa only [h_translate, h_target] using h_mean

/-- If `Ω` acts on pure tensors place by place through oscillator pairs (commuting oscillator
representations of the two groups), the tensor product of the Fock vectors of joint harmonics `Φ w`
for the parameters `l w`, `l' w` (nonzero polynomials, harmonic and highest for both groups) is a
half edge from the kernel of type `-l` to the kernel of type `l'`. -/
theorem isHalfEdge_of_oscillatorPair {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (hΩ_right : ∀ (v : InfinitePlace E → fockSpace η) (y : GInf E t),
      Ω (1, y) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π' w (y w) (v w)) :
    IsHalfEdge Ω (typeKernel (-l) s) (typeKernel l' t)
      (piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)) := by
  -- Let `p w` be the projection by the kernel of `l w`, which is `conj` of the kernel of `-l w`.
  -- Local identities `π' (k) p Φ = p v` make the lift with `v` the mean against `k` of the lift
  -- with `Φ` (`integral_mul_lift_eq_lift_piTensor`), so all reduces to local facts.
  let p (w : InfinitePlace E) : fockSpace η →L[ℂ] fockSpace η :=
    integratedRep (π w) (dsKernel (l w))
  have cusp : IsCuspKernel 0 (typeKernel (-l) s) :=
    isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ
  refine ⟨cusp, integral_fockInner_mul_typeKernel_ne_zero hp hΦ hΩ_left, ?_, ?_⟩
  · -- the kernel of `l'` fixes `p Φ`, hence the lift `F`, so `F` is a form of that type
    intro V S S' y f Θ hΘ hy K hK
    set F : G E t → ℂ := S.lift Θ (V.integrated (piTensor fun w ↦ polyVector η (Φ w)) f) y
    have h_gap (w : InfinitePlace E) : (toHCParam t (l' w)).HasLargeGap (card ι) :=
      (hΦ w).swap.hasLargeGap le_rfl
    have h_moment (w : InfinitePlace E) :
        Integrable fun g : USign t ↦ dsKernel (l' w) g * ‖(g : Matrix n' n' ℂ)‖ ^ card ι :=
      (h_gap w).integrable_dsKernel_mul_norm_pow (card ι) (Nat.le_succ _)
    have h_fix (g : G E t) : Integrable (fun x : GInf E t ↦ typeKernel l' t x * F (g * (x, 1))) ∧
        ∫ x : GInf E t, typeKernel l' t x * F (g * (x, 1)) = F g :=
      integral_mul_lift_eq_lift_piTensor hp hΦ hΩ_left hΩ_right Θ hΘ hy (by fun_prop) h_moment
        (fun w ↦ (hp w).integratedRep_integratedRep_eq_self (hΦ w) (h_moment w)
          (h_gap w).isIdempotentKernel_dsKernel.convolution_self) g
    have F_eq : realConv (typeKernel l' t) F = F := funext fun g ↦ (h_fix g).right
    rw [← F_eq]
    exact S'.isForm_realConv (isCuspKernel_typeKernel h_gap)
      ⟨Θ.continuous_lift (hy.mem_rapidFunctions cusp), Θ.fixesLeft_lift, K, hK⟩
      fun g ↦ (h_fix g).left
  · -- local bumps `g ↦ α a w g⁻¹` carry `p Φ` to `p` of the factor `v a w` of the monomial `a`
    let v (a : InfinitePlace E × ι →₀ ℕ) (w : InfinitePlace E) : fockSpace η :=
      polyVector η (monomial (a.curry w) 1)
    have local_bump (a : InfinitePlace E × ι →₀ ℕ) (w : InfinitePlace E) :
        ∃ α : DiscreteSeries.Bumps t,
        p w (v a w) = integratedRep (π' w) (fun g ↦ α.1.1 g⁻¹) (p w (polyVector η (Φ w))) :=
      (hp w).exists_bump_integratedRep_eq (hΦ w) _
    choose α hα using local_bump
    rintro _ ⟨P, rfl⟩
    refine ⟨∑ a ∈ P.support, P.coeff a • bumpProduct (α a),
      fun {V S S' y f} Θ hΘ hy ↦ funext fun g ↦ ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : G E t → 𝒮 V →L[ℂ] ℂ, ∀ (φ : 𝒮 V) (g : G E t), S.lift Θ φ y g = L g φ :=
      Θ.exists_clm_lift (hy.mem_rapidFunctions cusp)
    let F : G E t → ℂ := S.lift Θ (V.integrated (piTensor fun w ↦ polyVector η (Φ w)) f) y
    have h_bump (a : InfinitePlace E × ι →₀ ℕ) :
        Integrable (fun x : GInf E t ↦ bumpProduct (α a) x * F (g * (x, 1))) ∧
        ∫ x : GInf E t, bumpProduct (α a) x * F (g * (x, 1)) =
          S.lift Θ (V.integrated (piTensor (v a)) f) y g :=
      integral_mul_lift_eq_lift_piTensor hp hΦ hΩ_left hΩ_right Θ hΘ hy (by fun_prop)
        (fun w ↦ DiscreteSeries.integrable_bump_inv_smul _ (α a w)) (fun w ↦ (hα a w).symm) g
    -- a monomial is a pure tensor, and both sides are linear in `P`
    calc S.lift Θ (V.integrated (polyVector (realSigns E η) P) f) y g
        = ∑ a ∈ P.support, P.coeff a * S.lift Θ (V.integrated (piTensor (v a)) f) y g := by
          conv_lhs => rw [P.as_sum]
          simp [v, hL, piTensor_polyVector, monomial_eq, C_mul', prod_prod_type]
      _ = realConv ⇑(∑ a ∈ P.support, P.coeff a • bumpProduct (α a)) F g := by
          simp [realConv, Finset.sum_mul, mul_assoc, integral_finsetSum, Integrable.const_mul,
            h_bump, integral_const_mul]

end Oscillator

/-- Let `s : n → ℤˣ`, `t : n' → ℤˣ` be the signs of two real unitary groups. At each infinite place
`w`, let `Φ w` be a joint harmonic for `FockDualPair.std t s (γ w) (-γ' w)` with parameters `l' w`,
`-l w`: a nonzero polynomial in variables indexed by `n' × n`, harmonic for both groups and, for
each group, highest of the weight of its lowest `K`-type. Then the Fock vector of the product of the
`Φ w`, each in the variables of `w`, is an edge for `realPairWeil γ γ'` from `typeKernel l s` to
`typeKernel l' t`. This means it is a half edge (`New.IsHalfEdge`, requiring in particular that the
integral of `⟨Φ, Ω (x, 1) Φ⟩` against `conj e / e 1` be nonzero) for these kernels, and also, with
the two groups exchanged, for their conjugates. -/
theorem isEdge_of_isJointHarmonic {Φ : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    [Nonempty n] [Nonempty n']
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) :
    IsEdge (realPairWeil γ γ') (typeKernel l s) (typeKernel l' t)
      ↑(∏ w : InfinitePlace E, rename (w, ·) (Φ w)) := by
  -- On pure tensors the two groups act place by place, through the oscillator pairs `π' w`, `π w`.
  let π (w : InfinitePlace E) :
      USign s →* fockSpace (homSigns s t) →L[ℂ] fockSpace (homSigns s t) :=
    detTwist ((pairHom t s).comp (MonoidHom.inl (USign s) (USign t))) (-γ' w)
  let π' (w : InfinitePlace E) :
      USign t →* fockSpace (homSigns s t) →L[ℂ] fockSpace (homSigns s t) :=
    detTwist ((pairHom t s).comp (MonoidHom.inr (USign s) (USign t))) (γ w)
  have h_pair (w : InfinitePlace E) : OscillatorPair (.std t s (γ w) (-γ' w)) (π' w) (π w) :=
    oscillatorPair_detTwist
  have hπ (v : InfinitePlace E → fockSpace (homSigns s t)) (x : GInf E s) :
      realPairWeil γ γ' (x, 1) (piTensor v) = piTensor fun w ↦ π w (x w) (v w) := by
    simp [π, realPairWeil, pairHomInf, realWeil_piTensor, ContinuousMultilinearMap.map_smul_univ]
  have hπ' (v : InfinitePlace E → fockSpace (homSigns s t)) (y : GInf E t) :
      realPairWeil γ γ' (1, y) (piTensor v) = piTensor fun w ↦ π' w (y w) (v w) := by
    simp [π', realPairWeil, pairHomInf, realWeil_piTensor, ContinuousMultilinearMap.map_smul_univ]
  rw [← piTensor_polyVector Φ]
  constructor
  · -- the half edge from `l` to `l'` comes from the swapped pair
    rw [← neg_neg l]
    exact isHalfEdge_of_oscillatorPair (fun w ↦ (h_pair w).swap) (fun w ↦ (hΦ w).swap) hπ hπ'
  · -- for the reverse one, conjugation changes the sign of the parameters
    have h_conj : Star.star (typeKernel l s) = typeKernel (-l) s :=
      funext fun x ↦ by simp [typeKernel, ← conj_dsKernel_neg (hΦ _).hasGap_column]
    have h_conj' : Star.star (typeKernel l' t) = typeKernel (-l') t :=
      funext fun y ↦ by simp [typeKernel, ← conj_dsKernel_neg (hΦ _).hasGap_row]
    rw [h_conj, h_conj']
    exact isHalfEdge_of_oscillatorPair h_pair hΦ hπ' hπ

end Edge

/-!
## Arrows: the theta lift on forms, equivariance and adjoints

The theta lift as a linear map between spaces of forms. A theta kernel K for spaces S and T
(`New.ThetaKernel`) consists of a representation ω of the pair of their adelic unitary groups and a
functional θ, and `New.Space.lift` integrates a function on the first group against the kernel
θ(ω(g, h)φ). `New.Space.Form S e` is the space of forms of type e on S (`New.Space.IsForm`), and
`New.ThetaKernel.swap` exchanges the two groups, so that its lifts are the transposed lifts.
-/

section Arrow

open _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.InnerProductSpace _root_.Submodule _root_.LinearMap

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T) (e : GInf E s → ℂ)
  (e' : GInf E t → ℂ) {φ φ' : X}

variable {K e e'}

/-- Let Φ be an edge e → e' for the real Weil representation `realPairWeil γ γ'`. This means Φ is a
half edge from e to e', and also, with the two groups exchanged, from ē' to ē. A half edge requires
that e is a cusp kernel of order 0, that ∫⟨Φ, Ω(x,1)Φ⟩·conj e(x)/e(1) dx ≠ 0, and that lifts with Φ
of forms of type e are of type e' once they have a level. Let a, b be automorphic characters of
weights γ, γ' with tame parts ψ, ψ', and let f lie in the finite part of the data space of
`S.hom T`. Then for the theta kernel `pairThetaKer S T a b`, the datum
Φ ⊗ f = `integrated (S.hom T) Φ f` is an arrow e → e' (forms of type e are rapid and lift to forms
of type e'), and for the swapped kernel it is an arrow ē' → ē. -/
lemma IsEdge.isArrow [WeilData E] {γ γ' : NumberField.InfinitePlace E → ℤ}
    {Φ : Fock.fockSpace (realSigns E (homSigns s t))}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)}
    (hΦ : IsEdge (realPairWeil γ γ') e e' Φ) (a b : AutChar E) [a.HasWeight γ ψ] [b.HasWeight γ' ψ']
    (hf : f ∈ (S.hom T).finitePart) :
    IsArrow (pairThetaKer S T a b) e e' (integrated (S.hom T) Φ f) ∧
      IsArrow (pairThetaKer S T a b).swap (star e') (star e) (integrated (S.hom T) Φ f) := by
  -- `f`, hence the datum, is fixed by a level `U × U'`, and real points act on the real vector
  -- only. Under these two conditions `IsHalfEdge.isForm_lift` says that the lift is a form.
  obtain ⟨U, U', h_fix⟩ : ∃ (U : OpenSubgroup (Gf E n)) (U' : OpenSubgroup (Gf E n')),
      ∀ k ∈ U, ∀ k' ∈ U', pairWeil S T a b ((1, k), 1, k') f = f := exists_level_pairWeil a b hf
  let Θ : ThetaKernel (𝒮 (S.hom T)) S T := pairThetaKer S T a b
  have h_real : Θ.HasRealPart (realPairWeil γ γ') := pairWeil_integrated S T a b
  have h_real_swap : Θ.swap.HasRealPart (realPairWeil γ γ' ·.swap) := by
    simp [Θ, ThetaKernel.HasRealPart, pairWeil_integrated]
  have h_level (y : G E s → ℂ) : HasLevel (lift Θ (integrated (S.hom T) Φ f) y) U' := by
    simp +contextual [Θ, h_fix, lift_mul_right, ← Prod.mk_one_one]
  have h_level_swap (y : G E t → ℂ) : HasLevel (lift Θ.swap (integrated (S.hom T) Φ f) y) U := by
    simp +contextual [Θ, h_fix, lift_mul_right, ← Prod.mk_one_one]
  constructor
  · exact fun y ↦ ⟨y.prop.mem_rapidFunctions hΦ.isCuspKernel_source,
      hΦ.isForm_lift Θ h_real y.prop U' (h_level y)⟩
  · exact fun y ↦ ⟨y.prop.mem_rapidFunctions hΦ.swapped.isCuspKernel_source,
      hΦ.swapped.isForm_lift Θ.swap h_real_swap y.prop U (h_level_swap y)⟩

namespace IsArrow

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.CompactLift.DefiniteThetaLift
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts between definite unitary groups and algebraic lifts by jets

This file studies the theta correspondence from the definite space `I_n` to `I_n'` (`New.stdSpace`),
for a weight that goes up from rank `n` to the larger rank `n'` (`New.IsLiftWeight`). There are two
lifts between these groups. The theta lift is an integral of a theta kernel over `[U(n)]`, and the
algebraic lift is a class sum with the matrix of jets `New.thetaKernel`.

## Main definitions and results

* `New.IsHCParam.paramsCorrespond_iff`: the parameter `l` of the weight in rank `n` corresponds to
  `l'` (`New.ParamsCorrespond`) exactly when `l'` is the parameter of the weight `(κ, ea)` in rank
  `n'`, with the same columns `κ`.
* `New.exists_lift_ofAlgForm_eq_smul`: the analytic theta lift `New.Space.lift` with the joint
  harmonic `New.jointHarmonic` as real datum is a constant (possibly zero), divided by the index of
  the level, times the lift `New.Kernel.lift` of algebraic forms by `New.thetaKernel`.
* `New.isThetaLift_thetaKernel`: the lifts of the kernels of jets are theta lifts in the sense of
  `New.Space.IsThetaLift`.

Notions from other files:
* `New.IsLiftWeight`: `n < n'`, no column of `κ` has height strictly between the two ranks, and the
  exponent in rank `n` is `eb` plus the number `κ w (card n)` of columns of height `n`.
* `New.thetaKernel`: the kernel whose matrix at a finite datum is made of the Taylor coefficients
  (jets) of its theta series, paired with Schur polynomials.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.

## Relation to the literature

Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms. The
pair is U(n)×U(n′) over a CM field with `New.WeilData`, n < n′, and the kernel is the matrix of
Taylor coefficients of the theta function against Schur polynomials. The constant is left
unspecified. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne
1978; R. Howe, Transcending classical invariant theory, JAMS 2 (1989).
-/

/-! ## The harmonic theta lift of definite spaces as a multiple of the algebraic lift -/

section DefiniteLift

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.MvPolynomial _root_.Fintype _root_.GRHReadable.New.Space

variable {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
  {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
  {ea eb ec : InfinitePlace E → ℤ}

/-- The image of `l w` under a map `f`, for `l` twice the Harish-Chandra parameter of `(κ, ec)`
(`New.IsHCParam`), is the image of the first `card n` values of `hcParameter`. -/
lemma New.IsHCParam.image_comp_eq (h : IsHCParam κ ec l) (w : InfinitePlace E) (f : ℤ → ℤ) :
    univ.image (fun i : n ↦ f (l w i)) =
      (range (card n)).image (fun p : ℕ ↦ f (hcParameter κ ec (card n) w p)) := by
  classical
  simpa [image_image, Function.comp_def] using congrArg (image f) (h.image_eq w)

/-- Theta correspondence of definite spaces of ranks `n < n'`. Let `E` be a number field, let
`κ τ h` be the number of columns of height `h` at the infinite place `τ`, and let the weight
`(κ, ec)` go up from rank `n` to rank `n'` along `eb` (`New.IsLiftWeight`): `card n < card n'`, no
column has height strictly between `card n` and `card n'`, and `ec τ = eb τ + κ τ (card n)`. Let `l`
be the parameter of `(κ, ec)`, that is, twice its Harish-Chandra parameter in some order; then `l`
and `l'` correspond (`New.ParamsCorrespond`: the block rule `New.IsBlockRule` (for `n ≤ n'`, among
its conditions: the entries `l' w - 2 ea w + card n` are those of `l w - 2 eb w + card n'` plus
`doubledBlock (card n' - card n)`) holds at every infinite place, for the signs `1` and characters
of U(1) of weights `ea`, `eb`) exactly when `l'` is the parameter of `(κ, ea)`. -/
lemma New.IsHCParam.paramsCorrespond_iff (hl : IsHCParam κ ec l) (hκ : IsLiftWeight n n' κ eb ec) :
    ParamsCorrespond (n := n) (n' := n') ea eb l l' 1 1 ↔ IsHCParam κ ea l' := by
  classical
  obtain ⟨fits, h_lt, rfl⟩ := hκ
  -- No column has height strictly between the two ranks.
  have sum_eq (w : InfinitePlace E) (p : ℕ) :
      ∑ x ∈ Ioo p (card n'), κ w x = ∑ x ∈ Ioc p (card n), κ w x :=
    (sum_subset (Ioc_subset_Ioo_right h_lt) (by grind [FitsRanks])).symm
  -- The shifted entries of the parameter of `(κ, ea)` in rank `n'`, in decreasing order.
  let entry (w : InfinitePlace E) (p : ℕ) : ℤ :=
    hcParameter κ ea (card n') w p - 2 * ea w + card n
  -- The first `card n` of them are positive, and they are the shifted entries of `l`.
  have h_low (w : InfinitePlace E) (p : ℕ) (hp : p < card n) :
      hcParameter κ (fun τ ↦ eb τ + κ τ (card n)) (card n) w p - 2 * eb w + card n' = entry w p ∧
        0 < entry w p := by
    have h_split : (Ioo p (card n)).sum (κ w) + κ w (card n) = ∑ x ∈ Ioc p (card n), κ w x :=
      sum_Ioo_add_eq_sum_Ioc hp
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq]
    omega
  -- The others form the block `[n' - n]`.
  have h_high (w : InfinitePlace E) (p : ℕ) (hp : card n ≤ p) :
      entry w p = card n' + card n - 1 - 2 * p := by
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq, Ioc_eq_empty hp.not_gt,
      Finset.sum_empty]
    omega
  have h_entries (w : InfinitePlace E) :
      univ.image (shiftedEntry (eb w) (card n') (l w)) ∪ doubledBlock (card n' - card n) =
        (range (card n')).image (entry w) := by
    have h_small : univ.image (shiftedEntry (eb w) (card n') (l w)) =
        (range (card n)).image (entry w) :=
      (hl.image_comp_eq w fun y : ℤ ↦ y - 2 * eb w + card n').trans
        (image_congr fun p hp ↦ (h_low w p (by simpa using hp)).1)
    have h_block : doubledBlock (card n' - card n) = (Ico (card n) (card n')).image (entry w) := by
      ext y
      simp only [doubledBlock, mem_image, mem_range, mem_Ico]
      refine ⟨fun ⟨b, hb, hy⟩ ↦ ⟨card n + b, ?_⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p - card n, ?_⟩⟩
      · grind [h_high w (card n + b) (by omega)]
      · grind [h_high w p hp.1]
    rw [h_small, h_block, ← image_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) h_lt.le]
  constructor
  · intro h_rule w
    refine ⟨(h_rule w).hasGap_right.injective, fun r ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ :
        ∃ p ∈ range (card n'), entry w p = shiftedEntry (ea w) (card n) (l' w) r :=
      mem_image.1 (by simp [← h_entries, ← (h_rule w).entries_of_le h_lt.le])
    exact ⟨p, mem_range.1 hp, by simpa [entry, shiftedEntry] using h_eq.symm⟩
  · intro hl' w
    refine ⟨hl.hasGap w _, hl'.hasGap w _, fun _ ↦ ?_, fun h_ge ↦ absurd h_lt h_ge.not_gt,
      -- The signs are all `1`; the last condition concerns negative shifted entries of `l`.
      fun _ _ _ _ ↦ rfl, fun c _ _ h_neg ↦ ?_⟩
    · exact (hl'.image_comp_eq w fun y : ℤ ↦ y - 2 * ea w + card n).trans (h_entries w).symm
    · -- A shifted entry of `l` is positive, so it is not negative.
      obtain ⟨p, hp, hc⟩ : ∃ p < card n, l w c = hcParameter κ _ (card n) w p := (hl w).2 c
      grind [shiftedEntry, h_low w p hp]

end DefiniteLift

/-! ## The algebraic lift by jets as a theta lift -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open _root_.NumberField _root_.CompactlySupported _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-- Let k, k' be integral finite points of the two unitary groups and x = k'⁻¹yk modulo 𝔪, where
`𝔪.reductionGL` is the reduction modulo 𝔪 (if the proof `hx` of this equation is omitted, it is
sought by `simp; rfl`). Let v be a real Fock vector and vac the vacuum outside 𝔪. For characters a,
b the representation `pairWeil` at (k, k') sends the datum v ⊗ 1_x ⊗ vac to a(det k') b(det k)⁻¹
(the value of `pairChar`) times the datum v ⊗ 1_y ⊗ vac. -/
theorem pairWeil_modDatum_single {a b : AutChar E} {x y : Matrix n' n 𝔪.ResidueRing}
    {v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))}
      (k : stdLevel E n)
    (k' : stdLevel E n') (hx : x = (𝔪.reductionGL k')⁻¹.val * y * (𝔪.reductionGL k).val := by
      simp
      rfl) :
    let g := ((1, k.val), 1, k'.val)
    pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
      pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by
  -- By `pairWeil_modDatum_stdLevel` the indicator of `x` is precomposed with `m ↦ k'⁻¹ * m * k`
  -- modulo `𝔪`.
  have h_single : (fun m : Matrix n' n 𝔪.ResidueRing ↦ (Pi.single x 1 : _ → ℂ)
      ((𝔪.reductionGL k')⁻¹.val * m * (𝔪.reductionGL k).val)) = Pi.single y 1 := by
    ext m
    simp [hx, Pi.single_apply, Matrix.mul_left_inj_of_invertible,
      Matrix.mul_right_inj_of_invertible]
  intro g
  rw [pairWeil_modDatum_stdLevel, h_single]
  simp [g]

/-- The two functions k(false), k(true) on G_∞ are complex conjugates of each other, and each
satisfies `New.IsCuspKernel` of order 0. -/
def IsConjKernelPair : Prop := ∀ d : Bool, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)

omit [WeilData E] in
/-- Let `n` be nonempty and `l` an integer parameter at each infinite place. If the Harish-Chandra
parameter `toHCParam s` of `negIf d l` (which is `-l` if `d` is true and `l` otherwise) has a large
gap (`HasLargeGap 0`) at every infinite place, the kernels of `l` and `-l` are cuspidal and
conjugate to each other. -/
theorem isConjKernelPair_kernelPair {d : Bool} [Nonempty n]
    (h_gap_d : ∀ w : InfinitePlace E, (toHCParam s (negIf d l w)).HasLargeGap 0) :
    IsConjKernelPair (kernelPair l s) := by
  -- Both `l` and `-l` have the gap that makes the type cuspidal; by `conj_dsKernel_neg` their
  -- kernels are conjugate.
  have h_gap (w : InfinitePlace E) : (toHCParam s (l w)).HasLargeGap 0 := by
    cases d
    · exact h_gap_d w
    · simpa [HCParam.HasLargeGap] using (h_gap_d w).neg
  have h_conj : typeKernel l s = star (typeKernel (-l) s) :=
    funext fun x ↦ by simp [typeKernel, ← conj_dsKernel_neg (h_gap _)]
  rintro (_ | _)
  · exact ⟨isCuspKernel_typeKernel h_gap, eq_star_of_eq_star h_conj⟩
  · exact ⟨isCuspKernel_typeKernel fun w ↦ (h_gap w).neg, h_conj⟩

/-! ### Pairs with two separately given characters -/

/-! ### Lifts along an edge family -/

variable {a k k'} {d : Bool}

omit [WeilData E] in
/-- A form of a type from a conjugate cuspidal pair decreases rapidly. -/
lemma IsConjKernelPair.form_mem_rapidFunctions (hk : IsConjKernelPair k) (y : S.Form (k d)) :
    y.val ∈ S.rapidFunctions :=
  y.prop.mem_rapidFunctions (hk d).left

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Exchange

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n'] [DecidableEq n'] [Fintype m'] [DecidableEq m']
  {s : n → ℤˣ} {t : m → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : Space E n s} {T : Space E m t}
  {S' : Space E n' s'} {T' : Space E m' t'}

/-- Relabelling the coordinates of a hermitian space along a bijection `e` that carries the signs
`s` to `t` preserves the height of group elements. -/
lemma Space.height_reindex (e : n ≃ m) (he : s ∘ e.symm = t) (g : G E s) :
    (S.reindex e he).height (G.reindex (t := t) e he g) = S.height g := by
  -- Relabelling vectors along `e` matches the two lattices and preserves the Euclidean norm.
  let V := S.move g
  let V' := (S.reindex e he).move (G.reindex (t := t) e he g)
  have h_vec (ξ : n → E) : V'.vecAtPoint (ξ ∘ e.symm) = V.vecAtPoint ξ ∘ e.symm := by
    simp [V, V', ↓vecAtPoint_move, vecAtPoint, reindex, ← map_inv, mulVec_eq_sum, reindex_equiv e,
      funext_iff]
  have h_mem (ξ : n → E) : ξ ∘ e.symm ∈ V'.baseLattice ↔ ξ ∈ V.baseLattice := by
    simp [baseLattice, h_vec, reindex_equiv e]
  have h_norm (ξ : n → E) : ‖V'.archCoords (ξ ∘ e.symm)‖ = ‖V.archCoords ξ‖ := by
    simp [archCoords, h_vec, PiLp.norm_eq_of_L2, sum_prod_type, reindex_equiv e]
  suffices h_min : V'.firstMinimum = V.firstMinimum from congrArg (·⁻¹) h_min
  simp only [firstMinimum, image, reindex_equiv (e.piCongrLeft' fun _ ↦ E)]
  simp [show ∀ ξ, e.piCongrLeft' (fun _ ↦ E) ξ = ξ ∘ e.symm from fun _ ↦ rfl, h_mem, h_norm,
    funext_iff, reindex_equiv e]

/-- Let the types `k` form a conjugate cuspidal pair. The product of the moderate weight
`w.weightFn`, a form of type `k d` on `S` (which decreases rapidly) and a form on `T`, read along
`w.comparisonMap` and moved by `r`, is integrable. -/
lemma Space.integrable_moderate_mul_forms {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    {r : G E t} (hk : IsConjKernelPair k) (w : S.ModerateWeight T) (f : S.Form (k d))
    (y : T.Form e) :
    Integrable (fun z : G E s ↦ w.weightFn z * f z * y (w.comparisonMap z * r)) S.quotMeasure := by
  -- the rapid `f` times the moderate weight is integrable, and `y` is bounded
  have h_int : Integrable (⇑w.weightFn * f.val) S.quotMeasure :=
    ((hk.form_mem_rapidFunctions f).right.mul w.isModerate).integrable
      (w.weightFn.continuous.mul f.prop.continuous)
  exact y.prop.isBoundedMeasurable.integrable_mul_comp h_int fun z : G E s ↦ w.comparisonMap z * r

variable [WeilData E]

/-- The integral over the quotient of the group of `S` of the weight, a form on `S`, and a form on
`T` that is pulled back along `w.comparisonMap` and translated by the real point `r`. -/
noncomputable def Space.periodPairing {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    (h : IsConjKernelPair k) (w : S.ModerateWeight T) (r : GInf E t) :
    S.Form (k d) →ₗ[ℂ] T.Form e →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun f y ↦ ∫ z : G E s, w.weightFn z * f z * y (w.comparisonMap z * (r, 1)) ∂S.quotMeasure)
    -- additivity needs the integrability `integrable_moderate_mul_forms` of the two summands
    (fun f f' y ↦ by
      simp [show (f + f').val = f.val + f'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add, add_mul])
    (fun c f y ↦ by
      simp [show (c • f).val = c • f.val from rfl, ← integral_const_mul, mul_assoc, mul_left_comm])
    (fun f y y' ↦ by
      simp [show (y + y').val = y.val + y'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add])
    (fun c f y ↦ by
      simp [show (c • y).val = c • y.val from rfl, ← integral_const_mul, mul_left_comm])

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.AdmissibleData
attribute [-instance] _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Admissible data

Fix parameters `P : New.Parameters`. The data `D : New.Data P` are the objects that grow with the
length `x` of the prime sum: scales, ranks, the field `E`, the `a`-places and `b`-places, weights,
three primes, and numbers read off from them.

Letters used in comments, and the names in the code:

| letter | code |
|---|---|
| `p₀`, `p₁` | `D.levelPrime 0`, `D.levelPrime 1` |
| `π_M`, `π_N` | `star D.piMBar`, `D.piN` |
| `κ(τ)`, `κ_j(τ)` | `D.weight τ`, `D.liftWeight j τ` |
| `s`, `Δ` | `D.towerExp`, `D.gap` |
| `s_∞`, `s_fin` | `D.jetSize`, `D.primeSum` |

## Main definitions and results

* `New.Data`: the data; `New.Parameters.IsSparse` is the condition on the `b`-places. The scales and
  ranks are asked to lie in ranges only. The data with the exact values are
  `New.Parameters.IsAdmissibleData`; they are admissible for large `x`
  (`New.eventually_exists_data_of_isAdmissibleData`). Sizes are compared in the files `Magnitudes`
  and `Sizes` of this folder.
* `New.Parameters.logLevelMin_mem_Icc`: the lower end `N₋` of the range for the level has logarithm
  between `m log b` and `24 m log b`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`; they determine the field `P.K = ℚ(√-d)`.
* `New.towerDeg s`: the number `3 l₀ 2 ^ s`, where `l₀ = New.l₀ s` is, for `s ≥ 1`, the least power
  of `3` above `27 s`. The modulus `P.q₁ s` is `q₀ * towerDeg s`.
* `P.E s`, `P.Φ s`: the field `E = K(ζ)`, with `ζ` a primitive `q₁`-th root of unity, and its
  infinite places, which form a group isomorphic to `(ℤ/q₁)ˣ`.
* `P.q₂ s`: the number `(q₀ d) ^ (s + 6)`.
-/

noncomputable section

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set
open _root_.Real (exp log)

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The number `q₁ d`; the field `E` lies in the cyclotomic field of this order. -/
protected abbrev cyclotomicConductor : ℕ := D.q₁ * P.d

end New.Data

/-! ## The size of `N₋`

The bounds for `N₋` do not involve the level `N`, so they can be used to construct it. -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

section MainSummandWeights

variable {E : Type*} [Field E] {P : Parameters} (D : Data P)

/-- The crystalline loss of three natural numbers h, b, l: the l-adic valuation of the product of
(2b)! and P^(h³), where P is the product of the natural numbers k with
max(b − 30h³, 0) < k ≤ b + 30h³. -/
@[irreducible]
def crystallineLoss (h b l : ℕ) : ℕ :=
  padicValNat l
    ((2 * b).factorial * (∏ k ∈ Finset.Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3)

end MainSummandWeights

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Logarithmic bounds for the sizes of the data

The class `New.Data.HasLogBound D u F l` says `|F| ≤ exp l` for `u = true` (`New.Data.HasLogUpper`)
and `exp l ≤ F` for `u = false` (`New.Data.HasLogLower`). Instance search computes the exponent `l`
from the shape of `F`, and comparing exponents then proves inequalities between the numbers attached
to the data `D`. A table of the sizes is in `New.Reduction.Data.Sizes`.

## Main definitions and results

* `New.Data.HasLogBound.of_mem_Icc`: a quantity between two others inherits their exponents,
  weakened to a given one. `New.Data.HasLogBound.of_lower_of_upper` weakens the exponents of one
  quantity.
* `New.Data.lt_of_hasLogBound`, `New.Data.le_of_hasLogBound`, `New.Data.nat_lt_of_hasLogBound`,
  `New.Data.nat_le_of_hasLogBound`: an upper exponent of `F` below a lower exponent of `G` gives
  `F < G`, and so also `F ≤ G`. The comparison of exponents is a default argument, a linear problem
  in `log x`, `log x₁`, `log b`, `log log b`, `log log x₁` and `New.Parameters.constantBound` that
  `grind` decides from `New.Data.scale_inequalities`. So `D.le_of_hasLogBound` or
  `D.nat_le_of_hasLogBound` alone proves such an inequality.
* `New.Data.k_add_t_add_one_le_halfGap`: at the end, inequalities and parities of the ranks `m`,
  `k`, `r`, `t`, `n j` and of `halfGap`.

Notions from other files:
* `New.Data P`: the data for the parameters `P = (q₀, d)`, with `q₀` a modulus and `d` a prime,
  among them the scales `x`, `x₁`, `b` (`D.natX`, `D.natX₁`, `D.natB` as natural numbers) with their
  logarithms `logX`, `logX₁`, `logB`, the ranks `m`, `r`, the exponent `s = D.towerExp` with
  `2 ^ s = m ^ 22` and the primes `p₀`, `p₁` (`D.levelPrime`).
* `D.q₁ = q₀ * towerDeg s`: the order of the root of unity that generates the number field
  `E = P.E s` over `K = ℚ(√-d)`; `P.q₂ s = (q₀ d) ^ (s + 6)` is a multiple of `q₁ d`.
* `D.weight`: the weight at the places `D.Φ`; it is `b` on the set `D.bPlaces` of `b`-places and
  `offWeight = a / x₁` elsewhere, where `a = x b`.
-/

noncomputable section

open _root_.Real _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

/-- An upper exponent of `F` is one of `|F|`. -/
instance instHasLogUpperAbsReal [D.HasLogUpper F l] : D.HasLogUpper |F| l := by grind [HasLogBound]

end

/-! ### Comparing two quantities by their exponents -/

/-! ### Sizes of the derived parameters -/

/-- An upper exponent of `|log F| + |log G|` is one of `log (F * G)`, also if `F` or `G` is zero. -/
instance instHasLogUpperLogHMulRealOfHAddAbs [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (Real.log (F * G)) l := by
  grind [HasLogBound, log_mul]

/-! ### Inequalities and parities of the ranks -/

/-- The ranks `n j = k + j (t + 1)` increase with `j`. -/
lemma n_mono : Monotone D.n := fun i j hij ↦ by
  simp only [n]
  gcongr

attribute [grind] t gap

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.ChosenPlaces
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chosen places, characters of given weight, finiteness of pairs and sizes of the different

Fix admissible data `D` (`New.Data`) with primes p₀, p₁ (p_i is `D.levelPrime i`) and an integer
`D.piMBar` of K of norm p₀p₁. The chosen places are the finite places of E that divide the complex
conjugate of `D.piMBar`.

The file defines residue characters at the chosen places, characters of U(1)(𝔸) of given weight and
pairs, and proves that there are finitely many pairs. It also bounds the generator of the different
of E and the root discriminant at the infinite places between `x ^ 10` and `x ^ 12`, where `log x`
is `D.logX`.

## Main definitions and results

* `New.Data.IsChosen`, `New.Data.ChosenPlace`: the chosen places, and those above p_i. Each lies
  above p₀ or p₁ (`New.Data.exists_levelPrime_mem_of_isChosen`). A place above p_i has norm p_i
  (`New.Data.q_eq_levelPrime`).
* `New.Data.chiMLocal`: residue characters of order q₂ at the chosen places, trivial elsewhere. At a
  chosen place it is the q₂-th power of a character `New.Data.chiMLocalRoot` of order q₂².
* `New.Data.chiZero`, `New.Data.chiM`: characters of U(1)(𝔸) of weight -w₀ and trivial tame part,
  and of weight 0 and tame part `New.Data.chiMLocal`. By
  `New.AutChar.exists_hasWeight_of_prod_eq_one` they exist because the formula of
  `New.AutChar.HasWeight` gives 1 on the integral rational points of U(1), which are q₁-th roots of
  unity (`New.Data.exists_char_hasWeight`).
* `New.Data.CriticalPair`: a character of weight -c with tame part trivial off the chosen places,
  and an integer z with 1 ≤ z ≤ t and z ≤ c ≤ 4b. There are finitely many
  (`New.Data.finite_criticalPair`).
* `New.Data.hasLogBound_deltaE`: at every infinite place the generator `New.Parameters.deltaE` of
  the different has absolute value in `[x ^ 10, x ^ 12]`.
* `New.Data.rootDisc_mem_Icc`, `New.Data.hasLogBound_rootDisc`: so does the root discriminant
  `New.Data.rootDisc`, their geometric mean. The class `D.HasLogBound u F l` says `|F| ≤ exp l` for
  `u = true` and `exp l ≤ F` for `u = false`; so `(if u then 12 else 10) * log x` gives both bounds
  at once.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁, a multiple of q₀ that
  depends on the exponent s = `D.towerExp` of the data; `New.Data.Φ` is the type of its infinite
  places.
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.Parameters.q₂`: The natural number q₂ = (q₀d)^(s+6); q₂² divides p_i - 1.
* `New.Data.liftWeight`: The number w_j(σ) = κ(σ) + (j + 1/2) Δ, with κ = `New.Data.weight`, the gap
  Δ = `New.Data.gap` and Δ/2 = `New.Data.halfGap`.
-/

noncomputable section

/-! ## Chosen places and characters of given weight -/

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.MulChar _root_.GRHReadable.New.Parameters _root_.NeZero _root_.GRHReadable.New.AutChar _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) {i : Fin 2} {w : FinPlace D.E}

/-! ### The chosen places -/

lemma piM_ne_zero : D.piM ≠ 0 := by simp

/-! ### The residue characters ω -/

/-! ### The characters `chiZero` and `chiM`, and pairs -/

end New.Data

/-!
## Finiteness of pairs

The type `New.Data.CriticalPair` is finite. The input is the finiteness of the set of characters of
a given weight and tame part (`New.AutChar.finite_setOf_hasWeight`).
-/

/-! ## Bounds for the different and the root discriminant at infinity -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.RegularParameters
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights of regular parameters and bounds on boxes

A weight is a pair `(κ, e)`: `κ w h` is the number of columns of height `h` at the place `w`, and
`e w` is the power of the determinant. `New.IsHCParam κ e l` says that `l w` lists twice the
Harish-Chandra parameter of `(κ, e)` in some order. This file finds a weight for each regular
parameter `l = 2λ` (`New.HCParam.HasGap`). It also bounds a weight by its parameter: the number of
boxes and the power of the determinant.

## Main definitions and results

* `New.Exchange.boxes_le_card_mul_of_isHCParam`, `New.Exchange.natAbs_le_of_isHCParam`: a bound `β`
  on the entries of `l` bounds the number of boxes and, for nonempty `n`, the determinant power.
* `New.Exchange.exists_isHCParam_of_hasGap`: every regular parameter comes from a weight;
  `New.Exchange.exists_isHCParam_of_le` adds control of the determinant power from below.

Notions from other files:
* `New.boxes κ N`: the number of boxes in the columns of height below `N`, over all places.
-/

noncomputable section

section WeightsOfParameters

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Exchange

variable {Φ n : Type} [Fintype Φ] [Fintype n]

/-- Let `v` be injective and `g ≤ v i` on a finite set `S`. There are column multiplicities `κ`,
equal to a given `f` above the height `#S`, such that each `v i` with `i ∈ S` is
`g + (κ (p + 1) + ⋯ + κ #S) + #S - 1 - p` for a position `p < #S`. -/
lemma exists_eq_add_card_add_sum_Ioc {ι : Type} {v : ι → ℤ} (hv : v.Injective) (S : Finset ι)
    (g : ℤ) (f : ℕ → ℕ) (hg : ∀ i ∈ S, g ≤ v i) :
    ∃ κ : ℕ → ℕ, (∀ k > #S, κ k = f k) ∧
      ∀ i ∈ S, ∃ p < #S, v i + p + 1 = g + (#S + ∑ k ∈ Ioc p #S, κ k : ℕ) := by
  classical
  -- The numbers `κ 1, …, κ (#S - 1)` are the gaps between consecutive values of `v`, less one, and
  -- `κ #S` is the gap between the smallest value and `g`.
  induction S using induction_on_min_value v generalizing g f with
  | empty => exact ⟨f, fun _ _ ↦ rfl, by simp⟩
  | insert a S ha h_min ih =>
    -- The index `a` of the smallest value takes the last position.
    have h_gap (i : ι) (hi : i ∈ S) : v a + 1 ≤ v i :=
      (h_min i hi).lt_of_ne (hv.ne (ne_of_mem_of_not_mem hi ha).symm)
    have h_le : g ≤ v a := hg a (mem_insert_self a S)
    obtain ⟨κ, h_high, h_position⟩ :=
      ih (v a + 1) (Function.update f (#S + 1) (v a - g).toNat) h_gap
    have h_new : (κ (#S + 1) : ℤ) = v a - g := by simp [h_high, Int.toNat_sub_of_le h_le]
    simp only [card_insert_of_notMem ha, forall_mem_insert]
    refine ⟨κ, fun k hk ↦ ?_, ⟨#S, Nat.lt_succ_self _, ?_⟩, fun i hi ↦ ?_⟩
    · rw [h_high k (by omega), Function.update_of_ne hk.ne']
    · simp
      omega
    · obtain ⟨p, hp_lt, hp_eq⟩ := h_position i hi
      exact ⟨p, by omega, by grind [sum_Ioc_succ_top]⟩

/-- Let each `l w` be a parameter of gap `c` for the signs `s`, and let
`e w ≤ l w i / 2 + card n / 2` for all `i` (integer divisions). Then `l` is twice the Harish-Chandra
parameter of a weight with column multiplicities `f` and determinant power `e w + f w (card n)`. The
parameter sees only the columns of height below `card n` and the determinant power, so above that
height `f` can be prescribed, as `κ`. -/
lemma exists_isHCParam_of_le {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e : Φ → ℤ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c)
    (he_le : ∀ (w : Φ) (i : n), e w ≤ l w i / 2 + Fintype.card n / 2) :
    ∃ f : Φ → ℕ → ℕ,
      IsHCParam f (fun w : Φ ↦ e w + f w (Fintype.card n)) l ∧
      ∀ w : Φ, ∀ k > Fintype.card n, f w k = κ w k := by
  classical
  -- By parity `l w i` is determined by its half, so the halves are distinct; apply
  -- `exists_eq_add_card_add_sum_Ioc` to them.
  have h_parity (w : Φ) (i : n) : (l w i + Fintype.card n - 1) % 2 = 0 :=
    Int.even_iff.1 ((hc w).parity i)
  have h_half (w : Φ) : Function.Injective fun i : n ↦ l w i / 2 := fun i j _ ↦
    (hc w).injective (by grind [h_parity w i, h_parity w j])
  have h_exists (w : Φ) : ∃ κ' : ℕ → ℕ, (∀ k > Fintype.card n, κ' k = κ w k) ∧
      ∀ i : n, ∃ p < Fintype.card n, l w i / 2 + p + 1 = e w - Fintype.card n / 2 +
        (Fintype.card n + ∑ k ∈ Ioc p (Fintype.card n), κ' k : ℕ) := by
    simpa using exists_eq_add_card_add_sum_Ioc (h_half w) univ (e w - Fintype.card n / 2) (κ w)
      fun i _ ↦ sub_le_iff_le_add.2 (he_le w i)
  choose f h_high h_position using h_exists
  refine ⟨f, fun w ↦ ⟨(hc w).injective, fun i ↦ ?_⟩, h_high⟩
  obtain ⟨p, hp_lt, hp_eq⟩ := h_position w i
  refine ⟨p, hp_lt, ?_⟩
  have h_split : (Ioo p (Fintype.card n)).sum (f w) + f w (Fintype.card n) =
      ∑ k ∈ Ioc p (Fintype.card n), f w k := sum_Ioo_add_eq_sum_Ioc hp_lt
  rw [hcParameter, diagramWeight_apply]
  grind [h_parity w i]

end New.Exchange

end WeightsOfParameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.AuxiliaryPair
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Descent pairs: descent data for theta lifts to definite unitary groups

This file sets up the theta lift from U(W), with W of rank r, to the definite group U(V), with
V = `New.stdSpace` of rank n > r, and the descent from V to W. One structure, `New.DescentPair`,
holds the data: the places of the level, the space W, an embedding of the indices of its basis into
those of V, a numbering of its basis vectors, the numbers of columns k⁺ and k⁻, and a character of
U(1)(𝔸) with its weight and tame part. The level sits at two finite families of split places
(`New.LevelPlaces`): M, the chosen places `chosenPlace`, and Q, the places `twistPlace` of the
twist. The residue field at w is k_w = `New.ResField w`. The finite datum Ψ_bl ⊗ vac is a vector of
the Weil representation `New.pairWeil` on `Hom(W, V)`: the block datum Ψ_bl, a function of the
reductions of a matrix at M and Q, with the vacuum at the other finite places.

For a descent pair `O`, the character of the descent datum is `O.u1Char`, with weight `O.weight` and
tame part `O.tamePart`. The highest weight of the forms on V is `(O.columnCount, O.detExp)`, given
by numbers of columns. Vectors of the representation of this weight are written ξ, and forms on V
are written Ξ.

## Main definitions and results

* `New.DescentPair`: the data of a descent pair; `New.DescentPair.FormV`: its forms on V, with the
  action `New.DescentPair.formAction` of ∏_M GL_r and the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`.
* `New.DescentPair.fockPoly`, `New.DescentPair.blockDatum`, `New.DescentPair.conjKernel`,
  `New.DescentPair.normalizedDescent`: the Fock polynomial of a vector, the finite datum Ψ_bl ⊗ vac,
  the conjugate theta kernel as a linear form on weight vectors, and the normalized descent from
  forms on V to functions on U(W)(𝔸).
* `New.DescentPair.blockDatum_eq_sum_modDatum`: Ψ_bl ⊗ vac is the sum of the translates of Ψ¹ ⊗ vac,
  with Ψ¹ = `New.DescentPair.identityBlockIndicator`, by lifts (`New.LevelPlaces.twistResidueLift`)
  of the inverses of the elements of `∏ GL(k_w)` over `Q` (`New.LevelPlaces.TwistGL`).
* `New.DescentPair.paramV`, `New.DescentPair.isHCParam_paramV`: the doubled parameter `l'` of the
  weight of forms on `V`.
* `New.DescentPair.FitsParams`: the data of a descent pair `O` are those of a parameter `l` on `W`
  and `l'` on `V`.
* `New.DescentPair.FitsParams.exists_isJointHarmonic`, `New.DescentPair.FitsParams.isEdge`: then the
  polynomial of the highest vector is a product of joint harmonics (staircases of minors), so it is
  an edge from `l` to `l'`.
* `New.DescentPair.normalizedDescent_eq_smul_star_lift_swap`: the normalized descent
  `New.DescentPair.normalizedDescent`, defined by a class sum, is a multiple of the descent by the
  datum of the highest vector, the conjugate of the transposed lift (`New.Space.lift` from `V` to
  `W`) of the conjugate form.

Notions from other files:
* `New.levelOf w H`: the subgroup of K₀ = `New.stdLevel` of the elements whose reductions at the
  places `w i` form an element of H.
* `New.levelSpace π K χ`: the vectors on which each k in K acts through π by the scalar χ(k).
* `New.HasHeckePolynomial π hw p y`: y is spherical at the split place w, and the Hecke polynomial
  at T acts on it by p(T).
* `New.IsJointHarmonic`: a nonzero polynomial that is highest, of the lowest K-types, for the row
  and the column actions and harmonic in both directions.

## Relation to the literature

See `Lib.Adelic.Unitary.CongruenceLevels` for sources.
-/

noncomputable section

namespace New

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`New.rangeParabolic`).

* `New.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Rows _root_.Sum

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] (S : LevelPlaces E) (u : r ↪ n)

/-! ### Levels at the places of M and Q -/

-- Two spellings of one place are compared without unfolding its ring of integers.
attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

/-- Conjugation by `firstBlockHom S u s` does not change the components of `x` at the places of the
twist, indexed by `S.TwistIndex`. -/
lemma firstBlockHom_conj_apply_inr (s : S.ChosenGL r)
    (x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))) (i : S.TwistIndex) :
    ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inr i) = x (inr i) := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, firstBlockHom_apply_inr, inv_one, one_mul, mul_one]

/-- Conjugation by an element of the image of `New.firstBlockHom`, that is, by diag(s_w, 1) at the
places w of M (indexed by `S.ChosenIndex`) and 1 at those of Q (indexed by `S.TwistIndex`), maps
the level `New.descentResidueLevel` into itself. -/
lemma firstBlockHom_conj_mem_descentResidueLevel (s : S.ChosenGL r)
    {x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))}
    (hx : x ∈ descentResidueLevel S u) :
    (firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s ∈ descentResidueLevel S u := by
  obtain ⟨h_fix, h_parabolic⟩ := (mem_descentResidueLevel_iff S u).1 hx
  refine (mem_descentResidueLevel_iff S u).2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · -- With `d = diag(t, 1)` and `e` the inclusion matrix, `d * e = e * t`, so `x` fixes `d * e`.
    let t : GL r (ResField (S.placeAt (inl i))) := s i
    let d : GL n (ResField (S.placeAt (inl i))) := extendGL u t
    let e : Matrix n r (ResField (S.placeAt (inl i))) := inclMatrix _ u
    have h_block : d.val * e = e * t.val := extendGL_mul_inclMatrix u t
    have h_fix_block : (x (inl i)).val * (d.val * e) = d.val * e := by
      rw [h_block, ← Matrix.mul_assoc, h_fix i]
    have h_apply : ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inl i) =
        d⁻¹ * x (inl i) * d := rfl
    rw [h_apply, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_fix_block,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · simpa only [firstBlockHom_conj_apply_inr] using h_parabolic i

end

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [WeilData E]

/-! ### Descent pairs and their forms on V -/

namespace DescentPair

variable {E r n} (O : DescentPair E r n)

omit [WeilData E] in
/-- `O.residueLevelChar g` is the product over the places w = `O.placeAt (inr i)` of Q of
`O.tamePart⁻¹` at w, applied to the determinant of the block of the component of g at w on the basis
vectors indexed by `O.incl`. -/
lemma residueLevelChar_apply (g : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar g = ∏ i : O.TwistIndex,
      O.tamePart⁻¹ (O.placeAt (inr i)) ((g.val (Sum.inr i)).val.submatrix O.incl O.incl).det := rfl

omit [WeilData E] in
/-- The character `New.DescentPair.residueLevelChar` is invariant under conjugation by the image of
`New.firstBlockHom`, as it only reads the components at the places of Q. -/
lemma residueLevelChar_firstBlockHom_conj (s : O.ChosenGL r)
    (x : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar
        ⟨(firstBlockHom O.toLevelPlaces O.incl s)⁻¹ * x * firstBlockHom O.toLevelPlaces O.incl s,
          firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop⟩ =
      O.residueLevelChar x := by
  simp only [residueLevelChar_apply, firstBlockHom_conj_apply_inr]

/-- The character of `New.DescentPair.levelGroup` obtained by reduction modulo the places of M and Q
followed by `New.DescentPair.residueLevelChar`. -/
abbrev levelChar : levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) →* ℂ :=
  O.residueLevelChar.comp (levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))

/-- The representation of ∏_{w∈M} GL_r(k_w) on the vectors of π on which
`New.DescentPair.levelGroup` acts by `New.DescentPair.levelChar`. An element g acts by ∏_w ψ_w(det
g_w) times π of a lift of the family equal to diag(g_w, 1) at M and to 1 at Q. -/
def chosenGLRep {W : Type*} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (Gf E n) W) :
    Representation ℂ (O.ChosenGL r)
      (levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
        where
  toFun g := (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
    levelRep π O.residueLevelChar (firstBlockHom O.toLevelPlaces O.incl)
      (fun s x ↦ ⟨firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop,
        O.residueLevelChar_firstBlockHom_conj s x⟩) g
  map_one' := by simp
  map_mul' := by simp [← smul_mul_smul, Finset.prod_mul_distrib]

/-- The representation `New.DescentPair.chosenGLRep` on right translation of algebraic forms
(`New.algFormRep`): the action of ∏_M GL_r(k_w) on the forms on V. -/
def formAction : Representation ℂ (O.ChosenGL r) O.FormV :=
  O.chosenGLRep (algFormRep O.columnCount O.detExp)

/-! ### The theta kernel and the normalized descent -/

/-- The linear form ξ ↦ conj θ(ω_{ν_W,ν_V}(g, h)(v_{P_ξ̄} ⊗ Ψ_bl ⊗ vac)) for g in U(W)(𝔸) and finite
h in U(V). Here ν_W = `O.charW`, ν_V = `O.charV`, and v_{P_ξ} is the Fock vector of the polynomial
P_ξ. -/
def conjKernel (g : G E O.signs) (h : Gf E n) :
    (WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) →ₗ[ℂ] ℂ :=
  IsLinearMap.mk' (R := ℂ)
    (fun ξ ↦ conj (pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ξ)) (g, 1, h)))
    ⟨fun ξ η ↦ by simp [pairTheta], fun c ξ ↦ by simp [pairTheta]⟩

/-- The normalized descent, a linear map from forms Ξ on V to functions on U(W)(𝔸): θΞ(g) is the
class sum over h, for `New.DescentPair.levelGroup`, of `New.DescentPair.conjKernel` at g and h
applied to Ξ(h). -/
def normalizedDescent : O.FormV →ₗ[ℂ] G E O.signs → ℂ where
  toFun Ξ g := stdClassSum O.levelGroup fun h ↦ O.conjKernel g h (Ξ h)
  -- The double cosets are finite; `↓` turns each `∑ᶠ` into a sum before its summand is rewritten.
  map_add' Ξ Ξ' := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c Ξ := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.mul_sum]

/-! ### Hecke polynomials -/

/-- For split w with w, w̄ off M and Q, the operator H_w(X) = ∑_{i≤n} (−X)^i q^{i(i−1)/2} T_{w,i} on
the forms on V, with q the norm of w. -/
def heckePolyOnForms {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Module.End ℂ O.FormV :=
  (heckePolyOp (algFormRep O.columnCount O.detExp) hw X).restrict fun y hy ↦ by
    -- `y` is spherical at `w`, so each `T_{w,j}` keeps its level and character.
    have h_sph : y ∈ sphericalAt (algFormRep O.columnCount O.detExp) w :=
      LevelPlaces.LevelForm.mem_sphericalAt ⟨y, hy⟩ hS
    simp [heckePolyOp, heckePolyEval, sum_mem, Submodule.smul_mem,
      heckeSplit_mem_levelSpace hw _ h_sph levelOf_le_stdLevel hy]

/-- The difference of ranks t = n − r = dim V − dim W of the descent pair. -/
abbrev rankDiff (_ : DescentPair E r n) : ℕ := card n - card r

/-- The complex number q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}, with υ the character of the Weil data, q the
norm of w, ϖ_w the chosen uniformiser and r₋ the number of minus signs of W. -/
def liftHeckeRoot (w : FinPlace E) : ℂ := (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹

end DescentPair

end DescentPair

/-!
## The block datum as a sum of translates, and the action of the level on it

In this section `n` indexes the basis of `W` and `n'` that of `V`.

* `New.DescentPair.identityBlockIndicator`: the function Ψ¹, which is Ψ_bl with the character of the
  determinant at each place of `Q` replaced by the indicator of the identity block.
-/

section AuxDatumLaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces _root_.MulChar _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Rows _root_.GRHReadable.New.stdLevel

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] (S : LevelPlaces E) (O : DescentPair E n n')

/-- The product of the groups GL_n(k_w) over the places w of Q, where k_w is the residue field at
w. -/
abbrev LevelPlaces.TwistGL (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  ∀ i : S.TwistIndex, GL n (ResField (S.placeAt (Sum.inr i)))

/-- For A in the product of GL_n(k_w) over Q, the family of residue matrices that is 1 at the places
of M and the inverse of the component of A at each place of Q. -/
def LevelPlaces.twistResidue (A : TwistGL S n) :
    ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))
  | .inl _ => 1
  | .inr i => (A i)⁻¹

/-- For A in the product of GL_n(k_w) over Q, a chosen element of K₀ reducing to A⁻¹ at the
places in Q and to 1 at those in M. -/
def LevelPlaces.twistResidueLift (A : TwistGL S n) : stdLevel E n := liftResidue (S.twistResidue A)

variable [WeilData E]

open scoped _root_.Classical in
/-- The indicator Ψ¹ of the matrices `y` modulo `M Q` that reduce to the inclusion matrix of the
embedding of indices of the pair at the places of `M` and whose rows indexed by that embedding
reduce to the identity at the places of `Q`. -/
def DescentPair.identityBlockIndicator (y : Matrix n' n (O.levelModulus 1).ResidueRing) : ℂ :=
  let X (i : O.ChosenIndex ⊕ O.TwistIndex) :=
    Matrix.map y (levelResidueAt (S := O.toLevelPlaces) (c := 1) i)
  if (∀ i : O.ChosenIndex,
      X (Sum.inl i) = inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (Sum.inl i))) O.incl) ∧
    ∀ i : O.TwistIndex, (X (Sum.inr i)).submatrix O.incl id = 1 then 1 else 0

end AuxDatumLaw

end New

/-!
## The real datum and the normalized descent

This section starts from the real data of a descent pair `O : New.DescentPair` (a space `W` of rank
`r` with signs `O.signs`, and `V = I_n` definite of larger rank), whose Fock polynomials are
`New.DescentPair.fockPoly`.

Throughout, r₋ = `card {c // O.signs c = -1}` is the number of minus signs of `W`, k⁺ and k⁻ are
`O.colsPlus` and `O.colsMinus`, and P_ξ is `O.fockPoly ξ`.
-/

namespace New.DescentPair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.MvPolynomial _root_.GRHReadable.New.Exchange
open _root_.NumberField (InfinitePlace)

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-! ### The action of the real points of `U(V)` -/

/-- The substitution of Fock variables by which y in the compact group U(n)(ℝ) acts on the rows: the
variable (τ, i, a) goes to ∑_j (y_τ)_{j i} X(τ, j, a) if the column a has sign s(a) = 1, and to
∑_j (y_τ⁻¹)_{i j} X(τ, j, a) otherwise. -/
noncomputable def _root_.GRHReadable.New.fockRowSubst (s : r → ℤˣ) (y : GInf E (1 : n → ℤˣ)) :
    MvPolynomial (InfinitePlace E × n × r) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × n × r) ℂ :=
  aeval fun ((τ, i, a) : InfinitePlace E × n × r) ↦
    if s a = 1 then ∑ j : n, (y τ).val.val j i • X (τ, j, a)
    else ∑ j : n, (y τ)⁻¹.val.val i j • X (τ, j, a)

/-- Let the pair be U(diag s) and the compact group U(n)(ℝ), so that the Fock variables have the
signs s (`New.realSigns` of `New.homSigns s 1`). In its real Weil representation `New.realPairWeil`
with first weight the number of negative signs of s and any second weight γ', (1, y) acts on the
Fock vector of a polynomial P by the substitution `New.fockRowSubst s y`. -/
lemma _root_.GRHReadable.New.realPairWeil_one_polyVector (s : r → ℤˣ) (γ' : InfinitePlace E → ℤ)
    (y : GInf E (1 : n → ℤˣ)) (P : MvPolynomial (InfinitePlace E × n × r) ℂ) :
    realPairWeil (fun _ ↦ negCount s) γ' (1, y) (polyVector (realSigns E (homSigns s 1)) P) =
      polyVector (realSigns E (homSigns s 1)) (fockRowSubst s y P) := by
  -- The first weight makes the scalar of `realPairWeil_polyVector` trivial.
  simp [realPairWeil_polyVector, fockRowSubst, negCount, eq_comm (a := (1 : ℤˣ)),
    DiscreteSeries.principalMinor_of_forall_not, Matrix.one_apply]

omit [DecidableEq r] [CMType E] in
/-- Let F be a polynomial in an array of variables with rows (τ, i) and columns h ∈ ℕ. Then
`New.fockLetters s ord c F` replaces the variable (τ, i, h) by the sum of the X(τ, i, a) with
s a = c and ord a = h. On it the substitution `New.fockRowSubst s y` is the substitution
(`New.rowSubst`) of yᵀ in the variables of F if c = 1, and of y⁻¹ otherwise. -/
lemma _root_.GRHReadable.New.fockRowSubst_fockLetters (s : r → ℤˣ) (ord : r → ℕ) (y : GInf E (1 : n → ℤˣ))
    (c : ℤˣ) (F : MatrixPoly ((_ : InfinitePlace E) × n) ℂ) :
    fockRowSubst s y (fockLetters s ord c F) =
      fockLetters s ord c
        (rowSubst (fun τ : InfinitePlace E ↦ if c = 1 then (y τ).val.valᵀ else (y τ)⁻¹.val.val)
          F) := by
  -- Both sides are algebra maps in `F`. Compare the images of a variable after exchanging the sum
  -- over the columns `a` of sign `c` with the sum over the rows.
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun x ↦ ?_) F
  simp only [AlgHom.comp_apply, fockLetters, rowSubst, fockRowSubst, aeval_X, map_sum, map_smul,
    smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨rfl, -⟩ : s a = c ∧ ord a = x.2 := (mem_filter.1 ha).2
  split_ifs <;> rfl

open scoped _root_.Kronecker in
/-- Let O be a descent pair with signs `O.signs` and column numbers k⁺ = `O.colsPlus` and
k⁻ = `O.colsMinus`. Let y lie in `GInf E 1`, the compact group U(n)(ℝ). Let v be a tensor in
V_{k⁺} ⊗ V_{k⁻}, given by its coordinates at pairs of indices of the Weyl module bases
(`New.WeylIndex`). The substitution `New.fockRowSubst O.signs y` sends the Fock polynomial
`O.tensorPoly v` of v to the polynomial of (S_{k⁺}(y) ⊗ S_{k⁻}(y⁻ᵀ)) v. Here S_k is the Schur matrix
`New.schur k`, the action on the Weyl module V_k. -/
lemma fockRowSubst_tensorPoly (O : DescentPair E r n) (y : GInf E (1 : n → ℤˣ))
    (v : WeylIndex n O.colsPlus × WeylIndex n O.colsMinus → ℂ) :
    fockRowSubst O.signs y (O.tensorPoly v) =
      O.tensorPoly (schur O.colsPlus (fun τ : InfinitePlace E ↦ (y τ).val.val) ⊗ₖ
        schur O.colsMinus (fun τ : InfinitePlace E ↦ (y τ)⁻¹.val.valᵀ) *ᵥ v) := by
  -- Both sides are linear in `v`; on a basis tensor `O.tensorPoly` is a product of two
  -- polynomials, one in the letters of each sign.
  rw [pi_eq_sum_univ' v]
  simp [fockRowSubst_fockLetters, mulVec_sum, sum_prod_type, ← vec_single,
    single_eq_single_vecMulVec_single, letterPoly, -mulVec_single, mulVec_smul,
    kronecker_mulVec_vec, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- In the real Weil representation `realPairWeil` of the descent pair `O`, with weight
`negCount O.signs` at every place and any weight `γ'`, a real point `y` of U(V) sends the Fock
vector of the polynomial `O.fockPoly (star ξ)` to that of `O.fockPoly (star (ρ(y)ξ))`. Here
ρ = `New.conjWeylRep` is the action through the conjugate matrices, by which algebraic forms
transform, so that conj(ρ(y)ξ) is the image of conj(ξ) under y. -/
lemma realPairWeil_fockPoly (O : DescentPair E r n) {γ' : InfinitePlace E → ℤ} (y : GInf E 1)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    realPairWeil (s := O.signs) (s' := 1) (fun _ ↦ negCount O.signs) γ' (1, y)
        (O.fockPoly (star ξ)) =
      O.fockPoly (star (conjWeylRep O.columnCount O.detExp y ξ)) := by
  have h_conj : star (conjWeylRep O.columnCount O.detExp y ξ) =
      weylRep O.columnCount O.detExp (fun τ ↦ (y τ).val) *ᵥ star ξ := by
    change star (weylRep _ _ (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (y τ).val) *ᵥ ξ) = _
    simp [star_mulVec, weylRep_map, ← mulVec_transpose, conjTranspose_transpose, Function.comp_def]
  -- `MixedCartanEmbedding.intertwines` turns the action on `ξ` into a Kronecker product of two
  -- Schur matrices.
  rw [realPairWeil_one_polyVector, h_conj]
  simp only [fockPoly, LinearMap.comp_apply, mulVecLin_apply, fockRowSubst_tensorPoly,
    MixedCartanEmbedding.intertwines]
  rfl

/-! ### Joint harmonics and the edge -/

variable (O : DescentPair E r n) [WeilData E]

/-- Suppose W has positive rank (`Nonempty r`) and l fits the descent pair O (`O.FitsParams l`). Let
v⁺ = `New.highestVector` for l' = `O.paramV`, and let P_{v⁺} be its polynomial `O.fockPoly`. Then
the Fock vector of P_{v⁺} is an edge from `New.typeKernel l O.signs` to `New.typeKernel O.paramV 1`.
Here `New.typeKernel` is the product over the infinite places of the discrete series kernels, and an
edge (`New.IsEdge`) is a half edge in both directions between two such kernels. -/
lemma FitsParams.isEdge [Nonempty r] {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) :
    IsEdge
      (realPairWeil (fun _ ↦ negCount O.signs)
        fun w : InfinitePlace E ↦ (Fintype.card n / 2 : ℕ) + O.weight w)
      (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockPoly (highestVector O.columnCount O.paramV)) := by
  obtain ⟨⟨Φ, h_joint, h_prod⟩, -⟩ := h_fits.exists_isJointHarmonic
  have : Nonempty n := .map O.incl inferInstance
  simpa only [h_prod] using isEdge_of_isJointHarmonic h_joint

/-! ### The descent as the conjugate of a lift -/

/-- For a descent pair (W, V), x real in U(V) and k in the level of V, the Weil operator of (1, (x,
k)) of the theta kernel sends `O.fockDatum` at conj ξ to `O.levelChar k` times `O.fockDatum` at
conj(ρ(x)ξ), where ρ = `New.conjWeylRep`. -/
lemma omega_fockDatum_star (x : GInf E 1) (k : O.levelGroup) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω (1, x, k.val) (O.fockDatum (star ξ)) =
      O.levelChar k • O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ξ)) := by
  -- `x` acts on the Fock vector by `realPairWeil_fockPoly`, and `k` multiplies `O.blockDatum` by
  -- the character of the level (`omega_blockDatum_eq_smul` with trivial component in `U(W)`).
  let j := levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) k
  have h_reduce : stdLevel.reduceFamily O.placeAt ⟨k, levelOf_le_stdLevel k.prop⟩ =
      firstBlockHom O.toLevelPlaces O.incl (stdLevel.reduceFamily O.chosenPlace 1) * j.val := by
    rw [map_one, map_one, one_mul]
    rfl
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k.val) O.blockDatum.val =
      O.levelChar k • O.blockDatum.val := by
    simpa [j] using O.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.prop⟩ j h_reduce
  refine (pairWeil_integrated_all 1 1 x k.val _ O.blockDatum.val).trans ?_
  rw [realPairWeil_fockPoly, h_fin, map_smul]

end New.DescentPair

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.TestedForms
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Point forms, Hecke adjoints and false lifts on the definite space of a descent pair

This file studies algebraic forms on the definite space `V = I_n` of a descent pair `O`
(`New.DescentPair`). The pair gives a space `W` of rank `r`, an embedding `O.incl` of `r` into `n`,
and places indexed by `O.ChosenIndex` (the set M of chosen places) and `O.TwistIndex` (the set Q of
the twist). For each `σ ∈ Aut ℂ`, `New.LevelPlaces.LevelForm.innerAt σ` is `σ⁻¹` of the inner
product of the `σ`-conjugates of two forms. Point forms, supported on one class, have explicit inner
products and descents, and the Hecke polynomial `H_w(X)` at a split place has an explicit adjoint
for these pairings. Let `Z` (in use, the space of lifts) lie in the image of a central idempotent
`e₀` and be killed by `H_w(X_*)`, where `X_* = O.liftHeckeRoot w`. On forms orthogonal to the false
lifts, the orthogonal projection (for `σ = 1`) to `Z` does not increase the norm at any `σ`.

## Main definitions and results

* `New.Rows.IsPointLift`, `New.Rows.exists_isPointLift`, `New.Rows.pointLift`: an element `A` of the
  integral level with prescribed columns at `O.ChosenIndex` and rows at `O.TwistIndex`.
* `New.Rows.pointForm`: the point form at `h A`; `New.Rows.inner_pointForm` and
  `New.Rows.normalizedDescent_pointForm` compute its inner products and its descent
  `New.DescentPair.normalizedDescent`, whose finite datum is `New.Rows.pointFormDatum`.
* `New.LevelPlaces.LevelForm.innerAt_heckePolyOnForms` computes the adjoint of `H_w(X)` for the
  pairing `innerAt σ`.
* `New.DescentPair.falseLiftsAt`, `New.DescentPair.IsOrthogonalToFalseLifts`,
  `New.DescentPair.IsTestForm`: false lifts, the forms orthogonal to them, and the integral ones
  among these for a fixed `e₀` and `Z = ker O.normalizedDescent`.
* `New.Selmer.DenominatorLe`: a bound on the ℓ-adic denominator of the projection to a subspace Z.
* `New.DescentPair.normSqAt_starProjection_le`: on forms orthogonal to the false lifts the
  projection to Z does not increase the norm at σ.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of the index set r into the larger index set n, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on V = I_n with the weight, level and character of
  the pair; the level sits at two finite sets of split places, M and Q.
* `New.DescentPair.heckePolyOnForms`: the operator H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i} on
  forms, for a split place w that, with its conjugate, is off M and Q;
  `New.DescentPair.liftHeckeRoot` w is the value X_* at which it is taken.
* `New.DescentPair.normalizedDescent`: the descent, a linear map from forms Ξ on V to functions on
  U(W)(𝔸): its value at g is the class sum over h, for `New.DescentPair.levelGroup`, of
  `New.DescentPair.conjKernel` at g and h applied to Ξ(h). It is adjoint to the lift from W
  (`New.DescentPair.inner_thetaLift`).
* `New.LevelPlaces.placeAt`: the chosen places and the places of Q as one family, indexed by
  `O.ChosenIndex ⊕ O.TwistIndex`.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and `New.OneLift.LiftVolumeHeight` for related
work.
-/

/-!
## Point forms with prescribed finite datum: inner products and descent

Moving the point by an element `A` of the integral level changes the block datum `Ψ(T)` of the
descent to `Ψ(A⁻¹ T)`.
-/

/-! ## The adjoint of the Hecke polynomial at a split place -/

namespace New

/-!
## False lifts, denominators of lifts and the norm bound for projections

Orthogonal complements and projections refer to the inner product `innerAt 1`.
-/

namespace DescentPair

open _root_.LinearMap _root_.Complex _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.LinearMap.IsSymmetric _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V
through the representation `New.DescentPair.formAction`. -/
noncomputable abbrev groupAlgAction (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) : End ℂ O.FormV :=
  O.formAction.asAlgebraHom e₀

/-- The false lifts for a split place `w` off the level: the forms in the image of `e₀` that are
killed by the Hecke polynomial operator `H_w`, at the value `O.liftHeckeRoot w`, and lie in `Z`. In
use `Z` is the orthogonal complement of a space of lifts, or the kernel of the descent
`O.normalizedDescent`. -/
noncomputable abbrev falseLiftsAt {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) : Submodule ℂ O.FormV :=
  (O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker ⊓ Z

/-- The form `y` on `V` is orthogonal to the false lifts `O.falseLiftsAt hw hS e₀ Z` for every split
place `w` off the level. -/
def IsOrthogonalToFalseLifts (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (y : O.FormV) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    y ∈ (O.falseLiftsAt hw hS e₀ Z)ᗮ

open scoped _root_.Classical in
/-- The form Ξ is integral above l (at every embedding ℂ → ℂ_l, all values of Ξ have gauge at
most 1: `integralForms`) and orthogonal to the false lifts
(`New.DescentPair.IsOrthogonalToFalseLifts`) for e₀ and Z. Here e₀ is `tupleIdem` at X − 1, that is,
the tensor product over w ∈ M of the idempotents `labelIdem` of GL_r(k_w) attached to the polynomial
X − 1; for W of rank one it is the mean over ∏_{w ∈ M} GL_1(k_w). The space Z is the kernel of the
descent `O.normalizedDescent`, the adjoint of the lift from W. -/
def IsTestForm (l : ℕ) [Fact l.Prime] (Ξ : O.FormV) : Prop :=
  (∀ j : PadicPlace l, Ξ ∈ integralForms j) ∧
  O.IsOrthogonalToFalseLifts (tupleIdem r fun _ : O.ChosenIndex ↦ Polynomial.X - 1)
    O.normalizedDescent.ker Ξ

end DescentPair

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Existence
attribute [-instance] _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data`: admissible data exist at every large `x`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`exists_three_term_free`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.Behrend _root_.Real _root_.Filter _root_.NumberField _root_.ClassGroup _root_.NeZero _root_.GRHReadable.New.QuadField

/-! ### Admissible data -/

/-- The fields of the admissible data `D` are the given values, with `x₁ = ⌊exp W⌋`. The arguments
are those of `Parameters.IsAdmissibleData`. The heterogeneous equality `≍` is used where the type of
a field depends on `D.towerExp`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `x₁` is `⌊exp W⌋`. -/
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s
  /-- The set of `b`-places is `T`. -/
  bPlaces_heq : D.bPlaces ≍ T
  /-- The primes `p₀`, `p₁` are `g 0`, `g 1`. -/
  levelPrime_eq : D.levelPrime = g
  /-- The integer of `K` of norm `p₀ p₁` is `α`. -/
  piMBar_eq : D.piMBar = α
  /-- The level is `N`. -/
  N_eq : D.N = N
  /-- The integer of `E` whose product with its conjugate is the level is `β`. -/
  piN_heq : D.piN ≍ β

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weight bounds, the level N, and twists and m-fold twists for chains of lifts

The data `D` (`New.Data`) fix a CM field `E = D.E`, scales `x ≤ x₁ ≤ b`, a number `m` of lifts,
weights `κ` and `κ_j = D.liftWeight j` at the infinite places and a level `N`. The file bounds the
weight `κ` (`New.Data.weight`) and the numbers `κ_s` (`New.Data.shiftedWeight`,
`New.Data.liftWeight`). For a chain of lifts one takes powers `ϑ ^ j` of an m-fold twist `ϑ`, whose
powers of exponent `1, …, m` are all twists.

## Main definitions and results

* `New.Data.targetParameter`: the row parameter, a sequence of integers at each infinite place.
  `New.Data.targetParameter_eq` writes its later entries as `Δ / 2 - κ_j`.
* `New.Data.logLevelTarget`: the logarithm of the lower end of the range for the level, between
  `m log b` and `24 m log b`. `New.Data.log_N_mem_Icc_logLevelTarget` puts `log N` within `√(log b)`
  above it, so `log N` lies between `m log b` and `30 m log b`. `New.Data.N_modEq_one` gives `N ≡ 1`
  modulo `New.Data.cyclotomicConductor`.
* `New.Data.TameChar`, `New.Data.Twist`: characters of `U(1)(𝔸)` of weight `0` with tame part
  `tamePart` supported on a finite set `Q` of places; a twist has `tamePart w ≠ 1` on `Q`.
* `New.Data.untwistedLiftChar`, `New.Data.liftChar`: the characters `μ_j⁰` and `μ_j⁰ ϑ` of weight
  `-κ_j`.
* `New.Data.MFoldTwist`: twists whose powers of exponent `1, …, m` are twists
  (`New.Data.MFoldTwist.powTwist`).
* `New.Data.chainChar`: the character `μ_j⁰ ϑ ^ j` of lift `j` of a chain. It is given by
  `New.Data.liftChar` applied to `ϑ ^ j` and `j`.

Notions from other files:
* `New.Data.weight`: the weight `κ` of an infinite place of `E`. It is `b = a / x` at the
  `b`-places, which form a chosen finite set `D.bPlaces`, and `a / x₁` at the others; `a = x b`.
* `New.Data.shiftedWeight`, `New.Data.liftWeight`: `D.shiftedWeight i σ` is `κ_s = κ + (s + 1/2) Δ`
  at `s = i / 2`, and `D.liftWeight j σ` is `κ_j`; the gap is `Δ = D.gap = 2 * D.halfGap`.
* `New.Data.HasLogBound`: `D.HasLogBound u F l` is `|F| ≤ exp l` if `u` is true (`D.HasLogUpper`)
  and `exp l ≤ F` if `u` is false (`D.HasLogLower`).
* `New.AutChar`: the group of automorphic characters of `U(1)(𝔸)`.
* `New.AutChar.HasWeight`: `μ.HasWeight e ψ` says that the character `μ` has weight `e` and tame
  part `ψ`, that is, almost all residue characters `ψ_w` are trivial and
  `μ(u) = ∏_v u_v ^ e(v) * ∏_w ψ_w(u mod w)` whenever `u` has integral finite part.
-/

noncomputable section

/-! ## Bounds for the weights κ and κ_j -/

namespace New.Data

/-!
## The row parameter, the level N, twists and the characters of the lifts

`New.Data.le_of_hasLogBound` proves an inequality by comparing bounds `New.Data.HasLogBound`, so
sizes are recorded here as instances.
-/

section Level

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Parameters

variable {P : Parameters} (D : Data P)

/-! ### The size and the residue class of the level `N` -/

/-- The level `N` is `≡ 1` modulo `n = D.cyclotomicConductor = q₁ d`. Here `d` is the prime with
`K = ℚ(√-d)` and `q₁` is the order of the root of unity that generates `E` over `K`, so `E` lies in
`ℚ(ζ_n)`. -/
lemma N_modEq_one : D.N ≡ 1 [MOD D.cyclotomicConductor] :=
  D.N_modEq_one_q₂_sq.of_dvd ((q₁_mul_d_dvd_q₂ : D.cyclotomicConductor ∣ P.q₂ D.towerExp).pow
    two_ne_zero)

/-! ### Tame characters and twists -/

/-! ### The characters of the lifts -/

end Level

/-! ## Powers of tame characters and m-fold twists -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LabelsAndIndexTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good labels, index types of hermitian spaces, the group 𝖦 and idempotent e₀

This file introduces primitive polynomials and good tuples of labels at one prime. Then, for
admissible data D, it introduces the index types and signs for the bases of the hermitian spaces
X_j, Y_j and W_j.

## Main definitions and results

* `New.IsPrimitivePolynomial`: irreducible labels with a root of order |k|^r − 1. They are stable
  under scaling the roots by an M-th root of unity if M² ∣ |k| − 1
  (`New.IsPrimitivePolynomial.scaleRoots`). The product of their roots has order |k| − 1
  (`New.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq`).
* `New.goodTuples`: tuples of labels, each without roots among the M-th roots of unity of its base
  field, of which at least one is primitive.
* `New.Data.X`, `New.Data.RowIndex`, `New.Data.Y`: the basis indices of X_j (rank `New.Data.n`), of
  Y_0 (rank r, `New.Data.card_rowIndex`) and of Y_j (`New.Data.RowIndex` and j blocks of size
  `New.Data.t`).
* `New.Data.chosenGL`, `New.Data.e₀`: the product of the groups GL_r over the residue fields at the
  chosen places above p₀, p₁, and the good idempotent in its group algebra. The idempotent is the
  sum of the idempotents `New.tupleIdem` over `New.Data.goodTupleFamilies`.
* `New.Data.isCentralProj_e₀`: `e₀` is a central idempotent.
* `New.Data.hyperplaneSum_mul_e₀`: `e₀` kills pure tensors with a factor `New.hyperplaneSum χ l`,
  `l ≠ 0`, `χ ^ q₂ = 1`.

Notions from other files:
* `New.Data`: the data D, with m lifts, block size t and ranks k, n_j = k + j (t + 1) and
  r = k + m − 1; s is its parameter `D.towerExp`, and q₂ = q₂(s) the integer `New.Parameters.q₂`.
* `New.Data.ChosenPlace`: the chosen places above the level prime p_i (i = 0, 1), the finite places
  of E that divide both p_i and the conjugate `D.piM` of an integer of K of norm p₀p₁.
* `New.IsLabel`: a label of degree r is a monic squarefree polynomial c of degree r with c(0) ≠ 0.
* `New.tupleIdem`: the tensor product of the label idempotents e_c of a tuple of polynomials.
* `New.piTensorElem`: the pure tensor ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i].
-/

noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

/-!
## Basis indices and signs of the hermitian spaces, the group 𝖦 and the idempotent e₀
For admissible data D, the spaces X_j, Y_j and W_j (`New.Data.spaceY`, `New.Data.spaceW`; W_j has
rank r) are hermitian spaces whose bases are indexed by the types defined here.
-/

section IndexTypes

open _root_.Fintype

namespace New

variable {S T α : Type}

/-! ### A block followed by j equal blocks -/

variable [Fintype S] [Fintype T]

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### Index types -/

/-! ### Parameters and signs -/

/-- The sign `(-1) ^ (o + a + min (a - o) j)`, with the subtraction truncated at zero
(`New.Data.entrySign_eq_neg_one_pow`). In `New.Data.gridSigns` it is the sign, at the node `(i, j)`
with offset `o`, of the base index with number `n`, where `a = n + 1 - k` (truncated at zero) and
`k` is the rank `D.k`. The first branch, for `j = 0` and positive `o`, agrees with the formula. It
makes the signs for `o + 1` the negatives of those for `o` by definition, as the passage to the
opposite space in `New.Data.gridSpace` requires. -/
def entrySign : (o j a : ℕ) → ℤˣ
  | o + 1, 0, a => -entrySign o 0 a
  | o, j, a => (-1) ^ (o + a + min (a - o) j)

/-- Closed form of `entrySign`, the sign `±1` of a basis vector of the hermitian space at a node
`(i, j)` of a grid or triangle. Here `offset` is the offset of the node, `j` is its second
coordinate, and `excess = n + 1 - k` for the basis vector with number `n` and the rank `k = D.k`.
The sign is `(-1) ^ (offset + excess + min (excess - offset) j)`, with subtraction truncated at
zero. -/
lemma entrySign_eq_neg_one_pow (offset j excess : ℕ) :
    entrySign offset j excess = (-1) ^ (offset + excess + min (excess - offset) j) := by
  cases j with
  | succ j => cases offset <;> rfl
  | zero =>
    induction offset with
    | zero => rfl
    | succ offset ih =>
      calc entrySign (offset + 1) 0 excess = -entrySign offset 0 excess := rfl
        _ = (-1) ^ (offset + 1 + excess + min (excess - (offset + 1)) 0) := by
          simp [ih, add_right_comm offset 1, pow_succ]

/-! ### The finite group and the good idempotent -/

end Data

end New

end IndexTypes

/-! ## Centrality of e₀ and hyperplane sums -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Embedding _root_.Function.Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-- The level prime N is a uniformiser at each finite place w of E above it: its valuation in the
completion at w is exp(−1). -/
lemma v_N_eq_exp_neg_one (hN_mem : ↑D.N ∈ w.asIdeal) :
    Valued.v (D.N : LocField w) = WithZero.exp (-1) := by
  simpa [← v_algebraMap_eq_intValuation] using
    intValuation_natCast_eq_exp_neg_one hN_mem (not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one)

/-- The equation π π̄ = N for π = `D.piN`, with the cofactor `1` written out, as the lemmas on
primes `≡ 1` modulo `P.q₁ D.towerExp * P.d` take it. -/
lemma piN_mul_star_eq_N_mul_one : D.piN * star D.piN = D.N * (1 : ℕ) := by simp [D.piN_mul_star]

/-- The factor π = `D.piN` of the level N = π π̄ is a uniformiser at each finite place `w` that
divides it: if `D.piN ∈ w`, then `w.intValuation D.piN = exp (-1)`. -/
lemma intValuation_piN (hπ_mem : D.piN ∈ w.asIdeal) : w.intValuation D.piN = WithZero.exp (-1) := by
  -- `π * star π = N`, so `w` lies above `N`, and the cofactor of `N` is `1`.
  refine intValuation_eq_of_mul_star D.N_modEq_one ?_ D.piN_mul_star_eq_N_mul_one
    D.N.coprime_one_right hπ_mem
  simpa [D.piN_mul_star] using w.asIdeal.mul_mem_right (star D.piN) hπ_mem

/-! ### The principal level and the orders of stabilisers -/

/-! ### The residue characters, and size bounds -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Space _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.SemilocalField
open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

namespace IsSplitLevel

variable [h : IsSplitLevel P N]

include h

section

omit [WeilData E] [Fact N.Prime]

lemma natCast_level_mem : ∀ w ∈ P, ↑N ∈ w.1 := fun w hw ↦ (h.natCast_mem_iff w).2 (.inl hw)

end

end IsSplitLevel

end New

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

section ColumnDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-! ### The primes dividing `π` -/

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
def piNPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.mpr D.piN_ne_zero)).toFinset

lemma mem_piNPlaces : w ∈ D.piNPlaces ↔ D.piN ∈ w.asIdeal := by simp [piNPlaces]

/-- Of a place `w` above the prime `D.N` and its conjugate `star w`, exactly one lies in
`D.piNPlaces`, that is, divides the integer `D.piN` of E. -/
lemma star_mem_piNPlaces_iff (hN_mem : ↑D.N ∈ w.asIdeal) :
    star w ∈ D.piNPlaces ↔ w ∉ D.piNPlaces := by
  rw [mem_piNPlaces, mem_piNPlaces, mem_star_place]
  exact P.star_mem_iff_notMem D.N_modEq_one hN_mem D.piN_mul_star_eq_N_mul_one D.N.coprime_one_right

/-- The primes `D.piNPlaces` dividing `π = D.piN`, the integer of `E` with `π π̄ = N`, are split of
degree one above `N = D.N` (`IsSplitLevel`): none is conjugate to one of them, each has norm `N`,
and `N` is a uniformiser at each. -/
protected lemma isSplitLevel_piNPlaces : IsSplitLevel D.piNPlaces D.N := by
  -- As `π * star π = N` and `N` splits completely, a place above `N` has norm `N` and contains
  -- exactly one of `π` and `star π`.
  have N_mem {w : FinPlace D.E} (hw : w ∈ D.piNPlaces) : ↑D.N ∈ w.asIdeal := by
    simpa only [piN_mul_star] using w.asIdeal.mul_mem_right (star D.piN) (D.mem_piNPlaces.1 hw)
  refine
    { star_notMem := fun w hw h_star ↦ (D.star_mem_piNPlaces_iff (N_mem hw)).1 h_star hw
      q_eq := fun w hw ↦ P.q_eq_of_modEq_one D.N_modEq_one (N_mem hw)
      v_natCast := fun w hw ↦ v_N_eq_exp_neg_one (N_mem hw)
      natCast_mem_iff := fun w ↦ ⟨fun hw ↦ by simp [D.star_mem_piNPlaces_iff hw, em], ?_⟩ }
  exact fun h_or ↦ h_or.elim N_mem fun h_star ↦ by
    simpa only [mem_star_place, star_natCast] using N_mem h_star

/-! ### The level of stage `j` -/

/-! ### Source forms and smooth forms -/

/-- The space of smooth algebraic forms on X_j of weight (`D.columnCount`, `D.lastEntry j`): column
numbers and determinant exponents. -/
abbrev FormX : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.columnCount → ℂ) :=
  AlgForm (D.X j) D.columnCount (D.lastEntry j)

/-! ### Restriction of forms from `X_m` to `Y_m` -/

end New.Data

end ColumnDefs

end
end GRHReadable
end


