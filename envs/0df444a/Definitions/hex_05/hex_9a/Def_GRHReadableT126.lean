-- Prove2me | Definitions.hex_05.hex_9a.Def_GRHReadableT126
-- name    : GRHReadableT126
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:37:10.718735+00:00
-- url     : https://prove2.me/theorems/059ae677-424b-5f81-9cbd-df8a461ddd33
-- title:
--   Definitions bundle GRHReadableT126 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 197 declarations of that development: 57 definitions, 6 inductive types or structures, 20 instances and 114 theorems. The definitions and types are `GRHReadable.New.BlockIndex`, `GRHReadable.New.BlockIndex.equivSum`, `GRHReadable.New.BlockIndex.firstBlock`, `GRHReadable.New.CMLattice.LeastValLE`, `GRHReadable.New.CMLattice.jetRing`, `GRHReadable.New.CMLattice.maxDerivNorm`, `GRHReadable.New.CMLattice.scaledThetaProd`, `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.HasLogBound`, `GRHReadable.New.Data.HasLogLower`, `GRHReadable.New.Data.HasLogUpper`, `GRHReadable.New.Data.InitIndex`, `GRHReadable.New.Data.IsChosen`, `GRHReadable.New.Data.M`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.TameChar`, `GRHReadable.New.Data.TameChar.pow`, `GRHReadable.New.Data.X`, `GRHReadable.New.Data.a`, `GRHReadable.New.Data.aPlaces`, `GRHReadable.New.Data.chainChar`, `GRHReadable.New.Data.chiM`, `GRHReadable.New.Data.chiMLocal`, `GRHReadable.New.Data.chiMLocalRoot`, `GRHReadable.New.Data.chiZero`, `GRHReadable.New.Data.columnCount`, `GRHReadable.New.Data.firstRowExcess`, `GRHReadable.New.Data.gap`, `GRHReadable.New.Data.halfGap`, `GRHReadable.New.Data.homX`, `GRHReadable.New.Data.k`, `GRHReadable.New.Data.lastEntry`, `GRHReadable.New.Data.liftChar`, `GRHReadable.New.Data.liftTamePart`, `GRHReadable.New.Data.liftWeight`, `GRHReadable.New.Data.n`, `GRHReadable.New.Data.offWeight`, `GRHReadable.New.Data.piM`, `GRHReadable.New.Data.q₁` and 23 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.HeckeCharacter.SplittingCharacters`, `Lib.GaloisRep.Main.AllRanks`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Derivatives.Field.ChosenPlaces`, `New.Derivatives.FormalGroup.ThetaProducts`, `New.Derivatives.Sharpness.LeastValuation`, `New.Derivatives.Sharpness.OneCurve`, `New.Derivatives.Vacuum.IntegralVacuum`, `New.Derivatives.Vacuum.JetIntegrality`, `New.Derivatives.Vacuum.StandardDataProducts`, `New.Derivatives.Vacuum.TightFrames`, `New.Reduction.Data.AdmissibleData`, `New.Reduction.Data.LevelAndTwists`, `New.Reduction.Data.Magnitudes`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.LabelsAndIndexTypes`, `New.UpperBound.Objects.Weights`.
--
--   **Imports.** It imports the bundles `GRHReadableT107` and `GRHReadableT108` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT144`, `GRHReadableT145`, `GRHReadableT146`, `GRHReadableT147`, `GRHReadableT148`, `GRHReadableT149`, `GRHReadableT150`, `GRHReadableT154`, `GRHReadableT156`, `GRHReadableT157` and `GRHReadableT195`; the proofs of `GRHReadable.New.Filling.linkSecondMoment_isOpenElement_le` and `GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting characters

Here a pair of spaces is indexed by two characters `ν_S`, `ν_T` of `[U(1)]`; one can also use
splitting characters `χ_S`, `χ_T`. The two descriptions agree: `ν ↦ ν.spaceChar k`, the Hecke
character `y ↦ ν(y / ȳ) υ(y)⁻ᵏ` (with `υ` the splitting character from `WeilData`), is a bijection
onto the splitting characters of rank `k` (`HeckeChar.isSplitting_iff`). Here `divStar` is the map
`y ↦ y / ȳ` from the ideles onto the norm-one ideles `unitary (𝔸 E)`. The file also gives the rules
for products, inverses and hyperbolic planes, the character of `[U(1)]` that gives the power of `υ`
by minus the signature of a space, and the splitting characters of a pair with one character.

## Relation to the literature

Known result: splitting characters of a CM extension, described through Hilbert's Theorem 90.
Source: Harris–Kudla–Sweet (1996), §1.
-/

noncomputable section

namespace New

open _root_.GRHReadable.New.WeilData _root_.Fintype

variable {E : Type} [Field E] [CMType E]

variable [WeilData E]

namespace AutChar

variable {ν ν' : AutChar E} {χ : HeckeChar E} {k l : ℕ}

/-- Let `E` be a CM field with Weil data, whose splitting character is `υ`. For a character `ν` of
`[U(1)]` and a finite type `n`, let `rankTwist ν n = ν · υ^⌊card n / 2⌋` (with `υ` restricted to
norm-one ideles). Its space character at rank `card n`, the Hecke character
`x ↦ (rankTwist ν n)(x / x̄) · υ(x)^(-card n)`, equals `ν.baseChange` if `card n` is even and
`ν.baseChange * υ⁻¹` if `card n` is odd. -/
theorem spaceChar_rankTwist_eq_ite (ν : AutChar E) (n : Type*) [Fintype n] :
    (rankTwist ν n).spaceChar (card n) =
      if Even (card n) then ν.baseChange else ν.baseChange * υ⁻¹ := by
  -- `rankTwist` adds `card n / 2` hyperbolic planes to a space of rank `card n % 2`.
  have h_mod_two : (rankTwist ν n).spaceChar (card n) = ν.spaceChar (card n % 2) := by
    rw [rankTwist, ← spaceChar_add_two_mul (ν := ν), Nat.mod_add_div]
  split_ifs with hn
  · rw [h_mod_two, Nat.even_iff.mp hn, spaceChar, pow_zero, mul_one]
  · rw [h_mod_two, Nat.not_even_iff.mp hn, spaceChar, pow_one]

end AutChar

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.CharUnramifiedAt end GRHReadable.New.CharUnramifiedAt
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.GRHReadable.New.CharUnramifiedAt
open _root_.Finset hiding card
open _root_.GRHReadable.Finset

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

/-- A Hecke character unramified at w takes at x ∈ E_w^× the value χ(ϖ_w)^(ord_w x). -/
lemma CharUnramifiedAt.apply_locFullIdele {χ : HeckeChar E} (h : CharUnramifiedAt (finPart χ) w)
    (x : (LocField w)ˣ) :
    χ.val (locFullIdele w x) = χ.atUniformizer w ^ (-(v x.val).log) := by
  -- Both sides are values of the finite part of `χ` at ideles concentrated at `w`.
  have h_locIdele : unitsMapNonUnital (singleAdele w) x = locIdele w x := rfl
  simpa [HeckeChar.atUniformizer, HeckeChar.finPart, locFullIdele, h_locIdele]
    using congrArg Units.val (h.apply_locIdele_eq_zpow x)

/-- If the base change of a is unramified at the split place w, then a ∘ det is trivial on K_w. -/
lemma CharUnramifiedAt.det_maxCompactAt_eq_one (ha : CharUnramifiedAt a.baseChange.finPart w)
    (hw : w.IsSplit) {g : Gf E n} {s : n → ℤˣ} (hg : g ∈ maxCompactAt n w) :
    a.val (detFin s g) = 1 := by
  obtain ⟨hg_Kf, hg_supp⟩ : g ∈ stdLevel E n ∧ g ∈ Gf.supportedOn n {w} := Subgroup.mem_inf.mp hg
  ext
  rw [detFin_of_mem_supportedOn, detOn_eq_prod, prod_singleton,
    ← AutChar.baseChange_apply_coe_toFun,
    ha.apply_locFullIdele]
  · -- The determinant of `g` at `w` is a unit, as `g` lies in `stdLevel`.
    simp [mem_intGL_iff_det.mp (mem_stdLevel_iff.mp hg_Kf w)]
  · simp [hw]
  · simpa using hg_supp

/-! ### The Hecke polynomial of a character -/

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isotypic spaces of eigenforms and attached Galois representations in every positive rank

This file treats algebraic modular forms on a definite unitary group and their attached Galois
representations. The statement `New.GaloisRep.SphericalCompat` asserts the existence of an attached
Galois representation and local–global compatibility at a place where the form is spherical.

## Overview of this theory

Let `ℓ` be a prime and `ι : ℂ ≃ ℚ̄_ℓ` a fixed isomorphism. Let `E` be a CM field with `New.WeilData`
(auxiliary adelic data). Let `f` be an eigenform of weight `κ`, with Hecke polynomials `P w` at
finite places `w`, on the unitary group of the standard definite hermitian space of rank `n ≥ 1`. A
continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` with non-degenerate trace form is `New.GaloisRep.Attached` to
`P` if, for each `ε > 0`, `det (X - r s)` is coefficientwise within `ε` of `ι(P w)` for most
Frobenii `s` at places `w` (`New.mostFrobenii`).

* `New.GaloisRep.sphericalCompat_std`: such an `r` exists. If `f` has maximal level at `w`, every
  such `r` is unramified or crystalline above `w`, with the Hodge–Tate jumps of `κ`; for split `w`
  the Hecke polynomial kills geometric Frobenius. `New.GaloisRep.Attached.trace_eq`: `P` determines
  `tr r`.
* `New.GaloisRep.Attached.local_global_of_eigencharacter`: let `w` be split (`w̄ ≠ w`) and `A` a
  place above it. Let `f` be a pro-`p` Iwahori eigenvector (`p` below `w`) with character
  `ξ = (ξᵢ)`, where `‖ξᵢ(ϖ)‖` is non-increasing for the uniformiser `ϖ`. Then `r` is of finite type
  at `A` (`New.GaloisRep.IsFiniteTypeAt`) and has the jumps of `κ`. Also `∏ (X - ι ξᵢ(x))` kills, in
  the sense of `New.GaloisRep.PolyKillsAt`, each `s` in the decomposition group with `s⁻¹` the
  `q^k`-th power on the residue field (`q` the residue cardinality, `k ≥ 0`). Here `x ∈ E_wˣ` has
  order `k` and local Artin symbol the class of `s`.
* `New.GaloisRep.Attached.isLabelledAt`: the first two conclusions also hold if `f` has a
  `New.HasProductLabel` at `w`. Then a polynomial built from the values of the label's tame
  characters kills each element of inertia, in the same sense.

These replace base change to `GL_n` (Labesse), Galois representations with local–global
compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
correspondence. Local polynomials kill but need not be characteristic. No Weil–Deligne
representation is built.

Plan. `Lib.Shimura`: models of signature `(1, n - 1)`, the congruence relation and, for odd `n`,
eigenvalues of forms with a cuspidal type in cohomology. `Lib.Cohomology`: base change, fixed point
formula. `Lib.PadicComparison`: cohomology above `ℓ` is crystalline; Hodge classes give jumps.
`Main.SeedRepresentation` cuts it to rank `n` by `KillingPolynomials`. `Main.OddRank`: all forms by
`ℓ`-adic limits (`WeightCongruence`, `Pseudocharacter`, `Lib.PadicHodge.Limit`), then fields with
Weil data by `Main.QuadraticStep` and `BaseChange`. `Main.ThetaLift`, `Main.AllRanks`: two lifts to
rank `2n + 1`, then cancel characters. `LocalGlobal`: tame base change down to the spherical case.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_std`: `New.GaloisRep.SphericalCompat` holds in every positive rank
  n. The proof lifts the eigenform to the odd rank 2n + 1 along two different characters and cancels
  the n + 1 extra characters from each of the two representations.
* `New.Patching.eigenformsAt`: forms spherical at `w` with given eigenvalues (no condition if `w` is
  not split).
* `New.Patching.Isotypic`: the isotypic spaces, each the `liminf` of the `New.Patching.eigenformsAt`
  over the places. They are kept by operators supported at one place
  (`New.Patching.Isotypic.map_mem`).
* `New.Patching.Isotypic.iSupIndep_val`: the isotypic spaces are independent.
* `New.Patching.Isotypic.galRep`, `New.Patching.Isotypic.attached_galRep`: a chosen Galois
  representation of an isotypic space, attached to its Hecke polynomials when the space is nonzero
  (`New.Patching.Isotypic.exists_attached`, `New.Patching.Isotypic.attached_galRep_of_exists`).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E: ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in
  the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.AutChar.HasWeight μ e ψ`: the character μ of U(1)(𝔸) has weight e and tame part ψ, that is
  μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) when u has integral finite part. From it,
  `HasWeight.toAlgebraic k j` is the algebraic Hecke character μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}, and
  `New.heckeCoeff χ ∅ w` is the value of a Hecke character χ at the chosen uniformiser of w.
* `New.IsTraceNondeg r`: the trace form on the span of the image of r is non-degenerate.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for sources.
-/

noncomputable section

/-!
## Attached Galois representations in every positive rank

The local clauses are `New.GaloisRep.IsGoodAt` (unramified or crystalline),
`New.GaloisRep.HasJumpsAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills a
Weil element: `P(r s) = 0` if ℓ is a unit at `A`, else `P` kills the Weil pairs of `s` along each
local datum at `A`). `New.mostFrobenii` is the filter of most Frobenii of degree one; a
`FrobeniusDatum` `y` gives a place `y.place` and a Frobenius element `y.frob` at it, and
`mostFrobeniiAt E g` also lets `y.frob` tend to `g`.
-/

section SphericalAllRanks

open _root_.GRHReadable.New _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.Metric _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

/-- Let `E` be a CM field with Weil data, including a splitting character `υ`, and let `e` assign an
integer to each infinite place. Then there are two characters `μ 0`, `μ 1` of `U(1)(𝔸)` (norm-one
adeles, trivial on `E`) with trivial tame part and weights `c 0`, `c 1` such that: (a) `c i ≤ e` at
every infinite place; and (b) for all integers `k`, `j`, `j'` and every split finite place `w`, the
algebraic Hecke characters `toAlgebraic k j` from `μ 0` and `toAlgebraic k j'` from `μ 1` take
different values at the uniformiser of `w`. Here `toAlgebraic k j` from `μ` is
`x ↦ μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}`. -/
lemma New.AutChar.exists_pair_heckeCoeff_ne {E : Type} [Field E] [CMType E] [WeilData E]
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → AutChar E) (c : Fin 2 → InfinitePlace E → ℤ)
        (h : ∀ i : Fin 2, (μ i).HasWeight (c i) 1),
      -- (a)
      (∀ {i : Fin 2} (v : InfinitePlace E), c i v ≤ e v) ∧
      -- (b)
      ∀ {w : FinPlace E} {k j j' : ℤ}, w.IsSplit →
        heckeCoeff ((h 0).toAlgebraic k j).heckeChar ∅ w ≠
          heckeCoeff ((h 1).toAlgebraic k j').heckeChar ∅ w := by
  -- The weights are multiples of the number of roots of unity, so that the characters exist; they
  -- differ by this number at one infinite place.
  let c (i : Fin 2) (v : InfinitePlace E) : ℤ :=
    -torsionOrder E * ((-e v).toNat + (if v = Classical.ofNonempty then i.val else 0))
  -- An integral `u` with `u ū = 1` is a root of unity, so `u ^ torsionOrder E = 1`.
  have h_exists (i : Fin 2) : ∃ μ : AutChar E, μ.HasWeight (c i) fun _ : FinPlace E ↦ 1 := by
    refine exists_hasWeight_of_prod_eq_one (S := ∅) (fun _ _ ↦ rfl) fun u hu ↦ ?_
    have hu_root : (u : E) ^ torsionOrder E = 1 := by simp_all [pow_torsionOrder_eq_one]
    simp [c, _root_.zpow_mul, ← map_pow, hu_root]
  choose μ hμ using h_exists
  refine ⟨μ, c, hμ, fun {i} v ↦ ?_, fun {w k j j'} hw h_val ↦ ?_⟩
  · simp only [c]
    nlinarith [(-e v).self_le_toNat, torsionOrder_pos E]
  -- Comparing arguments in `h_val`, the quotient `μ 0 / μ 1` is trivial at `u = ϖ / star ϖ`.
  let u : unitary (𝔸 E) := divStar (locFullIdele w (uniformizer w))
  -- The value of the base change of `μ i` at `ϖ` is the value of `μ i` at `u`.
  have h_base (i : Fin 2) :
      (AutChar.baseChange (μ i)).val (finIdeleIncl (locIdele w (uniformizer w))) = (μ i).val u :=
    rfl
  have h_val_u : ((μ 0).val u : ℂ) = (μ 1).val u := by
    simpa [h_base, heckeCoeff, HasWeight.toAlgebraic, HeckeChar.finPart, abs_of_nonneg,
      Real.sqrt_eq_zero', Circle.norm_coe, zpow_ne_zero] using
      congrArg (fun a : ℂ ↦ a / ‖a‖) h_val
  have h_triv : (μ 0 * (μ 1)⁻¹).val u = 1 := mul_inv_eq_one.mpr (Circle.ext h_val_u)
  -- There are `n > 0` and `γ` with `u ^ n * γ` a unit at all finite places; the `n`-th power of the
  -- value at `u` is `∏ v, Φ v γ ^ (c 0 v - c 1 v)`, which is `Φ ofNonempty γ ^ torsionOrder E`.
  -- The archimedean part of `u` is `1 * star 1`.
  have hu_arch : u.val.1 = 1 := Unitary.coe_mul_star_self 1
  obtain ⟨n, hn_pos, γ, h_unit, h_pow⟩ : ∃ n > 0, ∃ γ : unitary E,
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v ((u.val.2 ^ n * ↑γ) v) = 1) ∧
      (μ 0 * (μ 1)⁻¹).val u ^ n = ∏ v : InfinitePlace E, Φ v (γ : E) ^ (c 0 + -c 1) v :=
    ((hμ 0).mul (hμ 1).inv).exists_pow_eq_prod u hu_arch
  have hγ : (γ : E) ^ torsionOrder E = 1 := by
    rw [h_triv] at h_pow
    exact (Φ Classical.ofNonempty).injective (by simpa [c, mul_add] using h_pow.symm)
  -- So `γ` is a unit at `w`, whereas `u` has the valuation of a uniformiser there, `w` being split.
  have hγ_val : w.valuation E (γ : E) = 1 := by
    simpa [NeZero.ne] using congrArg (w.valuation E) hγ
  simpa [u, coe_divStar, locFullIdele, hw, ← map_inv, hγ_val, hn_pos.ne'] using h_unit w

end SphericalAllRanks

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.TightFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Scale of theta Taylor series, tight frames, jet series along lines

Let `P` be parameters, `d = P.d` and `K = ℚ(i√d)`. The file fixes the scale at which Taylor series
of theta functions are taken, and it builds theta functions from tight frames. For a space `V` with
all signs `1` and `f` in `New.Space.finitePart`, the function `New.Space.entireTheta f` is entire on
`ℂ^(places × n)`. A tight frame of length `M` is a finite family of vectors `y` of the lattice `𝔞₀`,
counted with multiplicities, such that `∑ y, (y† z) y = M z` for all `z` in `ℂ^places`, where `y`
stands for the vector of its images `τ y` under the CM type and `y† z = ∑ τ, conj (τ y) * z τ`.

## Main definitions and results

* `New.Parameters.areaScale` is `√(2π / √d)`, and `New.Parameters.periodFactor` is `vacuumRoot`
  divided by the unit of `New.CMLattice.chowla_selberg`.
* `New.Parameters.jetScale`: the scale `periodFactor * areaScale / cmPeriod`.
* `New.Parameters.isTightFrame_pow`: the powers of a primitive `q₁`-th root of unity are a tight
  frame of length `q₁`.
* `New.Space.taylor_line_eq_subst_jetSeries`: the Taylor series of `z ↦ entireTheta f (a • z)` on
  the line spanned by a vector `v` is the restriction of `jetSeries V a f`.
* `New.Parameters.IsResolutionProduct`: the theta functions of the rational translates of a vector
  are products of translated entire functions of linear forms; `IsResolutionProduct.theta_translate`
  and `IsResolutionProduct.jetSeries_translate` give their theta values and Taylor series.
* `New.Parameters.exists_isResolutionProduct_of_isTightFrame`: a product of monomial sections,
  pulled back along a tight frame, is the theta function of a vector with integral values.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`. The CM field `E = P.E s` is generated over `K` by a primitive `q₁`-th root
  of unity `ζ`, `q₁ = P.q₁ s`, and `Φ τ : E →+* ℂ` is the embedding of its CM type at the infinite
  place `τ`.
* `New.finiteImage`: for a family `γ` in `E`, the finite adeles `α⁻¹ γ k`, with `α = P.α s` the
  idele of the fractional ideal `𝔞₀`; so `finiteImage id y ∈ Ô E` says that `y` lies in
  `𝔞₀ = E ∩ α Ô`.
* `New.PadicPlace`: a `p`-adic place of `ℂ`, that is, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`.
* `New.Space.entireTheta`: for `f` in the space `𝒮 V` of a hermitian space `V`, the function
  `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real vector `y` in Fock coordinates, with `θ` the theta
  functional `V.θ` and `ϱ` the Heisenberg representation `V.ϱ`.
* `finVec x`: the adelic vector with finite part `α x` and real part zero. So
  `V.ϱ (finVec (finiteImage γ)) f` is the translate of `f` by the finite image of `γ`.
* `New.CMLattice`: a lattice `C.Λ` in `ℂ`, stable under the integers of `K`, with a marked point of
  order two. Its hermitian form is `C.hermitianForm l z = (π / A) * conj l * z`, with `A = C.area`
  the area of a period parallelogram, and `C.twistedTranslate m l g` is the translate
  `z ↦ g (z + l)` times the Gaussian factor of the form `m • C.hermitianForm`. A section of degree
  `m` is multiplied by `C.multiplier l ^ m` under this translation for `l` in `C.Λ`, where
  `C.multiplier l` is a number of absolute value one.
* `pullForm φ B`: the pull-back `(u, v) ↦ B (φ u) (φ v)` of a form along a linear map `φ`.
* `New.Space.jetSeries`: the series whose coefficient of `z ^ k` is `a ^ |k| / k!` times the theta
  functional of `v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ k`.

## Relation to the literature

A product of monomial sections of a CM curve, pulled back along a tight frame at scale `a / δ̄`, for
an integer `δ` of `K` and a point `a` of the lattice of the curve, is the theta function of a vector
of the finite part, by Fourier inversion. The theta value and the jet series of each rational
translate are the products of those of the translated sections. The values of the vector are
products of torsion values of monomials, so they are integral at every `p`-adic place. Eutactic
stars (sets of vectors that form a tight frame), the isogeny formula for theta functions and
integrality via torsion values are known from the literature. Related work: Conway–Sloane,
Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic L-functions and theta
functions with CM, 2006; Mumford, On the equations defining abelian varieties I, 1966.
-/

noncomputable section

/-! ## The CM curve and the constants fixing the scale -/

section PeriodDefs

open _root_.Real _root_.NeZero

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

variable {P} in
/-- The lattice of the CM curve `cmCurve` is `Ω₀ 𝓞_K`, the multiple by `Ω₀` of the unit ideal of
`K = ℚ(i√d)`. -/
lemma latticeModule_cmCurve :
    P.cmCurve.latticeModule = QuadField.scaledIdeal P.d (P.cmPeriod, 1) :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose_spec

/-- The Chowla–Selberg formula for the conjugates of `cmCurve`: for every automorphism `σ` of `ℂ`
over `K`, the area of the lattice conjugate by `σ`, times `‖σ u‖²` for `u = chowlaSelbergUnit`, is
`π exp(c) 2π / √d`, where `c = chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`. -/
lemma area_mul_norm_chowlaSelbergUnit_sq (σ : Gal(ℂ/P.K)) :
    (P.cmCurve.galConjugate σ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2 =
      π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d) :=
  P.cmCurve.chowla_selberg.choose_spec.2 σ

/-- The quotient of `vacuumRoot` by `chowlaSelbergUnit`. Here `vacuumRoot` is `(chiFin α)⁻¹ ^ (1/f)`
with the principal branch of the complex power, `f` is the number of infinite places of `E`, and
`chiFin` is the character `x ↦ υ(x) |x| ^ (-1/2)` of the finite ideles, `υ` the splitting character
of the Weil data. The denominator is a unit at every `p`-adic place of `ℂ`, so the two numbers have
the same absolute value there. -/
def periodFactor : ℂ := P.vacuumRoot s / P.chowlaSelbergUnit

/-- The number `periodFactor * √(2π / √d) / Ω₀`. Taylor series of theta functions are taken at
multiples of this scale. -/
def jetScale : ℂ := P.periodFactor s * P.areaScale / P.cmPeriod

end New.Parameters

end PeriodDefs

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

section TightFrameExists

open _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.NumberField

namespace New

/-- Taking each vector of a tight frame `k` times as often multiplies its length by `k`. -/
lemma IsTightFrame.mul_left {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] {w : I → E}
    {m : I → ℕ} {M : ℕ} (h_frame : IsTightFrame w m M) (k : ℕ) :
    IsTightFrame w (fun i : I ↦ k * m i) (k * M) := by
  refine ⟨h_frame.finiteImage_mem, fun σ τ ↦ ?_⟩
  simp only [Nat.cast_mul, mul_assoc, ← mul_sum, h_frame.sum_mul_conj, mul_ite, mul_zero]

namespace Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The trace of `z` from `E` to `K`, as a complex number, is the sum of its images under the
embeddings of the CM type. -/
lemma coe_trace_eq_sum (z : P.E s) :
    Algebra.trace P.K (P.E s) z = ∑ τ : InfinitePlace (P.E s), Φ τ z := by
  -- Apply `Φ 1`, which fixes `K`, to the trace as a sum over the Galois group.
  rw [← P.phi_algebraMap s 1, trace_eq_sum_automorphisms, map_sum,
    ← (P.galOfPlace s).toEquiv.sum_comp]
  simp [← phi_mul]

/-- The finite image of `x` in `E` is the adele `α⁻¹ x`, with `α = P.α s` the idele of `𝔞₀`. -/
lemma finiteImage_id_eq_inv_alpha_mul (x : P.E s) :
    finiteImage id x = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x := rfl

/-- If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`,
then the trace of `z` from `E` to `K` is an integer of `K`. -/
lemma exists_coe_eq_trace_of_isIntegral {z : P.E s}
    (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    ∃ c : 𝓞 P.K, (c : P.K) = Algebra.trace P.K (P.E s) z := by
  obtain ⟨-, h_span, -⟩ := relDifferent_spec (isPrimitiveRoot_zetaInt (P := P) (s := s))
  have h_le : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ Ideal.span {P.relDifferentGen s} := h_span.ge
  have h_bot : Ideal.span {P.relDifferentGen s} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (mod_cast P.relDifferentGen_ne_zero s)
  have h_mem : z ∈ ((Ideal.span {P.relDifferentGen s} : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.mem_spanSingleton]
    exact ⟨⟨_, hz⟩, mul_inv_cancel_right₀ (P.relDifferentGen_ne_zero s) z⟩
  -- The trace maps the inverse different into `𝓞 K`.
  exact Submodule.mem_one.1
    ((differentialIdeal_le_iff (K := P.K) (L := P.E s) h_bot).1 h_le ⟨z, h_mem, rfl⟩)

/-- Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles
`finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E`
of integral adeles. Then the hermitian product `∑ τ, Φ τ x * conj (Φ τ y)` lies in `quadInt d`, the
ring of integers of `K` inside `ℂ`. -/
lemma sum_mul_conj_mem_quadInt {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s))
    (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y) ∈ quadInt P.d := by
  -- The number `x ȳ P'(ζ)` is integral: it is `α ᾱ P'(ζ)`, a unit at every finite place, times
  -- `α⁻¹ x` and the conjugate of `α⁻¹ y`.
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor : algebraMap (P.E s) (𝔸f (P.E s)) (x * star y * (P.relDifferentGen s).val) =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (finiteImage id x * star (finiteImage id y)) := by
    have h_one : (P.α s).val * (P.α s)⁻¹.val * (star (P.α s).val * star (P.α s)⁻¹.val) = 1 := by
      simp [← star_mul']
    have h_conj : star (algebraMap (P.E s) (𝔸f (P.E s)) y) =
        algebraMap (P.E s) (𝔸f (P.E s)) (star y) := by simp
    simp only [finiteImage_id_eq_inv_alpha_mul, map_mul, star_mul', h_conj]
    linear_combination -(algebraMap (P.E s) (𝔸f (P.E s)) x *
      algebraMap (P.E s) (𝔸f (P.E s)) (star y) * (P.relDifferentGen s).val) * h_one
  have h_int : IsIntegral ℤ (x * star y * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, h_factor]
    exact mul_mem h_gen (mul_mem hx (star_mem_Ô hy))
  obtain ⟨c, hc⟩ := exists_coe_eq_trace_of_isIntegral h_int
  exact ⟨c, show ((c : P.K) : ℂ) = _ by simp [hc, coe_trace_eq_sum]⟩

/-- The integers of `P.E s` have integral finite image: for `a` in the ring of integers `𝓞 (P.E s)`,
the finite adele `α⁻¹ a` (`finiteImage id a`) lies in `Ô (P.E s)`. -/
lemma finiteImage_coe_mem (a : 𝓞 (P.E s)) : finiteImage id (a : P.E s) ∈ Ô (P.E s) := by
  rw [finiteImage_id_eq_inv_alpha_mul]
  exact mul_mem inv_alpha_mem (algebraMap_mem_Ô.2 a.isIntegral_coe)

/-- Two embeddings `Φ σ`, `Φ τ` of the CM type that agree on a primitive `q₁`-th root of unity
belong to the same infinite place. -/
lemma eq_of_phi_eq_of_isPrimitiveRoot {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s))
    {σ τ : P.Φ s} (h_phi : Φ σ z = Φ τ z) : σ = τ := by
  -- Both embeddings are `K`-linear, and `z` generates `E` over `K`.
  let lift (v : P.Φ s) : P.E s →ₐ[P.K] ℂ := ⟨Φ v, P.phi_algebraMap s v⟩
  have h_lift : lift σ = lift τ := (hz.powerBasis P.K).algHom_ext h_phi
  exact Function.LeftInverse.injective mk_Φ (congrArg AlgHom.toRingHom h_lift)

/-- Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th
root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight
frame of length `q₁` with all multiplicities `1`. -/
lemma isTightFrame_pow {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s)) :
    IsTightFrame (fun i : Fin (P.q₁ s) ↦ z ^ i.val) 1 (P.q₁ s) := by
  refine ⟨fun i ↦ finiteImage_coe_mem (hz.toInteger ^ i.val), fun σ τ ↦ ?_⟩
  have h_prim (v : P.Φ s) : IsPrimitiveRoot (Φ v z) (P.q₁ s) := hz.map_of_injective (Φ v).injective
  have h_ne : Φ τ z ≠ 0 := (h_prim τ).ne_zero (NeZero.ne _)
  have h_conj : conj (Φ τ z) = (Φ τ z)⁻¹ :=
    (Complex.inv_eq_conj ((h_prim τ).norm'_eq_one (NeZero.ne _))).symm
  simp only [Pi.one_apply, Nat.cast_one, one_mul, map_pow, h_conj, ← mul_pow, ← sum_range]
  split_ifs with h_eq
  · simp [h_eq, h_ne]
  · have h_ne_one : Φ σ z * (Φ τ z)⁻¹ ≠ 1 := fun h_one ↦
      h_eq (eq_of_phi_eq_of_isPrimitiveRoot hz ((mul_inv_eq_one₀ h_ne).1 h_one))
    rw [geom_sum_eq h_ne_one]
    simp [mul_pow, (h_prim σ).pow_eq_one, (h_prim τ).pow_eq_one]

variable (P s) in
/-- The powers `ζ ^ i`, `0 ≤ i < q₁`, each taken `k` times, form a tight frame (`IsTightFrame`) with
frame bound `k * q₁`. -/
lemma isTightFrame_zeta_pow (k : ℕ) :
    IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) (fun _ : Fin (P.q₁ s) ↦ k)
      (k * P.q₁ s) := by
  simpa only [Pi.one_apply, mul_one] using (isTightFrame_pow isPrimitiveRoot_zeta).mul_left k

end Parameters

end New

end TightFrameExists

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

namespace New.Space

open _root_.MvPowerSeries _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock _root_.NormedSpace _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {V : Space E n 1}

open _root_.NumberField (InfinitePlace)

/-- Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space
`V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th
derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` is `∫ L w ^ k * g w`. Here `g w` is the Gaussian
`realVac w = exp (-|w|² / 2)` times the value of `f` at `realVec w`. The vector `realVec w` is the
adelic vector with finite part zero whose real part is `w` with its coordinates at `τ` multiplied by
`(2π Im τ(ȷ))^(-1/2)`, where `ȷ` is the element `j` of the Weil data. `normalizedVolume` is Lebesgue
measure divided by `π` to the number of coordinates. -/
lemma iteratedDeriv_integral_exp_mul_realVac (f : 𝒮 V) (L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ ∫ w : InfinitePlace E × n → ℂ,
        exp (t * L w) * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n)) 0 =
      ∫ w : InfinitePlace E × n → ℂ,
        L w ^ k * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n) := by
  -- Expand the exponential under the integral to get a power series in `t`.
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  let I (t : ℂ) : ℂ := ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n)
  have h_sum (t : ℂ) : HasSum (fun j : ℕ ↦
      ∫ w, (t * L w) ^ j / j.factorial * g w ∂normalizedVolume (InfinitePlace E × n)) (I t) := by
    -- Dominated convergence: the bounds sum to a multiple of `exp (‖t‖ * ‖L‖ * ‖w‖) * ‖realVac w‖`.
    refine hasSum_integral_of_dominated_convergence
      (fun j w ↦ (‖t‖ * (‖L‖ * ‖w‖)) ^ j / j.factorial * (‖realVac w‖ * (‖V.θ‖ * ‖f‖)))
      (by fun_prop [realVac]) (fun j ↦ .of_forall fun w ↦ ?_) ?_ ?_
      (.of_forall fun w ↦ (expSeries_div_hasSum_exp (t * L w)).mul_right (g w))
    · simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      grw [L.le_opNorm w, norm_apply_le]
    · simp [Summable.mul_right, expSeries_div_summable]
    · simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ, mul_assoc] using
        (integrable_exp_mul_realVac (‖t‖ * ‖L‖)).mul_const (‖V.θ‖ * ‖f‖)
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt I (.ofScalars ℂ fun j : ℕ ↦
      (∫ w, L w ^ j * g w ∂normalizedVolume (InfinitePlace E × n)) / j.factorial) 0 :=
    hasFPowerSeriesAt_iff.2 <| .of_forall fun t ↦ by
      simpa [integral_const_mul, mul_pow, mul_assoc, div_eq_inv_mul, mul_left_comm] using h_sum t
  change iteratedDeriv k I 0 = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n)
  simpa [iteratedDeriv, mul_div_cancel₀, k.factorial_ne_zero] using (hr.factorial_smul 1 k).symm

variable {f : 𝒮 V}

/-- Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of
the translates of the vacuum under the finite Heisenberg operators. Then the Taylor series at `0` of
`t ↦ entireTheta f (a • t • v)` is obtained by substituting `v p * X` for the variable with index
`p` in `V.jetSeries a f`. Here `entireTheta f` is the function `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real
vector `y`, where `ϱ(y) f` is the translate of `f` by `y` and `θ = V.θ` is the theta functional, a
linear form on `𝒮 V`. `V.jetSeries a f` is the series whose coefficient of `z ^ k` is `a ^ |k| / k!`
times the value of `θ` at `f` tensored at the real places with the polynomial `z ^ k`, seen as a
vector of the Fock model (the Fock vector of `z ^ k`). Here `|k| = ∑ p, k p` and
`k! = ∏ p, (k p)!`. -/
lemma taylor_line_eq_subst_jetSeries (hf : f ∈ V.finitePart) (a : ℂ)
    (v : InfinitePlace E × n → ℂ) :
    taylorAtZero (fun t : ℂ ↦ entireTheta f (a • t • v)) =
      (V.jetSeries a f).subst fun p : InfinitePlace E × n ↦ linearSeries fun _ : Unit ↦ v p := by
  -- On the line, `entireTheta f` is `t ↦ ∫ exp (t * L w) * g w` for a conjugate-linear form `L`.
  -- Its derivatives at `0` are `∫ L w ^ k * g w`, and these are jets of `V.jetSeries a f`.
  ext k
  let L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ := a • ∑ p, innerSLFlip ℂ (v p) ∘SL .proj p
  have hL (w : InfinitePlace E × n → ℂ) : L w = a * ∑ p, v p * star (w p) := by
    simp [L]
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  have h_line (t : ℂ) : entireTheta f (a • t • v) =
      ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n) := by
    rw [entireTheta_eq_integral rfl (projReal_eq_self_of_mem_finitePart hf)]
    simp [hL, g, mul_sum, mul_assoc, mul_left_comm, Complex.exp_eq_exp_ℂ]
  let T : PowerSeries ℂ := (V.jetSeries a f).subst fun p ↦ linearSeries fun _ ↦ v p
  have h_jet : k.factorial * PowerSeries.coeff k T =
      ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := calc
    _ = jet ℂ (.X () ^ k) T := by
      simp [MvPolynomial.X_pow_eq_monomial, jet_monomial, PowerSeries.coeff]
    _ = jet ℂ ((∑ p, v p • .X p) ^ k) (V.jetSeries a f) :=
      (jet_subst_linearSeries (.replicateCol Unit v) _ _).trans (by simp [linSubst])
    _ = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := by
      -- The jet along a polynomial `Q` is `∫ Q (a • conj w) * g w`.
      rw [jet_jetSeries_eq_theta, theta_integrated]
      simp [hL, g, holomorphicCoord_eq, mul_sum, mul_assoc, mul_left_comm]
  rw [taylorAtZero, PowerSeries.coeff_mk, funext h_line, iteratedDeriv_integral_exp_mul_realVac,
    ← h_jet, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- The Taylor series at `0` of a finite product of entire functions `x ↦ G i (c i * x)` is the
product of the Taylor series of the `G i`, with `c i • X` substituted for the variable. -/
lemma _root_.GRHReadable.New.taylorAtZero_prod_comp_mul {I : Type*} {G : I → ℂ → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i)) (c : I → ℂ) (t : Finset I) :
    taylorAtZero (fun x : ℂ ↦ ∏ i ∈ t, G i (c i * x)) =
      ∏ i ∈ t, (taylorAtZero (G i)).subst (c i • (PowerSeries.X : PowerSeries ℂ)) := by
  induction t using cons_induction with
  | empty => simp
  | cons j t hj ih =>
    simp (disch := fun_prop) [ih, taylorAtZero_comp_mul, PowerSeries.rescale_eq_subst]

/-- Two power series over `ℂ` in finitely many variables are equal if their restrictions
`rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. -/
lemma _root_.GRHReadable.New.mvPowerSeries_eq_of_forall_line {σ : Type*} [Fintype σ] {S T : MvPowerSeries σ ℂ}
    (h_line : ∀ v : σ → ℂ, rename (fun _ : σ ↦ ()) (rescale v S) =
      rename (fun _ : σ ↦ ()) (rescale v T)) : S = T := by
  -- The homogeneous component of degree `|α|`, evaluated at `v`, is a coefficient of the
  -- restriction to the line; a polynomial over `ℂ` is determined by its values.
  classical
  ext α
  let deg : (σ →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- The exponents of the same total degree as `α`.
  let A : Finset (σ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (v : σ → ℂ) (U : MvPowerSeries σ ℂ) : (U.truncFinset ℂ A).eval v =
      (rename (fun _ : σ ↦ ()) (rescale v U)).coeff (deg α) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have h_trunc : S.truncFinset ℂ A = T.truncFinset ℂ A :=
    MvPolynomial.funext fun v ↦ by rw [h_eval, h_eval, h_line]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, h_trunc]

lemma entireTheta_zero {ε : n → ℤˣ} {V : Space E n ε} (f : 𝒮 V) : entireTheta f 0 = V.θ f := by
  simp [entireTheta, realVac]

/-- Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. Let `f` lie
in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators.
Suppose that `entireTheta f (c • z) = ∏ i, G i (μ i ⬝ᵥ z)` for all `z`, with every `G i` entire.
Then `V.jetSeries c f` is the product of the Taylor series of the `G i`, evaluated at the linear
forms `linearSeries (μ i) = ∑ p, μ i p * X p`. -/
lemma jetSeries_eq_prod_of_entireTheta_smul (hf : f ∈ V.finitePart) {I : Type*} [Fintype I]
    {G : I → ℂ → ℂ} {c : ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ, entireTheta f (c • z) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.jetSeries c f = ∏ i : I, (taylorAtZero (G i)).subst (linearSeries (μ i)) := by
  -- Two series agree if their restrictions to all lines through `0` agree. On the line spanned
  -- by `v` both sides are the Taylor series of `x ↦ ∏ i, G i (μ i ⬝ᵥ v * x)`.
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (rename fun _ ↦ ()).toRingHom.comp (rescale v)
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
      subst_smul, subst_X, hasSubst_of_constantCoeff_zero]
  -- Restricting to the line turns the linear form `μ i` into `(μ i ⬝ᵥ v) • X`.
  have h_factor (i : I) : line ((taylorAtZero (G i)).subst (linearSeries (μ i))) =
      (taylorAtZero (G i)).subst ((μ i ⬝ᵥ v) • (PowerSeries.X : PowerSeries ℂ)) := by
    have h_form : line (linearSeries (μ i)) = (μ i ⬝ᵥ v) • PowerSeries.X := by
      simp [line, linearSeries, rescale_eq_subst, ← coe_substAlgHom,
        hasSubst_of_constantCoeff_zero, smul_smul, ← sum_smul, dotProduct, PowerSeries.X]
    rw [← h_form, h_line, h_line]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp [linearSeries]))
      (hasSubst_of_constantCoeff_zero (by simp [PowerSeries.X])) _
  calc line (V.jetSeries c f)
    _ = taylorAtZero fun t : ℂ ↦ entireTheta f (c • t • v) := by
      simp [taylor_line_eq_subst_jetSeries hf, h_line, linearSeries, PowerSeries.X]
    _ = taylorAtZero fun x : ℂ ↦ ∏ i, G i (μ i ⬝ᵥ v * x) := by
      simp only [h_prod, dotProduct_smul, smul_eq_mul, mul_comm]
    _ = line (∏ i, (taylorAtZero (G i)).subst (linearSeries (μ i))) := by
      rw [taylorAtZero_prod_comp_mul hG, map_prod]
      simp only [h_factor]

end New.Space

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

namespace New.Parameters

open _root_.NumberField _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.New.CMLattice _root_.ComplexConjugate _root_.Fintype _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.QuadField _root_.GRHReadable.New.WeilData _root_.Pointwise

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The period `cmPeriod` lies in the lattice `cmPeriod 𝓞_K` of the curve `cmCurve`. -/
lemma cmPeriod_mem_cmCurve_lattice : (P.cmPeriod : ℂ) ∈ P.cmCurve.Λ :=
  latticeModule_cmCurve.ge (mem_scaledIdeal.2 ⟨1, by simp⟩)

/-- The values of the character `selfDualAddChar` of the finite adeles have finite order, so their
images under a multiplicative map `ι` to a normed field have norm one. -/
@[simp] lemma norm_map_selfDualAddChar {F R : Type*} [NormedField R] [FunLike F ℂ R]
    [MonoidHomClass F ℂ R] (ι : F) (z : 𝔸f (P.E s)) : ‖ι (selfDualAddChar (P.E s) z)‖ = 1 :=
  ((ι : ℂ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

section FrameProduct

variable {V : Space (P.E s) n ε} {I : Type}

/-- The point `-b ⟨γ k, w j⟩` of `ℂ` for `i = (j, k)`, where
`⟨x, y⟩ = ∑ τ, Φ τ x * conj (Φ τ y)` is the sum over the CM type. -/
def resolutionShift (b : ℂ) (w : I → P.E s) (γ : n → P.E s) (i : I × n) : ℂ :=
  b * -∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))

/-- The coefficients of the linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for
`i = (j, k)`. -/
def resolutionFormCoeff (a : ℂ) (w : I → P.E s) (i : I × n) (y : InfinitePlace (P.E s) × n) : ℂ :=
  if y.2 = i.2 then a * conj (Φ y.1 (w i.1)) else 0

/-- The linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for `i = (j, k)`. -/
def resolutionLinearForm (a : ℂ) (w : I → P.E s) (i : I × n) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
  ∑ τ : InfinitePlace (P.E s), (a * conj (Φ τ (w i.1))) • .proj (τ, i.2)

lemma resolutionLinearForm_apply_eq_dotProduct (a : ℂ) (w : I → P.E s) (i : I × n)
    (z : InfinitePlace (P.E s) × n → ℂ) :
      resolutionLinearForm a w i z = resolutionFormCoeff a w i ⬝ᵥ z := by
  simp [resolutionLinearForm, resolutionFormCoeff, dotProduct, sum_prod_type]

/-- For `i = (j, k)` the linear form `resolutionLinearForm a w i` is
`z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)`. The vector `realImage γ` is the image of `γ` at the
infinite places in Fock coordinates; its entry at `(τ, k)` is `P.areaScale * Φ τ (γ k)`, with
`P.areaScale = √(2π / √d)`. At this vector the form with `a = b / P.areaScale` takes the value
`b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`. -/
lemma resolutionLinearForm_realImage {P : Parameters} {s : ℕ} {n I : Type} (b : ℂ) (w : I → P.E s)
    (γ : n → P.E s) (i : I × n) :
    resolutionLinearForm (b / P.areaScale) w i (realImage γ) =
      b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
  have h_coord (τ : InfinitePlace (P.E s)) : realImage γ (τ, i.2) = P.areaScale * Φ τ (γ i.2) := by
    simp [realImage_apply, val_scaleIdele_fst, Real.sqrt_div_self, areaScale, j, field]
  simp only [resolutionLinearForm, _root_.sum_apply, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [h_coord, field]

/-- Let `x`, `y` in `P.E s` have integral finite images `α⁻¹ x`, `α⁻¹ y` (`finiteImage id`). Then
multiplying `a ∈ C.Λ` by `x† y = ∑ τ, Φ τ y * conj (Φ τ x)` gives an element of the CM lattice
`C.Λ`. -/
lemma mul_sum_mul_conj_mem_lattice {C : CMLattice P.d} {a : ℂ} {x y : P.E s} (ha : a ∈ C.Λ)
    (hy : finiteImage id y ∈ Ô (P.E s)) (hx : finiteImage id x ∈ Ô (P.E s)) :
    a * ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ x) ∈ C.Λ := by
  rw [mul_comm]
  exact C.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hy hx) ha

/-- `F` is the product of the functions `f i` along the vectors `w` at scale `b`: for a rational
vector `γ`, the theta function of `V.ϱ (finVec (finiteImage γ)) F`, the translate of `F` by the
finite image of `γ`, is the product of the twisted translates of the `f i`, each evaluated at a
linear form. The factor `i = (j, k)` is translated by `resolutionShift b w γ i` in degree `m j`:
`C.twistedTranslate m l g` is `z ↦ g (z + l)` times a Gaussian factor. -/
structure IsResolutionProduct [Fintype I] (V : Space (P.E s) n ε) (C : CMLattice P.d) (b : ℂ)
    (w : I → P.E s) (m : I → ℕ) (f : I × n → ℂ → ℂ) (F : 𝒮 V) : Prop where
  /-- `F` lies in the finite part of `V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The factors are entire. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The product formula; `P.areaScale = √(2π / √d)`. -/
  entireTheta_translate (γ : n → P.E s) (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
        (resolutionLinearForm (b / P.areaScale) w i z)

variable [Fintype I]

/-- The theta value of the translate of a resolution product `F` by the finite image of a rational
vector `γ` is the product of the values at `0` of the translated factors. -/
lemma IsResolutionProduct.theta_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ}
    {f : I × n → ℂ → ℂ} {F : 𝒮 V} (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) :
    V.θ (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i) 0 := by
  simpa only [entireTheta_zero, map_zero] using hF.entireTheta_translate γ 0

/-- Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of
`K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`,
the function `entireTheta F'` of the translate `F' = V.ϱ (finVec (finiteImage γ)) F` is the product
over `i = (j, k)` of the functions `C.twistedTranslate (m j) l (f i)`, with
`l = -b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`, each at the linear form `z ↦ b / P.areaScale * ∑ τ,
conj (Φ τ (w j)) * z (τ, k)`. Here `C.twistedTranslate n l g` is `z ↦ exp (-n * π * (z * conj
l + |l|² / 2) / C.area) * g (z + l)`. Then `V.jetSeries c F'`, the Taylor series at `0` of
`z ↦ entireTheta F' (c • z)`, is the product of the Taylor series of these translated functions,
each evaluated at the linear form `b / P.areaScale * c * ∑ τ, conj (Φ τ (w j)) * X (τ, k)`. -/
lemma IsResolutionProduct.jetSeries_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {f : I × n → ℂ → ℂ} {F : 𝒮 V} [hV : V.IsStd]
    (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i))).subst
        (linearSeries (resolutionFormCoeff (b / P.areaScale * c) w i)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_prod (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F) (c • z) =
        ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
          (resolutionFormCoeff (b / P.areaScale * c) w i ⬝ᵥ z) := by
    simp [hF.entireTheta_translate, resolutionLinearForm_apply_eq_dotProduct, resolutionFormCoeff,
      dotProduct, mul_sum, mul_assoc, mul_left_comm]
  have hf : ∀ i : I × n, Differentiable ℂ (f i) := hF.differentiable
  exact jetSeries_eq_prod_of_entireTheta_smul (rho_finVec_mem_finitePart _ hF.mem_finitePart)
    (fun i ↦ by fun_prop) h_prod

/-- Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. Let each
finite adele `finiteImage w j = α⁻¹ w j`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles
of `E = P.E s`; that is, `w j` lies in `𝔞₀ = E ∩ α Ô`. Suppose that `F` is the resolution product of
the monomial sections `θ ^ r * (σ ^ 2) ^ t * G ^ u` of `C` with exponents `x i = (r, t, u)`, of
degree `r + 2 t + 3 u = m i.1`: the theta function of each rational translate of `F` is the product
of twisted translates of these sections, evaluated at linear forms. Here `θ` is the theta function
and `σ` the sigma function of `C`, and `G = translatedYThetaCube` is the entire function that equals
`C.translatedY * θ ^ 3` away from the poles of `C.translatedY`. Then the value of `F` at `finVec y`,
the adelic vector with finite part `α y` and real part zero, is integral at the `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]`. -/
lemma IsResolutionProduct.norm_iota_apply_le_one {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {F : 𝒮 V} {x : I × n → ℕ × ℕ × ℕ} {δ : 𝓞 P.K} {N : ℕ}
    (hF : IsResolutionProduct V C b w m (fun i : I × n ↦ C.monomialSection (x i)) F) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : ∀ j : I, finiteImage w j ∈ Ô (P.E s))
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1) (hbδ_mem : b * conj (δ : ℂ) ∈ C.Λ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec y))‖ ≤ 1 := by
  -- The value of `F` at `y` is the theta value of a translate, and `y` acts on `F` as the finite
  -- image of some rational `γ` does.
  obtain ⟨γ, -, hγ : V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec y) F⟩ :=
    exists_finiteImage_approx hF.mem_finitePart y
  have h_value : F (finVec y) = ∏ i : I × n,
      C.twistedTranslate (m i.1) (resolutionShift b w γ i) (C.monomialSection (x i)) 0 := by
    rw [← theta_rho, ← hγ, hF.theta_translate γ]
  rw [h_value, map_prod, norm_prod]
  refine Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  -- The shift is a torsion point: `L * finiteImage γ` is integral for some `L ≠ 0`, so `N * L`
  -- times the shift is a period.
  obtain ⟨L, hL, hLγ⟩ : ∃ L : ℕ, L ≠ 0 ∧ ∀ k : n, L * finiteImage γ k ∈ Ô (P.E s) :=
    exists_forall_mul_mem_Ô (finiteImage γ)
  have h_integral : finiteImage id (L * γ i.2) ∈ Ô (P.E s) := by
    simpa [finiteImage, mul_left_comm] using hLγ i.2
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (L * γ i.2) * conj (Φ τ (w i.1))
  have h_period : b * conj (δ : ℂ) * t ∈ C.Λ :=
    mul_sum_mul_conj_mem_lattice hbδ_mem h_integral (hw i.1)
  have h_torsion : (N * L : ℕ) * resolutionShift b w γ i ∈ C.Λ := by
    rw [show (N * L : ℕ) * resolutionShift b w γ i = δ * -(b * conj (δ : ℂ) * t) by
      simp [t, resolutionShift, ← hN, mul_assoc, mul_left_comm b, ← mul_sum]]
    exact C.mul_mem_of_quadInt ⟨δ, rfl⟩ (neg_mem h_period)
  rw [← hx]
  exact C.hasIntegralValues_monomialSection (x i) _ ⟨N * L, mul_ne_zero hN_ne hL, h_torsion⟩

variable {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ} {f : I × n → ℂ → ℂ}

omit [DecidableEq n] in
/-- Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral,
where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w
j)) = M δ_{σ τ}`, where `Φ` is the CM type. Let the area `C.area` of a period parallelogram of `C`
be `|b|² M √d / 2`, with `d = P.d`. The forms `m j • C.hermitianForm`, where
`C.hermitianForm l z = (π / C.area) * conj l * z`, pulled back (`pullForm`) along the linear forms
of the frame at scale `b / P.areaScale`, sum to the standard hermitian form. -/
lemma sum_pullForm_resolutionLinearForm_apply {M : ℕ} (hw : IsTightFrame w m M)
    (h_area : C.area = ‖b‖ ^ 2 * M * √P.d / 2) (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u
      v =
      star u ⬝ᵥ v := by
  obtain ⟨hb, hM, hd⟩ : b ≠ 0 ∧ M ≠ 0 ∧ P.d ≠ 0 := by
    simpa [h_area, and_assoc] using (area_pos C.periodPair).ne'
  -- The area of `C` fixes the scale: the pull-back of `C.hermitianForm` carries the factor `1 / M`.
  have h_scale : Real.pi / C.area * (b / P.areaScale * conj (b / P.areaScale)) = (M : ℂ)⁻¹ := by
    simpa [h_area, ← mul_conj', areaScale, ← ofReal_pow √_, field, Real.pi_nonneg] using ⟨hb, hd⟩
  have h_term (j : I) (k : n) :
      pullForm (resolutionLinearForm (b / P.areaScale) w (j, k)) (m j • C.hermitianForm) u v =
        ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * (m j * (Φ τ (w j) * conj (Φ σ (w j)))) := by
    simp only [div_eq_mul_inv _ (M : ℂ), ← h_scale]
    simp [resolutionLinearForm, mul_assoc, mul_comm, mul_left_comm]
  -- Multiply the frame identity at `(τ, σ)` by `conj (u (τ, k)) * v (σ, k) / M` and sum.
  calc (∑ i : I × n,
      pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u v
    _ = ∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M *
        ∑ j, m j * (Φ τ (w j) * conj (Φ σ (w j))) := by
      simp [sum_prod_type_right, h_term, mul_sum, sum_comm (s := (univ : Finset I))]
    _ = star u ⬝ᵥ v := by simp [hw.sum_mul_conj, hM, dotProduct, sum_prod_type_right]

omit [DecidableEq n] in
/-- Let each `f i` be a section of degree `m i.1` of `C`: twisted translation
`C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. Suppose
that the linear forms `A i` take `u` to periods, and let `B` be the sum of the pull-backs
(`pullForm`) of the forms `m i.1 • C.hermitianForm` along the `A i`. Then the normalized translation
by `u` fixes the product of the `f i ∘ A i`. -/
lemma normalizedShift_prod_comp_of_mem_lattice
    (hf : ∀ (i : I × n), ∀ l ∈ C.Λ, C.twistedTranslate (m i.1) l (f i) =
      C.multiplier l ^ m i.1 • f i)
    (A : I × n → (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ) {u : InfinitePlace (P.E s) × n → ℂ}
    (hu : ∀ i : I × n, A i u ∈ C.Λ) :
    ThetaTori.normalizedShift (∑ i : I × n, pullForm (A i) (m i.1 • C.hermitianForm))
      (conj (quadGen P.d) • 1) u (∏ i : I × n, f i ∘ A i) = ∏ i : I × n, f i ∘ A i := by
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  let χ : ℂ := ThetaTori.canonicalMultiplier B (conj (quadGen P.d) • 1) u
  -- The multipliers of the factors multiply to the canonical multiplier of `B`.
  have hχ : ∏ i, C.multiplier (A i u) ^ m i.1 = χ := by
    simp [χ, B, hu, multiplier_eq_canonicalMultiplier, ThetaTori.canonicalMultiplier,
      riemannForm_pullForm, ← exp_nsmul, ← exp_sum, mul_sum, mul_left_comm]
  have h_shift : B.thetaShift u (∏ i, f i ∘ A i) = χ • ∏ i, f i ∘ A i := by
    ext z
    simp [B, thetaShift_prod, hf, hu, ← hχ, prod_mul_distrib]
  change χ⁻¹ • B.thetaShift u (∏ i, f i ∘ A i) = _
  rw [h_shift, inv_smul_smul₀ (show χ ≠ 0 from exp_ne_zero _)]

end FrameProduct

/-- Let `V` be a standard space (signs `1`, point the identity). Let `δ δ̄ = N ≠ 0` for an integer
`δ` of `K`, and let `w` be a tight frame of length `M` with multiplicities `m`. Let
`x i = (r, t, u)` be exponents of degree `r + 2 t + 3 u = m i.1` (`monomialDeg`). Let `C` be a CM
lattice of area `|a|² M √d / (2 N)` that contains `a`. The monomial section of `x i` is
`θ ^ r * (σ ^ 2) ^ t * G ^ u`, with `θ` the theta function and `σ` the sigma function of `C`. Here
`G = translatedYThetaCube` is the entire function equal to `C.translatedY * θ ^ 3` away from poles.

There is a vector `F` that is the resolution product of these sections along `w` at scale `a / δ̄`.
That is, for every rational vector `γ`, the theta function of the translate of `F` by the finite
image of `γ` is the product of twisted translates of the sections, evaluated at the linear forms of
the frame. The values of `F` at finite adelic vectors are integral at every `p`-adic place `ιₚ` of
`ℂ`. Let `entireTheta F` be the theta function of `F`, as an entire function on `ℂ^(Φ × n)`. It is a
theta function for the lattice `δ̄ 𝔞₀ⁿ`. That is, it is entire and fixed by the translations
`signedShift γ` (the translation by `γ` times its sign `± 1`) along the lattice. -/
lemma exists_isResolutionProduct_of_isTightFrame (V : Space (P.E s) n ε) [hV : V.IsStd] {M N : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} (δ : 𝓞 P.K) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M) (x : I × n → ℕ × ℕ × ℕ)
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1)
    ⦃C : CMLattice P.d⦄ ⦃a : ℂ⦄ (ha : a ∈ C.Λ) (h_area : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) :
    ∃ F : 𝒮 V,
      IsResolutionProduct V C (a / conj (δ : ℂ)) w m (fun i : I × n ↦ C.monomialSection (x i)) F ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)), ‖ιₚ (F (finVec y))‖ ≤ 1) ∧
      IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n)
        (entireTheta F) := by
  -- The product `S` of the monomial sections, pulled back along the linear forms `A i`, is fixed
  -- by the signed translations along `δ̄ 𝔞₀ⁿ`, so by Fourier inversion it is `entireTheta F` for a
  -- vector `F`. Values of `F` are products of torsion values of monomials, which are integral.
  generalize hb : a / conj (δ : ℂ) = b
  have hδ : conj (δ : ℂ) ≠ 0 := right_ne_zero_of_mul (hN.trans_ne (Nat.cast_ne_zero.2 hN_ne))
  obtain rfl : a = b * conj (δ : ℂ) := (div_eq_iff hδ).1 hb
  obtain rfl : ε = 1 := hV.signs_eq_one
  let A (i : I × n) : (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
    resolutionLinearForm (b / P.areaScale) w i
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  -- Isometry: the frame is tight of length `M`, and the area of `C` fixes the scale.
  have hB (u v : InfinitePlace (P.E s) × n → ℂ) : B u v = star u ⬝ᵥ v := by
    have h_norm : ‖(δ : ℂ)‖ ^ 2 = N := by exact_mod_cast (mul_conj' (δ : ℂ)).symm.trans hN
    refine sum_pullForm_resolutionLinearForm_apply hw ?_ u v
    rw [h_area, norm_mul, norm_conj, mul_pow, h_norm, mul_div_cancel_right₀ _ (mod_cast hN_ne)]
  let S : (InfinitePlace (P.E s) × n → ℂ) → ℂ := ∏ i, C.monomialSection (x i) ∘ A i
  have h_shift (i : I × n) (l : ℂ) (hl : l ∈ C.Λ) :
      C.twistedTranslate (m i.1) l (C.monomialSection (x i)) =
        C.multiplier l ^ m i.1 • C.monomialSection (x i) := by
    rw [← hx]
    exact thetaShift_of_mem (C.monomialSection_mem (x i)) hl
  have hS_diff : Differentiable ℂ S := by
    have hS : S = fun z ↦ ∏ i, C.monomialSection (x i) (A i z) := by
      ext z
      simp [S]
    rw [hS]
    fun_prop
  -- The forms `A i` take the real image of `δ̄ 𝔞₀ⁿ` to periods.
  have h_period (γ : n → P.E s) (hγ : γ ∈ idealLattice (P.E s) n) (i : I × n) :
      A i (realImage (star (algebraMap P.K (P.E s) δ) • γ)) ∈ C.Λ := by
    simpa [A, resolutionLinearForm_realImage, mul_assoc, ← mul_sum] using
      mul_sum_mul_conj_mem_lattice ha (hγ i.2) (hw.finiteImage_mem i.1)
  have hS_theta :
      IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n) S := by
    have h_form : fockForm (InfinitePlace (P.E s) × n) = B :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hB u v).symm
    refine ⟨hS_diff, ?_⟩
    rintro - ⟨γ, hγ, rfl⟩
    have h_traceOne (v : P.Φ s) : Φ v (WeilData.traceOne : P.E s) = quadGen P.d := by
      rw [P.traceOne_eq_betaKInE]
      exact P.phi_algebraMap s v _
    rw [← normalizedShift_realImage (b := conj (quadGen P.d) • 1) (by simp [h_traceOne]), h_form]
    exact normalizedShift_prod_comp_of_mem_lattice h_shift A (h_period γ hγ)
  have hN_E : algebraMap P.K (P.E s) δ * star (algebraMap P.K (P.E s) δ) = N :=
    (Φ 1).injective (by simpa using hN)
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart, entireTheta F = S :=
    V.exists_entireTheta_eq_of_isThetaFunction (coe_mem_Ô (algebraMap _ _ δ)) hN_ne hN_E hS_theta
  -- Translation by the finite image of `γ` shifts the factor `i` of `entireTheta F` by
  -- `-A i (realImage γ)`.
  have h_prod : IsResolutionProduct V C b w m (fun i ↦ C.monomialSection (x i)) F := by
    refine ⟨hF, fun i ↦ C.differentiable_monomialSection (x i), fun γ z ↦ ?_⟩
    rw [entireTheta_translate_finiteImage γ V hB, hΘ, thetaShift_prod]
    simp [A, resolutionLinearForm_realImage, resolutionShift]
  have h_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) :
      ‖ιₚ (F (finVec y))‖ ≤ 1 :=
    h_prod.norm_iota_apply_le_one hN_ne hN hw.finiteImage_mem hx ha y
  refine ⟨F, h_prod, h_int, ?_⟩
  rw [hΘ]
  exact hS_theta

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.IntegralVacuum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The integral vacuum θ°: integrality and bounds of its values, standard data at p

Fix the parameters `P`, the field `E = P.E s` and a hermitian space `V` of rank `n` over it. The
integral vacuum θ° = `New.Parameters.intVacuum` is the vacuum scaled by `vacuumScale ^ n`. The
factor `New.Parameters.vacuumScale` is provided by
`New.Parameters.exists_mul_vacElem_integral_bounded` for the standard space of rank one. To obtain
it, a multiple of the vacuum is written as a sum of translates of one vector. For a standard space,
the values of θ° at the points `New.finVec x` are integral at every prime, have bounded conjugates,
and are not all zero. A vector `f` is read as the function `f y = θ(ϱ(y) f)` of adelic vectors `y`.

## Main definitions and results

* `New.Parameters.IsThetaProduct`, `New.Parameters.exists_isThetaProduct`: a vector whose theta
  function is the product of theta functions of a CM lattice along the resolution of powers of `ζ`,
  that is, along the vectors `ζᵏ / q₁`, `k < q₁`, which form a tight frame of `E` over `K`.
* `New.Parameters.standardData V δ`: the module of standard data at a prime `p`. Its scalars are the
  complex numbers that the `p`-adic place sends to integers, and it is spanned by the translates
  `V.finHeisenbergOp x θ°`, for the `x` with `δ x` integral above `p`.
* `New.Parameters.norm_intVacuum_le_one`: the values of θ° at the points `New.finVec x` are integral
  at every prime.
* `New.Parameters.norm_ringEquiv_intVacuum_le`: their conjugates under the automorphisms of `ℂ` are
  bounded; `New.Parameters.norm_gal_intVacuum_le` is the case of automorphisms over `K`.
* `New.Parameters.norm_dataInner_self_le`: a bound for `f` at these points bounds its squared norm
  `New.Space.dataInner f f`, the mean of `|f y| ^ 2` over adelic vectors modulo rational ones.
* `New.Parameters.exists_isJetConjugate_translates`: the conjugates of the jets of the translates of
  one vector that generates the finite part.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.E`: The field E = K(ζ) obtained from K = ℚ(√-d) by adjoining a primitive root of
  unity ζ of order `P.q₁ s`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.vacElem`: The vacuum: the product of the Gaussian and a twisted indicator of a lattice,
  as an element of 𝒮(V).
* `New.Space.IsStd`: The space `V` is standard: all its signs are `+1` and its point is the identity
  matrix.
-/

noncomputable section

namespace New.Parameters

/-! ## The integral vacuum in rank one -/

section RankOne

open _root_.Real _root_.NeZero _root_.GRHReadable.New.Space _root_.GRHReadable.New.CMLattice _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.MvPowerSeries _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Set.Notation _root_.Pointwise

/-- The theta function `θ` of the CM lattice `cmCurve` (the lattice `Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`) is
the translate of its sigma function by a point of order two, normalised to `θ 0 = 1`. The twisted
translate `twistedTranslate 1 u θ`, of degree one, is `z ↦ exp (-π (z ū + |u|² / 2) / A) θ (z + u)`,
with `A` the area of the lattice. For the torsion points `u = x Ω₀`, `x ∈ K`, the conjugates over
`K` of its values at `z = 0` are bounded. -/
lemma exists_norm_gal_torsion_value_le (P : Parameters) : ∃ M : ℝ, ∀ (σ : Gal(ℂ/K P)) (x : K P),
    ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M := by
  -- By complex multiplication they are torsion values for the conjugate lattices.
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_theta_le P.d
  refine ⟨M, fun σ x ↦ ?_⟩
  obtain ⟨Ω, -, β, -, -, -, -, hβ⟩ := complex_multiplication_theta P.cmCurve σ latticeModule_cmCurve
  -- For `x'` near `β x`, `σ` maps the Taylor series of the translate by `x cmPeriod` to that of the
  -- translate by `x' Ω`; compare the constant terms.
  obtain ⟨U, hU, h_translate⟩ := hβ x
  obtain ⟨x', hx'⟩ := denseRange_algebraMap_finAdele.mem_nhds hU
  have h_value : σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0) =
      (P.cmCurve.galConjugate σ).twistedTranslate 1 (x' * Ω) (P.cmCurve.galConjugate σ).θ 0 := by
    simpa using congrArg PowerSeries.constantCoeff (h_translate x' hx')
  grw [h_value, hM]

/-- Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character
that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite
adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. Suppose that the theta functional `V.θ` takes the value
`1` at `F` and that `entireTheta F` is a theta function for `δ̄ 𝔞₀ⁿ`, that is, an entire function
fixed by the signed translations along `δ̄ 𝔞₀ⁿ`. Here `idealLattice E n = 𝔞₀ⁿ` is the lattice of
the rational vectors `γ` with `α⁻¹ γ` integral at all finite places. Then a nonzero multiple of the
vacuum is a sum of `N ^ (f n)` translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Here `f` is the
number of infinite places, `n` the rank, `ϱ` the action of adelic vectors, and `finHeisenbergOp x`
is `ϱ(finVec x)` times the scalar `stdLattice.semichar x`. -/
lemma exists_smul_vac_eq_sum {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hθ : V.θ F = 1) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨Y, Γ, _, _, y, γ, c, -, -, h_card, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients hδ hN_ne hN hF
  -- `h_average`: each `c i • vacElem` is a sum of translates of `F`; `h_inversion`: `F` times a
  -- power of `N` is the combination of translates of the vacuum with the coefficients `c i`.
  -- As `θ F = 1`, some Fourier coefficient is nonzero.
  obtain ⟨i, hi⟩ : ∃ i : Y, c i ≠ 0 := by
    by_contra! h_zero
    simpa [h_zero, hθ, hN_ne] using (congrArg V.θ h_inversion).symm
  exact ⟨c i, hi, Γ, inferInstance, _, _, h_card, h_average i⟩

/-- The coordinate `-u† y ∈ K` of `y ∈ E` along the vector `u = ζᵏ / q₁` of the frame of powers of
`ζ`, that is minus the trace from `E` to `K` of `y * star ζᵏ`, divided by `q₁`. -/
noncomputable def zetaCoord (P : Parameters) (s : ℕ) (k : Fin (P.q₁ s)) (y : P.E s) : K P :=
  -Algebra.trace P.K (P.E s) (y * star (P.ζ s ^ k.val)) / P.q₁ s

section ThetaProduct

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- The twisted translate of the theta function of the CM lattice `C` by `Ω` times the coordinate
of `y ∈ E` along the vector `ζᵏ / q₁` of the frame of powers of `ζ`. -/
def zetaCoordThetaTranslate (C : CMLattice P.d) (Ω : ℂˣ) (k : Fin (P.q₁ s)) (y : P.E s) : ℂ → ℂ :=
  C.twistedTranslate 1 (P.zetaCoord s k y * Ω) C.θ

/-- The linear form along the frame vector `ζᵏ / q₁` in the coordinate `j`, for the period `Ω` and
the scale `c`: the power series `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in
variables `z` indexed by infinite places of `E` and coordinates. Here `areaScale = √(2π / √d)`,
`Φ w` is the complex embedding chosen at the place `w`, and `linearSeries a` is `∑ y, a y * z y`. -/
def zetaLinearSeries [DecidableEq n] (Ω : ℂˣ) (c : ℂ) (k : Fin (P.q₁ s)) (j : n) :
    MvPowerSeries (NumberField.InfinitePlace (P.E s) × n) ℂ :=
  linearSeries fun y : NumberField.InfinitePlace (P.E s) × n ↦ if y.2 = j then
    Ω.val / P.q₁ s / P.areaScale * c * starRingEnd ℂ (Φ y.1 (P.ζ s ^ k.val)) else 0

/-- The vector `F` is the product of copies of the theta function of `C` along the frame of the
`ζᵏ / q₁`, each taken `q₁` times, in every coordinate. The period `Ω` scales the coordinates along
the frame to complex numbers, and the level `e` gives the lattice `q₁ e 𝔞₀ⁿ` of periods, where
`𝔞₀ⁿ = idealLattice E n` consists of the rational vectors `γ` with `α⁻¹ γ` integral, `α` being the
idele of the Weil data and `q₁` the order of `ζ`. -/
structure IsThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) (C : CMLattice P.d) (Ω : ℂˣ)
    (e : ℕ+) (F : 𝒮 V) : Prop where
  /-- The vector lies in the finite part, the span of the translates of the vacuum by the operators
  `finHeisenbergOp`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The theta value of the translate by a rational vector `γ` is a product of values at `0` of
  twisted translates of the theta function of `C`. Here `finiteImage γ` is the finite adelic vector
  `α⁻¹ γ`, with `α` the idele of the Weil data. -/
  theta_translate (γ : n → P.E s) : V.θ (V.ϱ (finVec (finiteImage γ)) F) =
    ∏ k : Fin (P.q₁ s), ∏ j : n, zetaCoordThetaTranslate C Ω k (γ j) 0 ^ P.q₁ s
  /-- The series of jets `jetSeries c` of that translate (for a standard space, the Taylor series at
  `0` of its theta function at the scale `c`) is a product of Taylor series `taylorAtZero` at `0` of
  functions of one variable, each composed with a linear form. -/
  jetSeries_translate (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) = ∏ k : Fin (P.q₁ s), ∏ j : n,
      (taylorAtZero (zetaCoordThetaTranslate C Ω k (γ j))).subst (zetaLinearSeries Ω c k j) ^ P.q₁ s
  /-- The values at finite points are integral at every prime `p`, for every `p`-adic place of `ℂ`
  (a ring homomorphism `ιₚ` from `ℂ` to `ℂ_[p]`). -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec x))‖ ≤ 1
  /-- The theta function of the vector is a theta function for `q₁ e 𝔞₀ⁿ`. -/
  isThetaFunction :
    IsThetaFunction (star (P.q₁ s * e : P.E s) • idealLattice (P.E s) n) (entireTheta F)

/-- The theta functional takes the value `1` at a theta product. -/
lemma IsThetaProduct.theta_eq_one [DecidableEq n] {V : Space (P.E s) n ε} {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {F : 𝒮 V} (hF : IsThetaProduct V C Ω e F) : V.θ F = 1 := by
  simpa [zetaCoordThetaTranslate, zetaCoord] using hF.theta_translate 0

/-- Let `V` be standard and let `C` be a CM lattice of area `|Ω|² √d / 2` that contains a multiple
`Ω e`. Then `V` has a theta product for `C`, `Ω` and `e`. -/
lemma exists_isThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ∃ F : 𝒮 V, IsThetaProduct V C Ω e F := by
  -- Apply `exists_isResolutionProduct_of_isTightFrame` to `δ = q₁ e`, the frame of the repeated
  -- powers of `ζ` and the monomial `θ` of degree one.
  let δ : NumberField.RingOfIntegers P.K := P.q₁ s * e
  obtain ⟨F, hF, h_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V δ
    (ne ((P.q₁ s * e) ^ 2)) (by simp [δ, sq]) (P.isTightFrame_zeta_pow s (P.q₁ s)).repeat_vectors
    (fun _ ↦ (1, 0, 0)) (by simp) he (by simp [h_area, field, ne])
  have h_scale : Ω.val * e / starRingEnd ℂ δ = Ω.val / P.q₁ s := by simp [δ, field]
  have h_coord (k : Fin (P.q₁ s)) (y : P.E s) :
      Ω.val / P.q₁ s * -∑ τ, Φ τ y * starRingEnd ℂ (Φ τ (P.ζ s ^ k.val)) =
        P.zetaCoord s k y * Ω := by
    simp [zetaCoord, coe_trace_eq_sum, starRingEnd_apply, ← map_star_complex, field]
  -- With these two identities the values and series of `hF` are those of a theta product; the
  -- repeated frame vectors give the powers.
  refine ⟨F, hF.mem_finitePart, fun γ ↦ ?_, fun γ c ↦ ?_, h_int, by simpa [δ] using h_periods⟩
  · simp [hF.theta_translate, h_scale, ← h_coord, resolutionShift, monomialSection,
      Fintype.prod_prod_type, Fintype.prod_sigma, Finset.prod_pow, zetaCoordThetaTranslate]
  · simp +unfoldPartialApp [hF.jetSeries_translate, h_scale, ← h_coord, resolutionShift,
      monomialSection, resolutionFormCoeff, Fintype.prod_prod_type, Fintype.prod_sigma,
      Finset.prod_pow, zetaCoordThetaTranslate, zetaLinearSeries]

/-- A standard space has a theta product of level one for the lattice `cmPeriod 𝓞_K` of
`cmCurve`. -/
lemma exists_isThetaProduct_cmCurve [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F :=
  exists_isThetaProduct V (by simpa using cmPeriod_mem_cmCurve_lattice)
    (by simp [QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve])

/-- A theta product of level one for `C` and `Ω` is a vector `F` of the finite part whose theta
values and jets at rational translates are those of products of the theta function of `C` along the
vectors `ζᵏ / q₁`, with `q₁` the order of `ζ`, and whose theta function is a theta function for
`q₁ 𝔞₀ⁿ`. In a standard space of rank `n`, a nonzero multiple of the vacuum is then a sum of
`(q₁ ^ 2) ^ (f n)` vectors `finHeisenbergOp (a j) (ϱ(finVec b) F)`, with `f` the number of infinite
places: each is `F` translated by the common finite vector `b`, then by `a j`, and multiplied by the
scalar `stdLattice.semichar (a j)`. -/
lemma IsThetaProduct.exists_smul_vacElem_eq_sum [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {F : 𝒮 V} (hF : IsThetaProduct V C Ω 1 F) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
      card Γ = (P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) :=
  exists_smul_vac_eq_sum (δ := (P.q₁ s * (1 : ℕ+) : P.E s)) (by simp [mul_mem])
    (ne (P.q₁ s ^ 2)) (by simp [sq]) hF.isThetaFunction hF.theta_eq_one

end ThetaProduct

/-- With `f` the number of infinite places of `E = P.E s` and `q₁ = P.q₁ s`, one has
`(q₁ ^ 2) ^ f ≤ exp (q₁) ^ (2 * q₁)`. -/
lemma sq_q₁_pow_card_infinitePlace_le (P : Parameters) (s : ℕ) :
    (((P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) ≤
      rexp (P.q₁ s) ^ (2 * P.q₁ s) := by
  -- The number of infinite places is at most `q₁`, and `q₁ ≤ exp q₁`.
  have hf : card (NumberField.InfinitePlace (P.E s) × Unit) ≤ P.q₁ s := by
    grw [card_prod, card_unit, mul_one, ← Core.numInfPlaces, numInfPlaces_E, Nat.totient_le,
      mul_comm]
  have h_exp : (P.q₁ s : ℝ) ≤ rexp (P.q₁ s) := by linarith [add_one_le_exp (P.q₁ s : ℝ)]
  grw [hf, ← pow_mul, Nat.cast_pow, h_exp]
  exact one_le_pow₀ NeZero.one_le

/-- The integral vacuum in rank one: a nonzero multiple of the vacuum has values at the finite
points `finVec x` that are integral (`ιₚ` is the map to the `p`-adic complex numbers) and whose
conjugates over `K` have modulus at most `exp (C q₁²)`, with `C` independent of `s`. -/
lemma exists_mul_vacElem_integral_bounded (P : Parameters) : ∃ C : ℕ, ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
    -- (a) the values are integral
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    -- (b) their conjugates are bounded
    ∀ (σ : Gal(ℂ/K P)) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C * P.q₁ s ^ 2) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ (σ : Gal(ℂ/K P)) (x : K P),
      ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M :=
    exists_norm_gal_torsion_value_le P
  refine ⟨⌈M⌉₊ + 2, fun s ↦ ?_⟩
  set N : ℕ := P.q₁ s
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  -- The vector `F` is the theta product for the lattice of `cmCurve` with the period `cmPeriod`.
  obtain ⟨F, hF : IsThetaProduct V P.cmCurve P.cmPeriod 1 F⟩ := exists_isThetaProduct_cmCurve V
  obtain ⟨c, hc_ne, Γ, _, a, b, h_card, hc⟩ := hF.exists_smul_vacElem_eq_sum
  -- A value of `c • vacElem` is a sum of `card Γ` values of `F` times roots of unity.
  have h_sum (x : Unit → 𝔸f (P.E s)) :
      ∃ (w : Γ → 𝔸f (P.E s)) (y : Γ → Unit → 𝔸f (P.E s)), c * V.vacElem (finVec x) =
        ∑ k, stdLattice.selfDualAddChar (P.E s) (w k) * F (finVec (y k)) := by
    simpa only [← hc, V.smul_apply] using V.exists_sum_finHeisenbergOp_apply_eq a b x F
  choose w y h_sum using h_sum
  -- A value of `F` is a product of `N²` torsion values of `θ`.
  have h_value (σ : Gal(ℂ/K P)) (z : Unit → 𝔸f (P.E s)) :
      ‖σ (F (finVec z))‖ ≤ rexp M ^ (N * N) := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec z) :=
      (V.range_apply_finVec_eq_range_ratShift_entireTheta hF.mem_finitePart).le ⟨z, rfl⟩
    have h_theta : F (finVec z) = V.θ (V.ϱ (finVec (finiteImage (-γ))) F) := by
      rw [← entireTheta_zero, V.entireTheta_rho, neg_neg, hγ]
    calc ‖σ (F (finVec z))‖
      _ = ∏ k : Fin N, ‖σ (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (-γ ()) 0)‖ ^ N := by
        rw [h_theta, hF.theta_translate]
        simp [N]
      _ ≤ ∏ _k : Fin N, rexp M ^ N := by
        gcongr
        exact (hM σ _).trans (by linarith [add_one_le_exp M])
      _ = rexp M ^ (N * N) := by simp [pow_mul]
  refine ⟨c, hc_ne, fun p _ _ x ↦ ?_, fun σ x ↦ ?_⟩
  · exact V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) hc x
  · calc ‖σ (c * V.vacElem (finVec x))‖
      _ ≤ ∑ k : Γ, ‖σ (F (finVec (y x k)))‖ := by
        grw [h_sum, map_sum, norm_sum_le]
        simp [norm_map_selfDualAddChar]
      _ ≤ card Γ * rexp M ^ (N * N) := (sum_le_sum fun k _ ↦ h_value σ _).trans_eq (by simp)
      _ ≤ rexp N ^ (2 * N) * rexp ⌈M⌉₊ ^ (N * N) := by
        grw [h_card, sq_q₁_pow_card_infinitePlace_le P s, ← Nat.le_ceil M]
      _ = rexp ((⌈M⌉₊ + 2 : ℕ) * N ^ 2) := by
        simp only [← exp_nat_mul, ← exp_add]
        grind

/-- The constant `C` in the bound `exp (C q₁²)` for the conjugates of the values of the integral
vacuum of rank one, chosen from `exists_mul_vacElem_integral_bounded`; see `IsVacuumScale`. -/
def vacuumBoundConst (P : Parameters) : ℕ := P.exists_mul_vacElem_integral_bounded.choose

end RankOne

/-!
## The integral vacuum θ° and the module of standard data at p

These are the data to which the integrality of jets (`New.Parameters.norm_jet_jetSeries_le_one`)
applies.
-/

section StandardDataDefs

open _root_.NumberField _root_.Valued _root_.Submodule _root_.Fintype

/-- The scalar `c` normalises the vacuum of the standard space of rank one: it is nonzero, and the
values of `c • vacElem` at finite points are integral with bounded conjugates. -/
structure IsVacuumScale (P : Parameters) (s : ℕ) (c : ℂ) : Prop where
  /-- The scalar is nonzero. -/
  ne_zero : c ≠ 0
  /-- The values of `c • vacElem` are integral at every prime. -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1
  /-- Their conjugates over `K` have norm at most `exp (C * q₁ ^ 2)`, where `C` is
  `vacuumBoundConst`. -/
  norm_gal_le (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2)

/-- The nonzero number by which the vacuum of rank one is multiplied to have integral values with
bounded conjugates, chosen from `exists_mul_vacElem_integral_bounded`. -/
def vacuumScale (P : Parameters) (s : ℕ) : ℂ :=
  (P.exists_mul_vacElem_integral_bounded.choose_spec s).choose

theorem isVacuumScale_vacuumScale (P : Parameters) (s : ℕ) :
    P.IsVacuumScale s (P.vacuumScale s) := by
  obtain ⟨h_ne, h_int, h_conj⟩ := (P.exists_mul_vacElem_integral_bounded.choose_spec s).choose_spec
  exact ⟨h_ne, h_int, h_conj⟩

end StandardDataDefs

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `New.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.

`Gal(ℂ/K)` is the group of automorphisms of `ℂ` over `K = ℚ(√-d)`.
-/

section IntegralVacuum

open _root_.Fintype _root_.GRHReadable.New.Space

@[simp] lemma vacuumScale_ne_zero (P : Parameters) (s : ℕ) : vacuumScale P s ≠ 0 :=
  (P.isVacuumScale_vacuumScale s).ne_zero

end IntegralVacuum

/-!
## Conjugates of the jets of the translates of one vector

The product of copies of the theta function along the vectors `ζᵏ / q₁` (the resolution of powers
of `ζ`) also serves to compute the action of the automorphisms of `ℂ` over `K` on jets.
-/

section ConjugateTranslates

open _root_.Real _root_.NeZero _root_.GRHReadable.New.Space _root_.GRHReadable.New.CMLattice _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.MvPowerSeries _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Set.Notation _root_.Pointwise

/-- The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta
functions are taken, is nonzero. -/
@[simp] lemma jetScale_ne_zero {P : Parameters} {s : ℕ} : jetScale P s ≠ 0 := by
  -- `periodFactor` is the quotient of `vacuumRoot` by the unit `chowlaSelbergUnit` of the formula
  -- of Chowla and Selberg, and both are nonzero by their norms.
  have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, ne_of_gt, rootDiscr_pos, ne] using (P.norm_gal_vacuumRoot s 1).symm
  have h_unit : P.chowlaSelbergUnit ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, pi_ne_zero, ne] using P.area_mul_norm_chowlaSelbergUnit_sq 1
  simp [jetScale, periodFactor, h_root, h_unit]

end ConjugateTranslates

end New.Parameters

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.AdmissibleData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

/-- A bound for the constants that depend on `q₀` and `d` only. It is the sum of the constant
`P.vacuumBoundConst` in the bound for the conjugates of the integral vacuum, `2 d + 6`, `q₀`, the
absolute value of `chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`, and `∑_w |log ‖Φ'(w)‖|`, where `w`
runs over the complex roots of the cyclotomic polynomial `Φ` of order `q₀`. -/
def New.Parameters.constantBound (P : Parameters) : ℝ :=
  P.vacuumBoundConst + (2 * P.d + 6) + (P.q₀ + |chowlaSelbergConst P.d| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)

/-- A set `T` of infinite places of `P.E s`, viewed in `(ℤ/q₁)ˣ` with `q₁ = P.q₁ s`, is sparse for
the primes up to `L` if for all primes `ℓ ≤ L` and integers `0 < i < j < l₀ s` there are no places
`σ, τ, ρ` in `T`, distinct or not, with `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo the part of
`q₁` prime to `ℓ`. The two signs are independent. -/
def New.Parameters.IsSparse (P : Parameters) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
    let φ : P.Φ s →* (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ := P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ)
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      (φ (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧ (φ (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the
range for the level. Here `κ̄` is the geometric mean of the weights `κ τ` over the infinite
places `τ` of `E = P.E s`, `rd_E` is the root discriminant of `E`, and `logB = log b`. -/
def New.Parameters.logLevelMin (P : Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / Core.numInfPlaces (P.E s)) +
    (m - 1) * log (M * rootDiscr (P.E s) / (2 * Real.pi)) - 15 / 2 * logB

/-- The data for the parameters `P`: scales `x`, `x₁`, `b`, the number `m` of lifts, the rank `r`,
the exponent `s` of the field `E = P.E s`, a sparse set of `b`-places with the weights that it
determines, and primes `p₀`, `p₁`, `N` with integers of `K` and of `E` whose products with their
conjugates are `p₀ p₁` and `N`. The scales, `m` and `r` are not fixed: they lie in ranges, `m` and
`r` are powers of `2` and `3`, and `q₁ x₁` divides `b`. `New.eventually_exists_data` constructs data
with explicit `x₁`, `b`, `m`, `r` for every large integer `x`. -/
structure New.Data (P : Parameters) where
  /-- The length `x` of the prime sum, an integer. -/
  natX : ℕ
  /-- The second cut-off `x₁`, an integer. -/
  natX₁ : ℕ
  /-- The weight `b` at the `b`-places, an integer. -/
  natB : ℕ
  /-- The logarithm of `x`. -/
  logX : ℝ
  /-- The logarithm of `x₁`. -/
  logX₁ : ℝ
  /-- The logarithm of `b`. -/
  logB : ℝ
  /-- `logX = log x`. -/
  exp_logX : exp logX = natX
  /-- `logX₁ = log x₁`. -/
  exp_logX₁ : exp logX₁ = natX₁
  /-- `logB = log b`. -/
  exp_logB : exp logB = natB
  /-- `log log b ≥ 10¹² c`, where `c = P.constantBound` bounds the constants that depend on `P`
  only. -/
  constantBound_le : 1e12 * P.constantBound ≤ log logB
  /-- `(log b) ^ 100 ≤ x`. -/
  mul_log_logB_le_logX : 100 * log logB ≤ logX
  /-- `x ^ 10⁶ ≤ x₁`. -/
  logX_le_logX₁ : 1e6 * logX ≤ logX₁
  /-- `x₁ ^ 10⁶ ≤ b`. -/
  logX₁_le_logB : 1e6 * logX₁ ≤ logB
  /-- `(log x₁) ^ 6 ≤ log b`. -/
  log_logX₁_le_log_logB : 6 * log logX₁ ≤ log logB
  /-- The number `m` of lifts in the chain. -/
  m : ℕ
  /-- The rank `r` of the target, that is, of the hermitian spaces `New.Data.spaceW` over `E`. -/
  r : ℕ
  /-- The exponent `s` with `2 ^ s = m ^ 22`; the field is `P.E s`. -/
  towerExp : ℕ
  /-- `m` lies in `[√x, 2 √x]`. -/
  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  /-- `r` lies in `[x⁵, 3 x⁵]`. -/
  r_mem : (r : ℝ) ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  /-- `m` is a power of `2` with positive exponent, and `2 ^ s = m ^ 22`. -/
  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22
  /-- `r` is a power of `3` with positive exponent. -/
  exists_r_eq_three_pow : ∃ e : ℕ, r = 3 ^ (e + 1)
  /-- `s ≤ 32 log x`. -/
  towerExp_le : towerExp ≤ 32 * logX
  /-- `b` is a multiple of `q₁ x₁`. -/
  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB
  /-- The set `Φ_b` of `b`-places. -/
  bPlaces : Finset (P.Φ towerExp)
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_of_mem_bPlaces : ∀ σ ∈ bPlaces,
    P.placeClass (P.q₀.dvd_mul_right (towerDeg towerExp)) σ = -1
  /-- There are at least `towerDeg s / log b` of them; `towerDeg s` is the number of places `≡ 1`
  modulo `q₀`. -/
  towerDeg_le_card_bPlaces_mul : towerDeg towerExp ≤ bPlaces.card * logB
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces
  /-- The weight `κ(τ)` of a place. -/
  weight : P.Φ towerExp → ℕ
  /-- The weight is `b = a / x` at the `b`-places and `a / x₁` elsewhere, where `a = x b`. -/
  weight_eq (τ : P.Φ towerExp) : weight τ = if τ ∈ bPlaces then natB else natX * natB / natX₁
  /-- The two primes `p₀`, `p₁` of the principal level. -/
  levelPrime : Fin 2 → ℕ
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`, with `q₂ = P.q₂ s`. -/
  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : levelPrime.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  /-- An integer of `K` of norm `M = p₀ p₁`; its conjugate is written `π_M`. -/
  piMBar : 𝓞 P.K
  /-- `piMBar` times its conjugate is `p₀ p₁`. -/
  piMBar_mul_star : piMBar * star piMBar = levelPrime 0 * levelPrime 1
  /-- The level `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, with `N₋` as in `New.Parameters.logLevelMin`. -/
  log_N_mem : log N ∈ Icc (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB)
    (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB + √logB)
  /-- An integer `π_N` of `E` whose product with its complex conjugate is `N`. -/
  piN : 𝓞 (P.E towerExp)
  /-- `π_N` times its conjugate is `N`. -/
  piN_mul_star : piN * star piN = N

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The field `E = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`. -/
@[reducible] def E : Type := P.E D.towerExp deriving NumberField, CharZero, IsCMField

/-- The infinite places of `E`; they form the group `Gal(E/K) = (ℤ/q₁)ˣ`. -/
protected abbrev Φ : Type := InfinitePlace D.E

/-- The order `q₁ = 3 l₀ m ^ 22 q₀` of the root of unity that generates `E` over `K`; here
`l₀ = New.l₀ D.towerExp` and `m ^ 22 = 2 ^ D.towerExp`. -/
abbrev q₁ : ℕ := P.q₁ D.towerExp

/-- The rank `k = r + 1 - m` of the source; the subtraction is exact by `New.Data.r_add_one`. -/
def k : ℕ := D.r + 1 - D.m

/-- The number `t = 5 r`; consecutive ranks `n j` differ by `t + 1`. -/
def t : ℕ := 5 * D.r

/-- Half the gap, `Δ / 2 = r ^ 8`. -/
def halfGap : ℕ := D.r ^ 8

/-- The gap `Δ = 2 r ^ 8` between the weights `D.liftWeight j σ` of consecutive lifts. -/
def gap : ℕ := 2 * D.halfGap

/-- The number `a = x b`, called the long order; the sum `D.primeSum` runs over `1 ≤ ν ≤ a`. -/
def a : ℕ := D.natX * D.natB

/-- The weight `a / x₁` at the places outside the set `D.bPlaces` of `b`-places. -/
def offWeight : ℕ := D.a / D.natX₁

/-- The ranks `n_j = k + j (t + 1)`. -/
def n (j : ℕ) : ℕ := D.k + j * (D.t + 1)

instance instFactPrimeLevelPrime (j : Fin 2) : Fact (D.levelPrime j).Prime := ⟨D.levelPrime_prime j⟩

/-- The principal level `M = p₀ p₁`. -/
def M : ℕ := D.levelPrime 0 * D.levelPrime 1 deriving NeZero

/-- The set `Φ_a` of `a`-places: the places `≡ 1` modulo `q₀`. -/
def aPlaces : Finset D.Φ := {τ : D.Φ | P.placeClass (P.q₀.dvd_mul_right
  (towerDeg D.towerExp)) τ = 1}

/-- The number `κ(σ) + (i + 1) Δ / 2`, where `κ = D.weight` and `Δ / 2 = D.halfGap` is half the
gap. -/
def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ := D.weight σ + (i + 1) * D.halfGap

/-- The weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` of the character of the `j`-th lift. -/
def liftWeight (j : ℕ) (σ : D.Φ) : ℕ := D.shiftedWeight (2 * j) σ

end New.Data

/-! ## The size of `N₋`

The bounds for `N₋` do not involve the level `N`, so they can be used to construct it. -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Magnitudes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero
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

/-- A bound on the size of the real `F` on a logarithmic scale: the upper bound `|F| ≤ exp l` if `u`
is `true` (see `hasLogUpper_iff`), the lower bound `exp l ≤ F` if `u` is `false` (see
`hasLogLower_iff`). An instance for general `u` gives both bounds; the exponent `if u then a else b`
is `a` in the upper bound and `b` in the lower bound. The inequality does not depend on `D`; the
argument lets instances and default proofs use the data. -/
class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ) where
  /-- The upper bound `|F| ≤ exp l` if `u` is `true`, the lower bound `exp l ≤ F` otherwise. -/
  out : if u then |F| ≤ exp l else exp l ≤ F

/-- The constant `P.constantBound`, which bounds the constants that depend only on the parameters
`P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`,
`d` and the totient `φ q₀`. -/
lemma le_constantBound :
    64 ≤ P.constantBound ∧
    P.q₀ ≤ P.constantBound ∧
    P.d ≤ P.constantBound ∧
    φ P.q₀ ≤ P.constantBound := by
  have hq₀ : (0 : ℝ) ≤ P.q₀ := P.q₀.cast_nonneg
  have hd : (64 : ℝ) < P.d := mod_cast P.sixty_four_lt_d
  have hφ : (φ P.q₀ : ℝ) ≤ P.q₀ := mod_cast totient_le P.q₀
  -- `P.constantBound` is `q₀ + 2 d + 6` plus nonnegative terms
  have h_le : P.q₀ + (2 * P.d + 6) ≤ P.constantBound := by
    have h_const : (0 : ℝ) ≤ P.vacuumBoundConst := P.vacuumBoundConst.cast_nonneg
    have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      sum_nonneg fun w _ ↦ abs_nonneg _
    rw [Parameters.constantBound]
    linarith [abs_nonneg (chowlaSelbergConst P.d)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The five inequalities between the scales of the data, as one statement. They say that
`10¹² P.constantBound ≤ log log b`, `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`(log x₁) ^ 6 ≤ log b`. -/
lemma scale_inequalities :
    1e12 * P.constantBound ≤ log D.logB ∧
    100 * log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧
    1e6 * D.logX₁ ≤ D.logB ∧
    6 * log D.logX₁ ≤ log D.logB :=
  ⟨D.constantBound_le, D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB,
    D.log_logX₁_le_log_logB⟩

/-- `q₁ x₁` divides `a = x b`. Here `x₁ = D.natX₁` is the second scale of the data and
`q₁ = D.q₁` is the order of the root of unity that generates the field `E` of the data over `K`. -/
lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := D.dvd_natB.mul_left D.natX

/-- At an infinite place `σ` of the number field `E` of the data (`D.Φ` is the type of these
places), the weight is `b` if `σ` lies in the set `D.bPlaces` of `b`-places and
`offWeight = a / x₁` otherwise. -/
lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight :=
  D.weight_eq σ

/-- The weight `D.weight σ` of an infinite place `σ` of the number field `E` of the data is a
multiple of `q₁ = D.q₁`, the order of the root of unity that generates `E` over the imaginary
quadratic field `K = ℚ(√-d)`. -/
lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by
  rw [weight_eq_ite]
  split
  · exact (dvd_mul_right D.q₁ D.natX₁).trans D.dvd_natB
  · exact Nat.dvd_div_of_mul_dvd ((mul_comm D.natX₁ D.q₁).dvd.trans D.q₁_mul_natX₁_dvd_a)

/-- Let `σ` be an infinite place of the number field `E` of the data and `κ(σ) = D.weight σ` the
natural number that the data assign to it. The number `D.liftWeight j σ`, the weight at `σ` of the
character used in step `j` of the chain of theta lifts, is `κ(σ) + j Δ + Δ / 2`, where
`Δ = D.gap = 2 r ^ 8` and `Δ / 2 = D.halfGap`. -/
lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by
  rw [liftWeight, shiftedWeight, gap]
  ring

/-- The primes `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` are `≡ 1` modulo `q₁ d`. Here `q₀` and
`d` are the modulus and the prime of the parameters `P`, `s = D.towerExp` is the exponent of the
data with `2 ^ s = m ^ 22`, and `q₁ = P.q₁ s` is `q₀ * 3 ^ (Nat.log 3 s + 5) * 2 ^ s`. -/
lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  (D.levelPrime_modEq_one_q₂_sq i).of_dvd (Parameters.q₁_mul_d_dvd_q₂.pow two_ne_zero)

/-- For the exponent `s = D.towerExp` of the data, the square of `P.q₂ s = (q₀ d) ^ (s + 6)`
divides `p₀ - 1` and `p₁ - 1`, where `p₀`, `p₁` are the primes `D.levelPrime i`. -/
lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 :=
  (Nat.modEq_iff_dvd' (D.levelPrime_prime i).one_le).1 (D.levelPrime_modEq_one_q₂_sq i).symm

/-- The rank `r` is odd, since it is a power of `3`. -/
lemma r_odd : Odd D.r := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  rw [hr]
  exact Odd.pow (by decide)

/-- The rank `m` is even, since it is a power of `2` with positive exponent. -/
lemma m_even : Even D.m := by
  obtain ⟨e, hm, -⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  simp [hm, parity_simps]

attribute [grind! .] le_constantBound r_odd m_even

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

/-- The upper bound `|F| ≤ exp l`; see `hasLogUpper_iff`. -/
abbrev HasLogUpper : ℝ → outParam ℝ → Prop := D.HasLogBound true

/-- The lower bound `exp l ≤ F`; see `hasLogLower_iff`. -/
abbrev HasLogLower : ℝ → outParam ℝ → Prop := D.HasLogBound false

/-- `l` is an upper exponent of `F` if and only if `|F| ≤ exp l`. -/
lemma hasLogUpper_iff : D.HasLogUpper F l ↔ |F| ≤ exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `l` is a lower exponent of `F` if and only if `exp l ≤ F`. -/
lemma hasLogLower_iff : D.HasLogLower F l ↔ exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- A number with a lower bound `exp l` is positive. -/
lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F :=
  (exp_pos l).trans_le (D.hasLogLower_iff.1 inferInstance)

section

variable {D}

/-- Let `G ≤ F ≤ H` with `exp l ≤ G` and `|H| ≤ exp l'`. The Boolean `u` selects the bound. If `u`
is `true` and `l' ≤ c`, then `c` is an upper exponent of `F`. If `u` is `false` and `c ≤ l`, then
`c` is a lower exponent of `F`. -/
lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [D.HasLogLower G l] [D.HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound D u F c := by
  obtain ⟨hG, hH⟩ : G ≤ F ∧ F ≤ H := h_mem
  have h_lower : exp l ≤ F := (D.hasLogLower_iff.1 inferInstance).trans hG
  have h_upper : F ≤ exp l' :=
    hH.trans ((le_abs_self H).trans (D.hasLogUpper_iff.1 inferInstance))
  cases u
  · exact D.hasLogLower_iff.2 ((exp_le_exp.2 h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((exp_pos l).trans_le h_lower)
    exact D.hasLogUpper_iff.2 (h_abs.trans_le (h_upper.trans (exp_le_exp.2 h_exp)))

/-- Let `exp l ≤ F` and `|F| ≤ exp l'`. If `u` is `true` and `l' ≤ c`, then `|F| ≤ exp c`. If `u` is
`false` and `c ≤ l`, then `exp c ≤ F`. -/
lemma HasLogBound.of_lower_of_upper {F l l' c : ℝ} {u : Bool}
    [D.HasLogLower F l] [D.HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound D u F c :=
  .of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp


/-- A non-zero natural number `A` lies between `exp 0` and `exp A`. -/
instance (priority := low) hasLogBound_natCast [NeZero A] :
    HasLogBound D u A (if u then A else 0) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    simpa using NeZero.one_le (n := A)
  · refine D.hasLogUpper_iff.2 ?_
    have h_le : (A : ℝ) + 1 ≤ exp A := add_one_le_exp A
    rw [abs_of_nonneg A.cast_nonneg, ite_eq_left rfl]
    linarith

/-- A numeral `A ≥ 2` lies between `exp 0` and `exp A`. -/
instance (priority := low) instHasLogBoundOfNatRealIteEqBoolTrue [A.AtLeastTwo] : HasLogBound D u ofNat(A) (if u then ofNat(A) else 0) :=
  hasLogBound_natCast

/-- The exponent of `exp c` is `c`, in both directions. -/
instance instHasLogBoundExp : HasLogBound D u (Real.exp c) c := ⟨by cases u <;> simp⟩

variable [HasLogBound D u F l]

/-- Exponents are multiplied by `A` under taking `A`-th powers. -/
instance instHasLogBoundHPowRealNatHMulCast : HasLogBound D u (F ^ A) (A * l) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos l).le (D.hasLogLower_iff.1 inferInstance) A
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_nat_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (D.hasLogUpper_iff.1 inferInstance) A

variable [HasLogBound D u G l']

/-- Exponents of the same kind add under products: if `l` is an exponent of `F` and `l'` one of `G`,
then `l + l'` is an exponent of `F * G`. -/
instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    rw [exp_add]
    exact mul_le_mul hF hG (exp_pos l').le ((exp_pos l).le.trans hF)
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    rw [exp_add, abs_mul]
    exact mul_le_mul hF hG (abs_nonneg G) (exp_pos l).le

/-- For sums, the larger of the two exponents is a lower exponent of `F + G`, and that exponent plus
`1` is an upper exponent of `F + G`. -/
instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    simp only [Bool.false_eq_true, ite_false, add_zero]
    calc exp (max l l') = max (exp l) (exp l') := exp_monotone.map_max
      _ ≤ exp l + exp l' := max_le_add_of_nonneg (exp_pos l).le (exp_pos l').le
      _ ≤ F + G := add_le_add hF hG
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    simp only [ite_true]
    calc |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ exp (max l l') + exp (max l l') :=
        add_le_add (hF.trans (exp_le_exp.2 (le_max_left l l')))
          (hG.trans (exp_le_exp.2 (le_max_right l l')))
      _ = exp (max l l') * 2 := (mul_two _).symm
      _ ≤ exp (max l l') * exp 1 := by gcongr; exact exp_one_gt_two.le
      _ = exp (max l l' + 1) := (exp_add (max l l') 1).symm

/-- The negative of an upper exponent of a positive `F` is a lower exponent of `F⁻¹`. -/
instance instHasLogLowerInvRealNegOfHasLogUpper [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by
  refine D.hasLogLower_iff.2 ?_
  rw [exp_neg]
  exact inv_anti₀ (HasLogBound.pos D) ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

/-- An exponent of `F` plus one of `G⁻¹` is one of `F / G`. -/
instance instHasLogBoundHDivRealHAddOfInv [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := hasLogBound_mul

/-- An exponent of the real product of `A` and `B` is one of the cast of `A * B`. -/
instance instHasLogBoundCastRealHMulNat [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

/-- An exponent of the real sum of `A` and `B` is one of the cast of `A + B`. -/
instance instHasLogBoundCastRealHAddNat [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

/-- An exponent of the real power `A ^ B` is one of the cast of `A ^ B`. -/
instance instHasLogBoundCastRealHPowNat [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

end

/-! ### Comparing two quantities by their exponents -/

section

-- The default proof of `l < l'` first clears all hypotheses but `D`, which keeps `grind` fast.
variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']
  (h_exp : l < l' := by
    clear_aux_decl
    clear * - D
    repeat clear ‹_›
    grind (splits := 99) [D.scale_inequalities])

include D h_exp
/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F < G`. -/
protected lemma lt_of_hasLogBound : F < G :=
  calc F ≤ |F| := le_abs_self F
    _ ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    _ < exp l' := exp_lt_exp.2 h_exp
    _ ≤ G := D.hasLogLower_iff.1 inferInstance

/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F ≤ G`. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound h_exp).le

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A < B`. -/
lemma nat_lt_of_hasLogBound : A < B := cast_lt.mp (D.lt_of_hasLogBound h_exp)

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. -/
lemma nat_le_of_hasLogBound : A ≤ B := (D.nat_lt_of_hasLogBound h_exp).le

end

/-- The number `m` of lifts lies between `x^(1/2)` and `2 x^(1/2)`. -/
instance instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) :=
  .of_mem_Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) D.m_mem
    (by cases u <;> grind [D.scale_inequalities])

/-- The rank `r` lies between `x⁵` and `3 x⁵`. -/
instance instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue : HasLogBound D u D.r (5 * D.logX + (if u then 3 else 0)) :=
  .of_mem_Icc (exp (5 * D.logX)) (3 * exp (5 * D.logX)) D.r_mem
    (by cases u <;> grind [D.scale_inequalities])

/-! ### Sizes of the derived parameters -/

/-- The rank `m` is at least `10000`. -/
lemma ten_thousand_le_m : 10000 ≤ D.m := D.nat_le_of_hasLogBound

/-- `r + 1 = k + m`, as the subtraction in `k = r + 1 - m` is exact. -/
@[grind! .]
lemma r_add_one : D.r + 1 = D.k + D.m := by
  have h_le : D.m ≤ D.r + 1 := D.nat_le_of_hasLogBound
  rw [k, Nat.sub_add_cancel h_le]

/-- The rank `k = r + 1 - m` is at most the rank `r`. -/
lemma k_le_r : D.k ≤ D.r := by grind [ten_thousand_le_m]

/-- The rank `k` lies between `e⁻² x⁵` and `e³ x⁵`. -/
instance instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg : HasLogBound D u D.k (5 * D.logX + (if u then 3 else -2)) := by
  -- `k = r + 1 - m` lies between `r / 2` and `r`, since `1 ≤ m ≤ r / 2`
  have m_le : D.m ≤ (D.r / 2 : ℝ) := D.le_of_hasLogBound
  have h_mem : (D.k : ℝ) ∈ Set.Icc (D.r / 2 : ℝ) D.r := by
    grind [ten_thousand_le_m, k, cast_sub, one_le_cast]
  exact .of_mem_Icc (D.r / 2) D.r h_mem (by cases u <;> grind [D.scale_inequalities])

/-- The number `t = 5 r` lies between `x⁵` and `e⁸ x⁵`. -/
instance instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue : HasLogBound D u D.t (5 * D.logX + (if u then 8 else 0)) := by
  rw [t]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The half-gap `halfGap = r ^ 8` lies between `x⁴⁰` and `e²⁵ x⁴⁰`. -/
instance instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue : HasLogBound D u D.halfGap (40 * D.logX + (if u then 25 else 0)) := by
  rw [halfGap]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-! ### Inequalities and parities of the ranks -/

/-- The rank `k = r + 1 - m` is at least `100 m`, for the number `m` of lifts. -/
lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := D.nat_le_of_hasLogBound

/-- The rank `k = r + 1 - m` is positive. -/
@[simp]
lemma k_pos : 0 < D.k := by
  have h_one : 1 ≤ D.k := D.nat_le_of_hasLogBound
  exact h_one

/-- `k = r + 1 - m` is even, as `r` is odd and `m` is even. -/
lemma k_even : Even D.k := by grind

attribute [grind] t gap

attribute [grind =] liftWeight_eq

/-- `t = 5 r` is odd, as `r` is. -/
lemma t_odd : Odd D.t := by grind

/-- `r + 6 ≤ t`, as `t = 5 r` and `r` is a positive power of `3`. -/
lemma r_add_six_le_t : D.r + 6 ≤ D.t := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  have h_three : 3 ≤ D.r := by
    rw [hr]
    exact Nat.le_self_pow e.succ_ne_zero 3
  rw [t]
  omega

/-- The number `k + t + 1` is at most the half-gap `halfGap = r ^ 8`. -/
lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := D.nat_le_of_hasLogBound

attribute [grind! .] k_add_t_add_one_le_halfGap k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Field.ChosenPlaces
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove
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

/-- The complex conjugate of the integer `D.piMBar` of K, of norm p₀p₁, as an integer of E; the
chosen places are its prime divisors. -/
abbrev piM : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) D.piMBar)

/-- The finite place w of E is chosen: it divides the complex conjugate of the integer `D.piMBar` of
K, of norm p₀p₁. -/
def IsChosen (w : FinPlace D.E) : Prop := D.piM ∈ w.asIdeal

/-! ### The chosen places -/

/-- The product of `D.piM` and its complex conjugate is `D.M = p₀ p₁` in 𝓞_E. -/
lemma piM_mul_star : D.piM * star D.piM = D.M := by
  have h_conj : algebraMap (𝓞 P.K) (𝓞 D.E) (star D.piMBar) = D.piM :=
    RingOfIntegers.ext (map_star_CM (algebraMap P.K D.E) (D.piMBar : P.K))
  rw [star_star, ← h_conj, ← map_mul, mul_comm, D.piMBar_mul_star]
  simp [M]

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 := fun h_zero ↦ by
  simpa [h_zero, NeZero.ne] using D.piMBar_mul_star

/-- If a finite place w of E is chosen, that is, its prime ideal contains `D.piM` (an integer of E
whose product with its complex conjugate is p₀p₁), then w lies above one of the two primes
p₀ = `D.levelPrime 0`, p₁ = `D.levelPrime 1` of the data `D`. -/
lemma exists_levelPrime_mem_of_isChosen (hw : D.IsChosen w) :
    ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal := by
  -- The prime `w` contains `D.piM * star D.piM = p₀ p₁`, hence one of the two factors.
  have h_mem : D.piM * star D.piM ∈ w.asIdeal := mul_mem_right _ _ hw
  rw [piM_mul_star, M, Nat.cast_mul] at h_mem
  exact Fin.exists_fin_two.2 (w.isPrime.mem_or_mem h_mem)

/-- If a finite place w of E lies above the prime p_i = `D.levelPrime i` of the data, then its
absolute norm `w.q`, the number of elements of the residue field, equals p_i; that is, w has residue
degree one. -/
lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i :=
  q_eq_of_modEq_one (D.levelPrime_modEq_one i) hw

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite := by
  simp [IsChosen, ← dvd_span_singleton, finite_factors]

/-! ### The residue characters ω -/

/-- Let w be a chosen place of E: its prime ideal contains `D.piM`, the complex conjugate of the
integer `D.piMBar` of K of norm p₀p₁. Then the residue field at w has a complex multiplicative
character `T` of order q₂², where q₂ = `P.q₂ D.towerExp` is (q₀d)^(s+6) for s = `D.towerExp`. -/
lemma exists_mulChar_orderOf_eq_sq_of_isChosen (hw : D.IsChosen w) :
    ∃ T : MulChar (ResField w) ℂ, orderOf T = P.q₂ D.towerExp ^ 2 := by
  -- The residue field has `p_i` elements for some `i`, and `q₂ ^ 2 ∣ p_i - 1`.
  obtain ⟨i, h_mem⟩ : ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal :=
    D.exists_levelPrime_mem_of_isChosen hw
  have h_dvd : P.q₂ D.towerExp ^ 2 ∣ Fintype.card (ResField w) - 1 := by
    simpa [← Nat.card_eq_fintype_card, card_ResField, D.q_eq_levelPrime h_mem] using
      D.dvd_levelPrime_sub_one i
  exact exists_mulChar_orderOf _ h_dvd (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))

/-- A fixed complex multiplicative character of order q₂² of the residue field at a chosen place. -/
def chiMLocalRoot (h : D.IsChosen w) : MulChar (ResField w) ℂ :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen h).choose

open scoped _root_.Classical in
/-- The residue characters ω_w: at a chosen place the q₂-th power of the character
`New.Data.chiMLocalRoot` of order q₂², and trivial elsewhere. -/
def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  if h : D.IsChosen w then D.chiMLocalRoot h ^ P.q₂ D.towerExp else 1

/-- At a chosen place, ω_w = `D.chiMLocal w` is the q₂-th power of the fixed character of order
q₂². -/
lemma chiMLocal_of_isChosen (hw : D.IsChosen w) :
    D.chiMLocal w = D.chiMLocalRoot hw ^ P.q₂ D.towerExp := dite_eq_left hw

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 := dite_eq_right hw

/-- Let w be a finite place of E and ω_w = `D.chiMLocal w` the character of its residue field that
is the q₂-th power of a fixed character of order q₂² if w divides `D.piM`, and trivial otherwise.
Then ω_w(x) = 1 for every x in the residue field with x^q₁ = 1. -/
lemma chiMLocal_apply_eq_one_of_pow_q₁_eq_one {x : ResField w} (hx : x ^ D.q₁ = 1) :
    D.chiMLocal w x = 1 := by
  by_cases hw : D.IsChosen w
  · -- At a chosen place `D.chiMLocal w` is a `q₂`-th power, and `q₁ ∣ q₂`.
    have h_dvd : D.q₁ ∣ P.q₂ D.towerExp := (dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂
    have hx_pow : x ^ P.q₂ D.towerExp = 1 := by
      obtain ⟨c, hc⟩ := h_dvd
      rw [hc, pow_mul, hx, one_pow]
    calc D.chiMLocal w x = D.chiMLocalRoot hw (x ^ P.q₂ D.towerExp) := by
          rw [D.chiMLocal_of_isChosen hw, pow_apply' _ (NeZero.ne _), map_pow]
      _ = 1 := by rw [hx_pow, map_one]
  · have hx_unit : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
    rw [D.chiMLocal_eq_one_of_not_isChosen hw, one_apply hx_unit]

/-! ### The characters `chiZero` and `chiM`, and pairs -/

/-- Let γ be an element of `unitary D.E`, that is, γγ̄ = 1 in E, and suppose γ is integral over ℤ.
Then γ is a power of ζ = `P.ζ D.towerExp`, the primitive root of unity of order q₁. -/
lemma exists_zeta_pow_eq_of_isIntegral {γ : unitary D.E} (hγ : IsIntegral ℤ (γ : D.E)) :
    ∃ k : ℕ, P.ζ D.towerExp ^ k = γ := by
  have h_order : IsOfFinOrder (γ : D.E) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, pow_torsionOrder_eq_one γ hγ⟩
  exact (exists_zeta_pow_eq h_order).imp fun _ hk ↦ hk.right

/-- For every k, the product ∏_v γ_v^{w₀(v)} over the infinite places v of E is 1 at γ = ζ^k. Here
γ_v = `New.Φ v γ` is the image of γ under the complex embedding chosen at v, and
ζ = `P.ζ D.towerExp` is the primitive root of unity of order q₁ = `D.q₁` in E. The exponent
w₀(v) = `D.liftWeight 0 v` is the natural number κ(v) + r⁸, where κ(v) = `D.weight v` is a multiple
of q₁ given with the data and r⁸ = `D.halfGap` does not depend on v. -/
lemma prod_phi_zeta_pow_pow_liftWeight_zero_eq_one (k : ℕ) :
    ∏ v : D.Φ, New.Φ v (P.ζ D.towerExp ^ k) ^ D.liftWeight 0 v = 1 := by
  -- The weight `D.liftWeight 0` is `halfGap` mod `q₁` at every place, and `ζ` has norm `1` to `K`.
  have h_weight (v : D.Φ) : D.liftWeight 0 v ≡ D.halfGap [MOD D.q₁] := by
    simpa [liftWeight_eq] using (D.q₁_dvd_weight v).modEq_zero_nat.add_right D.halfGap
  have h_pow : (P.ζ D.towerExp ^ k) ^ D.q₁ = 1 := by
    rw [pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  calc _ = ∏ v : D.Φ, New.Φ v ((P.ζ D.towerExp ^ k) ^ D.halfGap) :=
        prod_congr rfl fun v _ ↦ by rw [← map_pow, pow_eq_pow_of_modEq (h_weight v) h_pow]
    _ = Algebra.norm P.K ((P.ζ D.towerExp ^ k) ^ D.halfGap) := prod_phi_eq_norm
    _ = 1 := by simp [norm_zeta_eq_one]

/-- For all natural numbers a and n there is a character μ of U(1)(𝔸), the norm-one adeles of E,
trivial on the elements coming from E, of weight v ↦ -a·w₀(v) and tame part (ω_w^n)_w: for u with
integral finite part, μ(u) = ∏_v u_v^{-a·w₀(v)} · ∏_w ω_w(u mod w)^n, over the infinite places v and
the finite places w. Here w₀(v) = `D.liftWeight 0 v` is the natural number `D.weight v + D.r ^ 8`,
and ω_w = `D.chiMLocal w` is a character of the residue field at w, of order q₂ if w divides `D.piM`
and trivial otherwise. -/
lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, HasWeight μ (fun v : InfinitePlace D.E ↦ -a * D.liftWeight 0 v)
      (D.chiMLocal ^ n) := by
  -- By `exists_hasWeight_of_prod_eq_one` it suffices that the formula of `HasWeight` gives `1` on
  -- an integer `γ` with `γ γ̄ = 1`. Such a `γ` is a root of unity, hence a power of `ζ`, and
  -- `γ ^ q₁ = 1`.
  refine exists_hasWeight_of_prod_eq_one (S := D.finite_isChosen.toFinset)
    (fun w hw ↦ by simp [D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)]) fun γ hγ ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.ζ D.towerExp ^ k = γ :=
    D.exists_zeta_pow_eq_of_isIntegral (algebraMap_mem_Ô.1 hγ)
  have hγ_pow : (γ : D.E) ^ D.q₁ = 1 := by
    rw [← hk, pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  have h_inf : ∏ v : D.Φ, New.Φ v (γ : D.E) ^ (-a * D.liftWeight 0 v : ℤ) = 1 := by
    simp_rw [mul_comm (-a : ℤ), zpow_mul, zpow_natCast, prod_zpow, ← hk,
      D.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one, one_zpow]
  rw [h_inf, one_mul]
  -- At a finite place the residue of `γ` is a `q₁`-th root of unity.
  refine prod_eq_one fun w _ ↦ ?_
  set x : ResField w := reduceAt w ⟨algebraMap D.E (𝔸f D.E) γ, hγ⟩ with x_def
  have hx : x ^ D.q₁ = 1 := by simp [x_def, ← map_pow, hγ_pow, ← OneMemClass.one_def]
  obtain ⟨u, hu⟩ : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
  rw [← hu, Pi.pow_apply, pow_apply_coe, hu, D.chiMLocal_apply_eq_one_of_pow_q₁_eq_one hx, one_pow]

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`New.Data.liftWeight`
at j = 0) and trivial tame part. -/
def chiZero : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
(`New.Data.chiMLocal`). -/
def chiM : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by
  simpa [chiZero] using (D.exists_char_hasWeight 1 0).choose_spec

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by
  simpa [chiM, Pi.zero_def] using (D.exists_char_hasWeight 0 1).choose_spec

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
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.ThetaProducts
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The normal form of theta products at non-split primes

The file treats products of theta functions at a prime `p` that is not split in `K = ℚ(√-d)`. Here
`θ` is the theta function of the CM curve, `y` the parameter `C.translatedY` of the curve, composed
with the forms `u† z`, and `E` is `K` with a root of unity adjoined.

The vectors `u` of `Eⁿ` form a resolution of the identity and are integral above `p`. The partner of
an infinite place `τ` of `E` is `-p ^ e τ`, and `Γ_e` is the coupling of the places with their
partners. Congruences modulo `π_p` between powers at a place and conjugation at its partner lead to
a normal form for `∏ θ(u_j† z) ^ m j` times an integral series in the `y(u† z)`.

## Main definitions and results

* `New.Parameters.norm_pow_sub_conj_partner_le`: for `e` in `I_p°`, modulo `π_p`, the `p ^ e`-th
  power at a place `τ` is complex conjugation at its partner `-p ^ e τ`.
* `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling`: at a non-split `p`, for a
  resolution of the identity by vectors `u` integral above `p`, the sum
  `∑ m j * (u_j† z) ^ p ^ e * (u_j† z)` is the coupling `Γ_e` modulo `π_p` for `e` in `I_p°`.
* `New.Parameters.exists_hasNormalForm`: at a non-split prime `p`, for a resolution of the identity
  by vectors `u` integral above `p`, the product `∏ θ(u_j† z) ^ m j` times an integral series in the
  `y(u† z)` has the normal form.

Notions from other files:
* `New.piPrime`, `New.piPrimeInt`: the number `π_p`, which is `√-d` if `p = d` and `p` otherwise, in
  `ℂ` and in the valuation ring (through the embedding `ιₚ : ℂ → ℂ_p`).
* `New.chiK`, `New.partnerExponents`: the character `χ_K`, with `χ_K(p) ≠ 1` at non-split `p`, and
  the set `I_p°` of exponents `e`: the odd ones if `p` is inert, all if `p = d`, none if `p` splits.
* `New.IsResolution`: the vectors `u` with multiplicities `m` satisfy `z = ∑ m j (u_j† z) u_j`,
  where `u† z = ∑ conj (τ(u_c)) z_(τ,c)`.
* `New.coupling`, `New.HasNormalForm`: `Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` with `τ'` the partner
  of `τ`, and `F(ϖ z) = W exp (c_ϖ ∑ λ_{e j} Γ_e ^ p ^ j)` with `W` integral.
-/

/-! ## Substitution of a linear form -/

section LinearForm

open _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open _root_.MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jet ℂ_[p] (monomial D 1) (g.subst (linearSeries c)) =
      jet ℂ_[p] (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field,
    -subst_rescale_eq_subst_smul]

end New

end LinearForm

/-!
## Partners of places and couplings

The congruence for powers at partners compares two ring maps on generators of `𝓞 E`. It turns the
identity `∑ m_j τ(u_{j,c}) (u_j† z) = z_(τ,c)` into the congruence for the coupling.
-/

/-!
## The normal form of products of theta functions

Each theta factor at `ϖ z` is an integral series times `exp (c_ϖ Ξ(u† z))`. Modulo `π_p` the
`p`-th power is additive, so the exponents add up to a combination of powers of the couplings.
-/

section NormalForm

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- For a series `g` without constant term, `exp (n g) = exp(g) ^ n`. -/
lemma expSubst_nsmul {σ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (n : ℕ) :
    expSubst (n • g) = expSubst g ^ n := by
  simpa using expSubst_sum (t := Finset.range n) (a := fun _ ↦ g) fun _ ↦ hg

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] {I X : Type} [Fintype I]
  [Fintype X] {μ : I → X → valRingCp p} {ϖ : ℂ_[p]}

/-- Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of
`ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read
in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`. Let `μ_i` be
integral linear forms and `v(ϖ) ≥ ρ_p = varpiValuation d p`. Then a series `H` in
`C.multiSeriesRing`, the ring of integral series in the `y(μ_i z)`, is integral at `ϖ z`: `H(ϖ z)`
is in the range of `seriesToCp`, the inclusion of series over the integers of `ℂ_p`. -/
lemma rescale_mem_range_of_mem_multiSeriesRing [PrimeSevenModEight d]
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  -- `y(ϖ w) = Y(w)` with `Y` integral, so `G(y(μ z))` at `ϖ z` is `G(Y(μ z))`.
  obtain ⟨G, rfl⟩ := hH
  obtain ⟨Y, hY⟩ : PowerSeries.rescale ϖ (taylorVia ιₚ C.translatedY) ∈ seriesToCp.range :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  have hY_zero : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  let Z (i : I) : MvPowerSeries X (valRingCp p) := PowerSeries.subst (linearSeries (μ i)) Y
  have hZ (i : I) : seriesToCp (Z i) = rescale (fun _ ↦ ϖ)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))) := by
    rw [rescale_subst_linearSeries_coe, ← hY, seriesToCp_subst (constantCoeff_linearSeries _)]
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) Y hY_zero
  refine ⟨G.subst Z, ?_⟩
  -- Scaling is a substitution, and substitutions compose.
  simp only [map_subst h_subst, hZ, rescale_eq_subst]
  rw [← subst_comp_subst_apply (C.hasSubst_translatedY_subst _) (HasSubst.smul_X _)]
  simp [Function.comp_def]

/-- Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of
order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the
embedding `ιₚ` of `ℂ`. Let `θ(ϖ z) = W exp (κ Ξ)` with integral series `W`, `Ξ` and `Ξ(0) = 0`. Then
`C.thetaProd`, the product `∏ θ(μ_i z) ^ m_i` for integral linear forms `μ_i`, is at `ϖ z` the
integral series `∏ W(μ_i z) ^ m_i` times `exp (κ ∑ m_i Ξ(μ_i z))`. -/
lemma rescale_thetaProd_eq_mul_expSubst {κ : ℂ_[p]} {W Ξ : PowerSeries (valRingCp p)}
    (hΞ : PowerSeries.constantCoeff Ξ = 0)
    (h_theta : (taylorVia ιₚ C.θ).rescale ϖ = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    (m : I → ℕ) :
    (C.thetaProd (fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) m).rescale (fun _ : X ↦ ϖ) =
      seriesToCp (∏ i : I, W.subst (linearSeries (μ i)) ^ m i) *
        expSubst (κ • seriesToCp (∑ i : I, m i • Ξ.subst (linearSeries (μ i)))) := by
  have hL (i : I) : constantCoeff (linearSeries (μ i)) = 0 := constantCoeff_linearSeries _
  have h_zero (i : I) : constantCoeff (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) = 0 := by
    simp [PowerSeries.constantCoeff_subst_eq_zero (hL i) Ξ hΞ]
  have h_factor (i : I) :
      ((taylorVia ιₚ C.θ).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))).rescale (fun _ ↦ ϖ) =
        seriesToCp (W.subst (linearSeries (μ i))) *
          expSubst (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) := by
    have h_subst : PowerSeries.HasSubst (seriesToCp (linearSeries (μ i))) :=
      .of_constantCoeff_zero (by simp [hL])
    rw [rescale_subst_linearSeries_coe, h_theta, PowerSeries.subst_mul h_subst,
      seriesToCp_subst (hL i), seriesToCp_subst (hL i), ← PowerSeries.subst_smul h_subst]
    -- It remains that substitution into an exponential is substitution into the exponent.
    exact congrArg _ (subst_expSubst (by simpa using .inr hΞ) h_subst.const)
  rw [thetaProd, map_prod, map_prod, map_sum, Finset.smul_sum, expSubst_sum fun i ↦ ?_,
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, h_factor, mul_pow, map_pow, map_nsmul, smul_comm κ, expSubst_nsmul (h_zero i)]
  · rw [map_nsmul, smul_comm κ, map_nsmul, h_zero i, smul_zero]

end CMLattice

end New

end NormalForm
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.OneCurve
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Derivatives of integral expansions

* `New.exists_monomial_max_norm_coeff`: among the integral series in the `f i`, times a fixed
  series, a monomial of degree at most `|α|` has the largest coefficient at `α`.
* `New.CMLattice.katz_divisibility_limit`: for every `n` some `g ∈ 𝒪[[y]]` has `v(g⁽ⁿ⁾(0)) ≤ γ_p n`,
  where `γ_p = 1 / (p - 1) - ρ_p`.

The least valuation of `g⁽ⁿ⁾(0)` is superadditive in `n`, by the integrality of the group law, and
the formal parameter bounds it when `n` is a power of `q_p`. We work with absolute values, so that
least valuations become greatest norms and sums become products.

## Notation

* `d` is a prime congruent to `7` mod `8` (`PrimeSevenModEight d`), and a ring homomorphism
  `ιₚ : ℂ →+* ℂ_[p]` is fixed (`PadicPlace p`).
* `C : CMLattice d` is a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of
  order two modulo `Λ` and a square root `a₁` of `12 ℘(t)`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of
  `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, carried to `ℂ_p` by the chosen map `ιₚ : ℂ →+* ℂ_[p]`.
* `C.integralSeriesRing` is `𝒪[[y]]`, the power series in `y` over the valuation ring `𝒪` of `ℂ_p`.
* `primeNorm d p` is `q_p`, the norm of a prime of `ℚ(√-d)` above `p`, and `varpiValuation d p` is
  `ρ_p = 1 / (e (q_p - 1))`, with `e` the ramification index; `gammaPrime d p` is the rate
  `γ_p = 1 / (p - 1) - ρ_p`.

## Relation to the literature

At inert primes the rate `γ_p` is that of Katz, Divisibilities, congruences, and Cartier duality.
-/

open _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` for `g` in `𝒪[[y]] = C.integralSeriesRing`; it
is `p ^ (-v)` for the least valuation `v` of these derivatives. -/
noncomputable def maxDerivNorm (n : ℕ) : ℝ :=
  sSup ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.LeastValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Least valuations of coefficients of theta products

The file bounds the least valuation `val_n(ν)` of a coefficient of degree `ν` in a product
`∏ (H_c Θ)(z_c)` over `n` copies of the variables.

The imported notions used in the statements are:

* `CMLattice d`: a lattice in `ℂ`, with a marked point `t` of order two and normalized at `t`, that
  is stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`. The results that need `d` to be a
  prime with `d ≡ 7 (mod 8)` assume `PrimeSevenModEight d`. Its function `C.θ` is the twisted
  translate by `t` of the sigma function with value `1` at `0`, and `C.translatedY` is an affine
  combination of `℘'(z + t)` and `℘(z + t)`.
* `PadicPlace p`: a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`. By `taylorVia ιₚ f` is meant the Taylor
  series of `f` at `0` with `ιₚ` applied to the coefficients.
* `C.thetaProd μ m`: the series `Θ = ∏ θ(μ_j z) ^ m j`, where `θ` is the Taylor series of `C.θ`
  and the `μ_j` are linear forms over `ℂ_p`.
* `C.multiSeriesRing μ`: the ring of integral power series in the series `y(μ_j z)`, where `y` is
  the Taylor series of `C.translatedY`.
* `varpiValuation d p`: the number `ρ_p`, equal to `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)`
  when `p` is split, inert, ramified in `ℚ(√-d)`. A scaling of valuation at least `ρ_p` makes the
  series in `y` integral.
* `gammaPrime d p`: the rate `γ_p = 1 / (p - 1) - ρ_p`.

## Main definitions and results

* `New.CMLattice.LeastValLE`: the relation `val_n(ν) ≤ r` for the least valuation of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables.
* `New.CMLattice.LeastValLE.add`, `New.CMLattice.leastValLE_of_copySubst`: the two rules, for
  products and for integral substitutions.
* `New.CMLattice.scaledThetaProd`: the product `∏ Θ(δ_c z)` of scaled copies of `Θ`.
* `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one`: six scaled copies of `Θ` multiply to a unit
  of the ring of integral series in the `y(μ_j z)`.
* `New.CMLattice.leastValLE_of_unit_coefficients`, `New.CMLattice.leastValLE_zero_of_span`: two
  bounds for `val₆` in all degrees, when one form has unit coefficients and when integral
  combinations of the forms give the coordinates up to a unit.
-/

/-!
## Least valuations of coefficients of theta products

For suitable scales in `ℤ_p` whose squares add up to zero, the product of six scaled copies of `Θ`
is a unit of the ring of integral series in the `y(μ_j z)`.
-/

section LeastValuation

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

namespace New

namespace CMLattice

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]

/-- The relation `val_n(ν) ≤ r`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)`
over `n` copies `z_c` of the variables has valuation at most `r`. Here `C : CMLattice d` is a
lattice in `ℂ` with a marked point `t` of order two, which is stable under the integers of
`ℚ(√-d)` if `d ≠ 0`. The series `Θ = ∏ θ(μ_j z) ^ m j` is `C.thetaProd μ m`, the
`H_c` are integral series in the `y(μ_j z)`, and `θ`, `y` are the Taylor series of `C.θ` (the
normalized sigma function translated by `t`) and `C.translatedY` (a combination of the Weierstrass
functions at `z + t`), read in `ℂ_p` through the place `ιₚ` of `PadicPlace p`. A coefficient of the
product is the product of one coefficient of each factor. -/
def LeastValLE (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) (n : ℕ) (ν : X →₀ ℕ) (r : ℝ) :
    Prop :=
  ∃ H : Fin n → MvPowerSeries X ℂ_[p], (∀ c : Fin n, H c ∈ C.multiSeriesRing μ) ∧
    ∃ α : Fin n → X →₀ ℕ, ∑ c : Fin n, α c = ν ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c) (H c * C.thetaProd μ m)‖

/-- The product `∏ Θ(δ_c z)` of copies of `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` scaled by
`p`-adic integers `δ_c`, where `θ` is the Taylor series of the theta function `C.θ`, read in `ℂ_p`,
and the `μ_j z` are linear forms. -/
noncomputable def scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) : MvPowerSeries X ℂ_[p] :=
  ∏ c : Fin n, (C.thetaProd μ m).rescale fun _ : X ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)

end CMLattice

end New

end LeastValuation
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.JetIntegrality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coeff_subst_linearSeries _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_subst_linearSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of jets of theta products and stability of standard data

This file proves two facts. Let `μ_i` be linear forms that are `d` times integral forms, and let `y`
be the parameter described below. Then the derivatives at `0` of a product of series `θ(μ_i z)`,
times an integral series in the `y(μ_i z)`, are integral.
Standard data of level `δ` are stable under the Heisenberg operators of finite points that `δ`
makes integral above `p`, and under the Weil operators of finite points that are integral above
`p`. An element of `ℂ_[p]` is integral if its norm is at most `1`.

* `New.jet`: the pairing `(Q(∂) F)(0)` of a polynomial `Q` with a power series `F`.
* `New.taylorVia ιₚ C.θ`: the Taylor series at `0` of the function `θ` of the CM lattice `C`, with
  coefficients sent to `ℂ_[p]` by `ιₚ`; and `New.linearSeries c`, the linear form `∑ c_x z_x`.
* `New.CMLattice.multiSeriesRing`: the integral power series in the `y(μ_i z)`, where the parameter
  `y` is the Taylor series of `C.translatedY`.
* `New.Parameters.integralAfter δ S`: the finite adelic vectors `x` with `δ x` integral at the
  places in `S`.
* `New.Parameters.standardData V δ`: the module over `New.embValRing` spanned by the translates of
  the integral vacuum by the points that `δ` makes integral above `p`.

## Main definitions and results

* `New.CMLattice.jetRing`: the ring generated by the integral series in the `y(μ_i z)` and by the
  `θ(μ_i z)` and `(-log θ)'(μ_i z)`.
* `New.Parameters.finHeisenbergOp_mem_standardData`: standard data of level `δ` are stable under the
  Heisenberg operators of finite points that `δ` makes integral above `p`.
* `New.Parameters.omega_mem_standardData`: they are stable under the Weil operators of finite
  points integral above `p`.
-/

/-!
## Integrality of the derivatives of products of copies of `θ`

The series of `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` lies in the ring
`New.CMLattice.jetRing`.
-/

section ProductJetIntegrality

open _root_.MvPowerSeries

namespace New

/-- Let `S` be a ring of power series that is preserved by partial derivatives and whose elements
have integral constant terms, and let `φ : R →+* ℂ_[p]` have integral values. Then the jet
`(φ(Q)(∂) F)(0)` is integral for `F` in `S` and every polynomial `Q` over `R`. -/
lemma norm_jet_le_one_of_pderiv_mem {p : ℕ} [Fact p.Prime] {X : Type}
    {S : Subring (MvPowerSeries X ℂ_[p])} (h_const : ∀ F ∈ S, ‖constantCoeff F‖ ≤ 1)
    (h_deriv : ∀ F ∈ S, ∀ x : X, _root_.MvPowerSeries.pderiv _ x F ∈ S)
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R)
    {F : MvPowerSeries X ℂ_[p]} (hF : F ∈ S) : ‖jet ℂ_[p] (Q.map φ) F‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C a =>
    simpa [← MvPolynomial.monomial_zero', jet_monomial] using
      (mul_le_of_le_one_left (norm_nonneg _) (hφ a)).trans (h_const F hF)
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hQ hF) (hQ' hF))
  | mul_X Q x hQ =>
    rw [map_mul, MvPolynomial.map_X, jet_mul_X]
    exact hQ (h_deriv F hF x)

namespace CMLattice

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [Fintype X]
  {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`, and fix a
`p`-adic place `ιₚ` of `ℂ`. Let `θ` be the twisted translate of the sigma function of `C` by `t`,
normalised to `θ(0) = 1`, and let `g = -log θ` (`negLogTheta`), a power series over `ℂ_[p]`. Let `y`
be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of the function `C.translatedY`. Then
`d g''` lies in `integralSeriesRing`, the ring of power series in `y` with coefficients of norm at
most `1`. -/
lemma smul_derivative_derivative_negLogTheta_mem [PrimeSevenModEight d] :
    (d : ℂ_[p]) • PowerSeries.derivative _ (PowerSeries.derivative _ C.negLogTheta) ∈
      C.integralSeriesRing := by
  -- Multiplication by `√-d` maps the lattice to itself, so `√-d` is integral.
  have h_sqrt : ‖ιₚ (.I * √d)‖ ≤ 1 :=
    C.norm_le_one_of_mapsTo_lattice (C.mul_mem_of_quadInt (I_mul_sqrt_mem_quadInt d))
  have hd : (d : ℂ_[p]) = -ιₚ (.I * √d) * ιₚ (.I * √d) := by
    rw [neg_mul, ← sq, map_I_mul_sqrt_sq, neg_neg]
  have h_const : ‖(d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)‖ ≤ 1 := by
    rw [hd, mul_assoc, norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) h_sqrt).trans
      C.norm_sqrt_mul_coeff_two_negLogTheta_le_one
  have h_eq : (d : ℂ_[p]) •
      PowerSeries.derivative _ (PowerSeries.derivative _ C.negLogTheta) =
        ((d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)) • (1 : PowerSeries ℂ_[p]) +
          (d : ℂ_[p]) • taylorVia ιₚ C.translatedX := by
    simp [derivative_derivative_negLogTheta, PowerSeries.smul_eq_C_mul]
  rw [h_eq]
  exact add_mem (C.isSeriesGenerator_translatedY.smul_mem h_const (one_mem _))
    (C.isSeriesGenerator_translatedY.smul_mem (IsUltrametricDist.norm_natCast_le_one _ d)
      C.taylorVia_translatedX_mem_integralSeriesRing)

/-- For a family of linear forms `μ_i`, the ring generated by `multiSeriesRing`, the integral power
series in the `y(μ_i z)`, and by the `θ(μ_i z)` and `g'(μ_i z)`, where `g = -log θ`. Here `y` is the
Taylor series of `C.translatedY`, the function `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2` for the
`2`-torsion point `t` of `C` and the square root `a₁` of `12 ℘(t)`. -/
noncomputable def jetRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  .closure (C.multiSeriesRing μ ∪
    (Set.range fun i : I ↦ (taylorVia ιₚ C.θ).subst (linearSeries (μ i))) ∪
    Set.range fun i : I ↦ (PowerSeries.derivative _ C.negLogTheta).subst (linearSeries (μ i)))

section Generators

variable {μ : I → X → ℂ_[p]} {F : MvPowerSeries X ℂ_[p]}

/-- The integral series in the `y(μ_i z)` lie in `jetRing`. -/
lemma mem_jetRing_of_mem_multiSeriesRing (hF : F ∈ C.multiSeriesRing μ) : F ∈ C.jetRing μ :=
  Subring.subset_closure (.inl (.inl hF))

/-- The series `θ(μ_i z)` lies in `jetRing`. -/
lemma theta_mem_jetRing (i : I) :
    (taylorVia ιₚ C.θ).subst (linearSeries (μ i)) ∈ C.jetRing μ :=
  Subring.subset_closure (.inl (.inr ⟨i, rfl⟩))

/-- The series `g'(μ_i z)`, where `g = -log θ`, lies in `jetRing`. -/
lemma derivative_negLogTheta_mem_jetRing (i : I) :
    (PowerSeries.derivative _ C.negLogTheta).subst (linearSeries (μ i)) ∈ C.jetRing μ :=
  Subring.subset_closure (.inr ⟨i, rfl⟩)

/-- The ring `jetRing` is stable under multiplication by integral constants. -/
lemma smul_mem_jetRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hF : F ∈ C.jetRing μ) :
    c • F ∈ C.jetRing μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C.mem_jetRing_of_mem_multiSeriesRing (C.C_mem_multiSeriesRing hc)) hF

/-- The product `∏ θ(μ_i z) ^ m i` lies in `jetRing`. -/
lemma thetaProd_mem_jetRing (m : I → ℕ) : C.thetaProd μ m ∈ C.jetRing μ :=
  prod_mem fun i _ ↦ pow_mem (C.theta_mem_jetRing i) (m i)

end Generators

/-- Let `C` be a CM lattice, and let `θ` and `y` be the Taylor series at `0` of `C.θ` and of
`C.translatedY`, read in `ℂ_[p]` through `ιₚ`. Let `μ_i z = ∑ μ i x * z_x` be linear forms, for
`i : I` and `x : X`. The ring `C.jetRing μ` is generated by the integral power series in the
`y(μ_i z)` and by the `θ(μ_i z)` and `(-log θ)'(μ_i z)`. Its elements have constant term of norm at
most `1`, because `y(0) = 0`, `θ(0) = 1` and `(-log θ)'(0) = 0`. -/
lemma norm_constantCoeff_le_of_mem_jetRing {μ : I → X → ℂ_[p]} {F : MvPowerSeries X ℂ_[p]}
    (hF : F ∈ C.jetRing μ) : ‖constantCoeff F‖ ≤ 1 := by
  suffices h_le : C.jetRing μ ≤ (valRingCp p).comap constantCoeff from h_le hF
  rw [jetRing, Subring.closure_le]
  rintro G ((hG | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact C.norm_constantCoeff_le_of_mem_multiSeriesRing hG
  · simp [constantCoeff_subst_of_constantCoeff_eq_zero, constantCoeff_linearSeries]
  · -- The constant term of `g'` is the coefficient of `z` in `g`, which vanishes.
    simp [constantCoeff_subst_of_constantCoeff_eq_zero, constantCoeff_linearSeries,
      PowerSeries.coeff_derivative,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_one_negLogTheta]

variable [PrimeSevenModEight d]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let the
linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with coefficients of norm at most `1`. If `F`
lies in `jetRing`, then so does each partial derivative `pderiv x F`. -/
lemma pderiv_mem_jetRing {F : MvPowerSeries X ℂ_[p]} {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (hF : F ∈ C.jetRing ((d : ℂ_[p]) • ν)) (x : X) :
    _root_.MvPowerSeries.pderiv _ x F ∈ C.jetRing ((d : ℂ_[p]) • ν) := by
  set μ : I → X → ℂ_[p] := (d : ℂ_[p]) • ν
  have hμ (i : I) (x : X) : μ i x = ν i x * d := mul_comm _ _
  have h_int (i : I) (x : X) : ‖μ i x‖ ≤ 1 := by
    simpa [hμ] using (mul_le_of_le_one_left (norm_nonneg _) (hν i x)).trans
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] d)
  induction hF using Subring.closure_induction with
  | mem G hG =>
    obtain (hG | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hG
    · exact C.mem_jetRing_of_mem_multiSeriesRing (C.pderiv_mem_multiSeriesRing h_int hG x)
    · -- With `g = -log θ` one has `θ' = -θ g'`.
      have h_eq : _root_.MvPowerSeries.pderiv _ x ((taylorVia ιₚ C.θ).subst (linearSeries (μ i))) =
          μ i x • -((taylorVia ιₚ C.θ).subst (linearSeries (μ i)) *
            (PowerSeries.derivative _ C.negLogTheta).subst (linearSeries (μ i))) := by
        rw [pderiv_subst_linearSeries, derivative_taylorVia_theta,
          ← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), map_neg, map_mul]
      rw [h_eq]
      exact C.smul_mem_jetRing (h_int i x)
        (neg_mem (mul_mem (C.theta_mem_jetRing i) (C.derivative_negLogTheta_mem_jetRing i)))
    · -- The derivative is `ν_i x` times `(d g'')(μ_i z)`: the factor `d` of the linear form clears
      -- the denominator of `g''`.
      rw [pderiv_subst_linearSeries, hμ i x, mul_smul,
        ← PowerSeries.subst_smul (hasSubst_linearSeries _)]
      exact C.smul_mem_jetRing (hν i x) (C.mem_jetRing_of_mem_multiSeriesRing
        (subst_mem_multiSeriesRing μ C.smul_derivative_derivative_negLogTheta_mem i))
  | zero => simp
  | one => simp
  | add G G' _ _ hG hG' => simpa using add_mem hG hG'
  | neg G _ hG => simpa using neg_mem hG
  | mul G G' hG_mem hG'_mem hG hG' =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hG_mem hG') (mul_mem hG'_mem hG)

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let `θ` and
`y` be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of `C.θ` and of `C.translatedY`. Let
the linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with integral coefficients, and let `H` be
an integral series in the `y(μ_i z)`. If `φ : R →+* ℂ_[p]` has integral values, then the jet
`(φ(Q)(∂) F)(0)` of `F = (∏ θ(μ_i z) ^ m i) ^ N * H` is integral for every polynomial `Q` over
`R`. -/
lemma norm_jet_thetaProd_pow_mul_le_one {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (m : I → ℕ) (N : ℕ)
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing ((d : ℂ_[p]) • ν))
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R) :
    ‖jet ℂ_[p] (Q.map φ) (C.thetaProd ((d : ℂ_[p]) • ν) m ^ N * H)‖ ≤ 1 :=
  norm_jet_le_one_of_pderiv_mem (fun _ ↦ C.norm_constantCoeff_le_of_mem_jetRing)
    (fun _ ↦ C.pderiv_mem_jetRing hν) hφ Q
    (mul_mem (pow_mem (C.thetaProd_mem_jetRing m) N) (C.mem_jetRing_of_mem_multiSeriesRing hH))

end CMLattice

end New

end ProductJetIntegrality

/-! ## Stability of standard data -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.StandardDataProducts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coeff_subst_linearSeries _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_subst_linearSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard data as products of theta functions of the curve

* `New.IsTightFrame.isResolution`: a tight frame of length `b²` gives a resolution of the identity
  on `Eⁿ`.
* `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`: a product of translates of `θ` by
  `δ`-division points, taken at `δ̄ z`, is a power of a product of copies of `θ` times an integral
  series.
* `New.Parameters.exists_isVacuumExpansion`: the integral vacuum is an integral combination of
  translates of a vector whose theta function is a product of copies of `θ` along a tight frame;
  `New.Parameters.IsVacuumExpansion` collects the properties of this expansion.
* `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`: the theta function of standard data of
  level `δ ≠ 0`, taken at `δ̄ (√(2π / √d) / Ω₀) z` with `d` and `Ω₀` as below, is the power `δ δ̄`
  of the product of `θ` along a resolution of the identity times an integral series in the
  parameters of these copies.

Standard data are integral combinations of translates of the integral vacuum. The proof has three
steps. Fourier inversion writes the integral vacuum through the translates of one product of copies
of `θ`, with a denominator prime to `p`. A translate of this product is a product of translates.
Each translated factor falls under the integrality principle on one curve.

Notions from other files:
* `finiteImage x` is the finite adelic vector `α⁻¹ x` of a rational vector `x`, where `α` is the
  idele of the Weil data of `E`; its coordinates lie in `Ô E` exactly when those of `x` lie in the
  lattice `𝔞₀ = E ∩ α Ô`.
* `V.ϱ (finVec x)` is the Heisenberg translation of `𝒮 V` by the finite adelic vector `α x`, called
  the translation by `x` below, and `V.finHeisenbergOp x` is this translation times a root of unity.
* `intVacuum V`, the integral vacuum, is the vacuum `V.vacElem` (a Gaussian times the signed
  indicator of the standard lattice) times a fixed power of the vacuum scale of the parameters.
* `daggerForms u` are the linear forms `u_j† z` read in `ℂ_p`, and `C.thetaProd μ m` is the product
  `∏ θ(μ_j z) ^ m j` of copies of the theta function of the curve `C`.
* `V.jetSeries c f` is the Taylor series of the theta function of `f` in Fock's coordinates, taken
  at `c z`. Here `P.areaScale` is the number `√(2π / √d)`, where `K = ℚ(√-d)`, and `P.cmPeriod` is
  the fixed period `Ω₀` of `K`: the lattice of the curve `P.cmCurve` is `Ω₀ 𝓞_K`. The factor
  `P.areaScale / P.cmPeriod` passes from Fock's coordinates to those of the curve
  `ℂ / cmPeriod 𝓞_K`.
* `finiteImage id a ∈ Ô E` says that the element `a` of `E` lies in `𝔞₀`; `Φ τ` is the complex
  embedding of the infinite place `τ` in the CM type.
* `IsTightFrame w m M` says that the `w i` lie in `𝔞₀` and that the matrix
  `(∑ m i τ(w i) conj σ(w i))`, indexed by infinite places `τ` and `σ`, is `M` times the identity.
  The number `M` is called the length of the frame.
* `V : Space E n ε` is a hermitian space of rank `n` with signs `ε` at the infinite places, together
  with an adelic point, `𝒮 V` is its Weil model, `V.θ` the theta functional on it, and
  `V.finitePart` the span of the images of the vacuum under the operators `V.finHeisenbergOp x`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` read in `ℂ_p`, and `linearSeries μ` the linear
  form `μ` as a power series. `C.twistedTranslate k a f` is the translate of `f`, of weight `k`, by
  `a` times the factor that keeps it a theta function.
-/

open _root_.NumberField _root_.ComplexConjugate

namespace New

/-- Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the
integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. Write `T_y` for the twisted
translation `C.twistedTranslate 1 y`, whose degree `1` is that of the theta function `θ` of `C`. If
`δ y_i` is a period of `C` for every `i`, the product of the `(T_{y_i} θ)(δ̄ z_i)` along linear
forms `z_i = μ_i z` is `∏ θ(z_i) ^ N` times an integral series in the parameters at the `z_i`, an
element of `C.multiSeriesRing μ`. -/
lemma CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p])
    {δ : ℂ} {N : ℕ} (hδ : δ ∈ quadInt d) (hδ_ne : δ ≠ 0) (hN : δ * conj δ = N) {y : I → ℂ}
    (hy : ∀ i : I, δ * y i ∈ C.Λ) :
    ∃ H ∈ C.multiSeriesRing μ,
      ∏ i : I, (taylorVia ιₚ (C.twistedTranslate 1 (y i) C.θ)).subst
        (linearSeries (ιₚ (conj δ) • μ i)) = C.thetaProd μ (fun _ : I ↦ N) * H := by
  have h_isogeny : C.IsIsogeny C.periodPair (conj δ) N :=
    ⟨fun _ hx ↦ C.mul_mem_of_quadInt (conj_mem_quadInt hδ) hx, by simp [← hN, mul_comm]⟩
  -- On one curve the `i`-th factor, as a series in `z_i`, is `θ ^ N` times an integral series.
  choose u hu h_factor using fun i : I ↦ C.exists_rescale_twistedTranslate_eq_theta_pow_mul (p := p)
    h_isogeny hδ_ne (hy i)
  refine ⟨∏ i : I, (u i).subst (linearSeries (μ i)),
    prod_mem fun i _ ↦ subst_mem_multiSeriesRing μ (hu i) i, ?_⟩
  rw [CMLattice.thetaProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h_smul : linearSeries (ιₚ (conj δ) • μ i) = ιₚ (conj δ) • linearSeries (μ i) := by
    simp [linearSeries, Finset.smul_sum, mul_smul]
  rw [h_smul, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _), h_factor,
    PowerSeries.subst_mul (hasSubst_linearSeries _),
    PowerSeries.subst_pow (hasSubst_linearSeries _)]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove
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

/-- The level `N` is prime. -/
instance instFactPrimeN : Fact D.N.Prime := ⟨D.N_prime⟩

/-! ### Tame characters and twists -/

/-- A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. The
places of Q have norm prime to M N, with M = `D.M` and N the level, and Q is disjoint from its
conjugate. -/
structure TameChar where
  /-- The automorphic character `ϑ` of `U(1)(𝔸)`. -/
  toAutChar : AutChar D.E
  /-- The modulus: a finite set of finite places of `E`. -/
  Q : Finset (New.FinPlace D.E)
  /-- The tame part: one character of the residue field at each finite place. -/
  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ
  /-- The character has weight `0` and tame part `tamePart`. -/
  hasWeight : toAutChar.HasWeight 0 tamePart
  /-- The tame part is trivial outside `Q`. -/
  tamePart_eq_one : ∀ w ∉ Q, tamePart w = 1
  /-- `Q` is disjoint from its complex conjugate. -/
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  /-- The places of `Q` have norm prime to `M N`, where `M = D.M` and `N` is the level. -/
  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.q)

/-! ### The characters of the lifts -/

/-- The character μ_j⁰ = μ♭(υ^{−Δ}χ)^j of U(1)(𝔸). Here μ♭ = `D.chiZero` has weight −κ₀ and trivial
tame part, χ = `D.chiM` has weight 0 and tame part `D.chiMLocal`, υ is the restricted splitting
character `New.WeilData.upsilonU1` and Δ = `D.gap` is the gap. -/
def untwistedLiftChar (j : ℕ) : AutChar D.E := D.chiZero * (upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ j

/-- The character μ_j⁰ = `D.untwistedLiftChar j` of U(1)(𝔸), for the field E = `D.E`, has weight
−κ_j and tame part ω^j (`HasWeight`): almost all ω_w^j are trivial, and μ_j⁰(u) = ∏_v
u_v^{−κ_j(v)} · ∏_w ω_w^j(u mod w) whenever u has integral finite part, with v running over the
infinite places `InfinitePlace D.E` and w over the finite places of E. Here
κ_j = `D.liftWeight j` = κ₀ + jΔ for the gap Δ = `D.gap`, and μ_j⁰ = μ♭(υ^{−Δ}χ)^j, where
μ♭ = `D.chiZero` has weight −κ₀ and trivial tame part, υ = `upsilonU1` has weight 1 and trivial tame
part, and χ = `D.chiM` has weight 0 and tame part ω = `D.chiMLocal`, a family of characters ω_w of
the residue fields. -/
lemma untwistedLiftChar_hasWeight (j : ℕ) :
    (D.untwistedLiftChar j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.chiMLocal ^ (j : ℤ)) := by
  -- weights add and tame parts multiply
  have h_step : (upsilonU1 ^ (-D.gap : ℤ) * D.chiM).HasWeight (fun _ ↦ -D.gap) D.chiMLocal := by
    simpa only [add_zero, one_mul] using (hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul
      D.chiM_hasWeight
  have h_weight : (fun v : InfinitePlace D.E ↦ (-D.liftWeight j v : ℤ)) =
      (fun v : InfinitePlace D.E ↦ (-D.liftWeight 0 v : ℤ)) + (j : ℤ) • fun _ ↦ (-D.gap : ℤ) :=
    funext fun v ↦ by simp [liftWeight_eq, add_comm, add_left_comm]
  rw [h_weight, untwistedLiftChar, ← zpow_natCast]
  simpa only [one_mul] using D.chiZero_hasWeight.mul (h_step.zpow j)

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). -/
def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.untwistedLiftChar j * ϑ.toAutChar

/-- The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and
ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. -/
def liftTamePart (ϑ : D.TameChar) (j : ℕ) : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

/-- For a tame character ϑ, the character μ_j⁰ϑ = `D.liftChar ϑ j` has weight −κ_j, with
κ_j = `D.liftWeight j`, and tame part `D.liftTamePart ϑ j`, the product of `D.chiMLocal ^ j` and
`ϑ.tamePart`. -/
instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  simpa only [liftChar, liftTamePart, add_zero] using (D.untwistedLiftChar_hasWeight j).mul
    ϑ.hasWeight

end Level

/-! ## Powers of tame characters and m-fold twists -/

section MFoldTwists

variable {P : Parameters} (D : Data P)

/-- For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and
tame part `ϑ.tamePart ^ n`. -/
def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  tamePart := ϑ.tamePart ^ n
  hasWeight := by simpa only [zpow_natCast, smul_zero] using ϑ.hasWeight.zpow n
  tamePart_eq_one w hw := by rw [Pi.pow_apply, ϑ.tamePart_eq_one w hw, one_pow]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
lift j of a chain. -/
abbrev chainChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.liftChar (ϑ.pow j) j

end MFoldTwists

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LabelsAndIndexTypes
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero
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

/-- The disjoint union of S and j copies of T, the index type of Y_j. -/
@[instance_reducible]
def BlockIndex (S T : Type) : ℕ → Type
  | 0 => S
  | j + 1 => BlockIndex S T j ⊕ T

/-- The inclusion of the first block S into the union of S and j copies of T. -/
def BlockIndex.firstBlock : ∀ j : ℕ, S ↪ BlockIndex S T j
  | 0 => Function.Embedding.refl S
  | j + 1 => (firstBlock j).trans Function.Embedding.inl

/-- If `S` is in bijection with `α`, then `BlockIndex S T j` is in bijection with
`α ⊕ Fin j × T`. -/
lemma BlockIndex.nonempty_equiv_sum {S T α : Type} (ν : S ≃ α) (j : ℕ) :
    Nonempty (BlockIndex S T j ≃ α ⊕ Fin j × T) := by
  induction j with
  | zero => exact ⟨ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm⟩
  | succ j ih =>
    obtain ⟨e⟩ := ih
    -- The last copy of `T` becomes the block with the number `j`.
    let split_last : (Fin j × T) ⊕ T ≃ Fin (j + 1) × T :=
      calc (Fin j × T) ⊕ T ≃ (Fin j × T) ⊕ (Fin 1 × T) :=
            Equiv.sumCongr (.refl _) (Equiv.uniqueProd T (Fin 1)).symm
        _ ≃ (Fin j ⊕ Fin 1) × T := (Equiv.sumProdDistrib (Fin j) (Fin 1) T).symm
        _ ≃ Fin (j + 1) × T := finSumFinEquiv.prodCongr (.refl T)
    exact ⟨calc BlockIndex S T j ⊕ T ≃ (α ⊕ Fin j × T) ⊕ T := e.sumCongr (.refl T)
      _ ≃ α ⊕ (Fin j × T) ⊕ T := Equiv.sumAssoc α (Fin j × T) T
      _ ≃ α ⊕ Fin (j + 1) × T := Equiv.sumCongr (.refl α) split_last⟩

/-- A bijection from `BlockIndex S T j`, the union of `S` and `j` copies of `T`, to
`α ⊕ Fin j × T`, for a bijection `ν : S ≃ α`. For `j = 0` it is given by `ν`
(`New.BlockIndex.equivSum_zero_apply`); for `j > 0` it is an arbitrary such bijection, chosen from
`New.BlockIndex.nonempty_equiv_sum`, and need not respect the blocks. -/
def BlockIndex.equivSum (ν : S ≃ α) : (j : ℕ) → BlockIndex S T j ≃ α ⊕ Fin j × T
  | 0 => ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm
  | j + 1 => (nonempty_equiv_sum ν (j + 1)).some

variable [Fintype S] [Fintype T]

/-- The index type `BlockIndex S T j` is finite. -/
instance instFintypeBlockIndex : ∀ j : ℕ, Fintype (BlockIndex S T j)
  | 0 => ‹Fintype S›
  | j + 1 => @instFintypeSum (BlockIndex S T j) T (instFintypeBlockIndex j) ‹Fintype T›

/-- The union of `S` and `j` copies of `T` has `|S| + j |T|` elements. -/
@[simp]
lemma BlockIndex.card {S T : Type} [Fintype S] [Fintype T] (j : ℕ) :
    card (BlockIndex S T j) = card S + j * card T := by
  simp [card_congr (equivSum (.refl S) j)]

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### Index types -/

/-- The number ϱ = ⌊m/2⌋ − 1 of hyperbolic planes of Y₀, where m is the number of lifts. -/
def ϱ : ℕ := D.m / 2 - 1

/-- The basis indices of X_j other than the last: a set with n_j − 1 elements. -/
abbrev InitIndex : Type := Fin (D.n j - 1)

/-- The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
vector. -/
abbrev X : Type := D.InitIndex j ⊕ Unit

/-- The shape of Y₀: ϱ = `New.Data.ϱ` hyperbolic planes, the basis indices of X₀, and the last
of them as distinguished index. -/
abbrev shape : Shape where
  ϱ := D.ϱ
  κ := D.X 0
  k₀ := Sum.inr ()

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
@[reducible]
def RowIndex : Type := D.shape.BesselIndex
  deriving DecidableEq, Fintype

/-! ### Parameters and signs -/

/-! ### The finite group and the good idempotent -/

end Data

end New

end IndexTypes

/-! ## Centrality of e₀ and hyperplane sums -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Weights
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, weights and lift diagrams of the definite spaces

A weight is given by its last entry and by the number of columns of each height of its Young diagram
at each infinite place of `E`. This file fixes the weights on the spaces `X_j` and `Y_m`. It defines
the Harish-Chandra parameters of the `X_j` and of `Y_m` in decreasing order, the highest weights
`μ(X_j)` and `μ(Y_m)`, and the diagrams of the lifts between the `X_j`. It computes the columns and
bounds the rows of these diagrams, and it shows that `μ(X_m)` and `μ(Y_m)` interlace. It also
computes `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|·|` is the sum of the entries.

## Main definitions and results

* `New.Data.columnCount`, `New.Data.lastEntry`: the columns and the last entry of the weight on
  `X_j`.
* `New.Data.keptColumns`, `New.Data.columnsY`: the columns of the weight on `Y_m`, obtained by
  branching.
* `New.Data.paramX`, `New.Data.weightX`, `New.Data.liftDiagram`: the doubled parameters and the
  weights of the `X_j`, and the diagrams of the lifts.
* `New.Data.weightX_eq`, `New.Data.weightY_eq`: the weights in terms of their columns.
* `New.Data.branchExponent_eq`: the formula for `n_τ`.

Notions from other files:
* `New.Data`: data `D` for parameters `P : New.Parameters`. They give a CM field `E`, the number
  `m = D.m` of lifts and a rank `r = D.r`. From these come `k = D.k = r + 1 - m`, `t = D.t = 5 r`,
  the ranks `n_j = D.n j = k + j (t + 1)` and the gap `Δ = D.gap = 2 * D.halfGap = 2 r ^ 8`.
* `X_j`, `Y_m`: the standard definite hermitian spaces over `E` of ranks `n_j` and `n_m - 1`. Lift
  `j + 1` is the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Branching is the
  restriction of representations from `U(X_m)` to `U(Y_m)`. This file has only their weights.
* `New.Data.Φ`: the set of infinite places of `E`.
* `New.Data.a`, `New.Data.aPlaces`: the integer `a = x b`, for the scales `x` and `b` of the data,
  and the set of `a`-places, the places `≡ 1` modulo `P.q₀`.
* `New.Data.liftWeight`: the weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at `σ`, with `κ = D.weight`. It is
  not to be confused with the column count `New.Data.columnCount`.
* `New.Data.targetParameter`: the sequence `λ^Y = (k/2 - 1, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at a
  place, where `κ_{i - 1/2} = κ_i - Δ / 2`.
-/

noncomputable section

/-! ## The column diagrams of the weights -/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j`
of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`. For
`h = 1` it is `D.a` at the places in `D.aPlaces` and `0` elsewhere; for `h = k ≠ 1` it is
`κ_1(τ) − ⌊(k + t + 1) / 2⌋`, with `κ_1(τ) = D.liftWeight 1 τ`; for `h > k` with `h ≡ k` mod `t + 1`
it is the gap `D.gap` minus `t + 1`; else it is `0`. Subtraction is that of natural numbers. -/
def columnCount (τ : D.Φ) (h : ℕ) : ℕ :=
  if h = 1 then
    (if τ ∈ D.aPlaces then D.a else 0)
  else if h = D.k then
    D.liftWeight 1 τ - (D.k + D.t + 1) / 2
  else if D.k < h ∧ D.t + 1 ∣ h - D.k then D.gap - (D.t + 1) else 0

/-- The last entry of the weight on `X_j` at the place `τ` (see `weightX_eq`): it is `0` for
`j = 0`, else `⌊n_{j−1} / 2⌋ − κ_j(τ)`, with `n_j = D.n j` the rank `k + j (t + 1)` and
`κ_j(τ) = D.liftWeight j τ`. -/
def lastEntry (j : ℕ) (τ : D.Φ) : ℤ := if j = 0 then 0 else (D.n (j - 1) / 2 - D.liftWeight j τ : ℤ)

end New.Data

/-!
## Parameters, weights and lift diagrams of the definite spaces

Parameters are doubled, so that they are integers; weights are not doubled. Entries and rows are
numbered from `0`.
-/

section Diagrams

open _root_.GRHReadable.Finset _root_.Finset

namespace New

namespace Data

variable {P : Parameters} (D : Data P)

lemma k_le_n (j : ℕ) : D.k ≤ D.n j := by simp [n]

/-! ### The parameters and weights of the spaces `X_j` -/

/-- The number `a_τ`: it is `a` at the places in `D.aPlaces` (the `a`-places) and `0` elsewhere. -/
def firstRowExcess (τ : D.Φ) : ℕ := if τ ∈ D.aPlaces then D.a else 0

/-! ### The columns and rows of the diagrams -/

lemma one_lt_k : 1 < D.k := by grind [D.ten_thousand_le_m, D.hundred_mul_m_le_k]

/-- A height `u` strictly between `n_j` and `n_{j+1}` is none of the ranks `n_i`: the step
`t + 1` of the ranks does not divide `u - k`. -/
lemma not_dvd_sub_k (j : ℕ) {u : ℕ} (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) : ¬D.t + 1 ∣ u - D.k := by
  rw [mem_Ioo, n, n, mul_comm j, mul_comm (j + 1)] at hu
  exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := j) (by omega) (by omega)

/-- No column has a height strictly between the ranks `n_j` and `n_{j+1}`. -/
lemma columnCount_eq_zero_of_mem_Ioo (j : ℕ) (τ : D.Φ) {u : ℕ}
    (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) :
    D.columnCount τ u = 0 := by
  have h_lt : D.k < u := (D.k_le_n j).trans_lt (mem_Ioo.1 hu).1
  simp [columnCount, (D.one_lt_k.trans h_lt).ne', h_lt.ne', D.not_dvd_sub_k j hu]

/-! ### The parameter and the weight of `Y_m` -/

/-! ### The exponent of the branching map -/

end Data

end New

end Diagrams

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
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

omit [WeilData E] in
/-- The component at a finite place `w` of the scalar element `ν` is the scalar matrix `ν w`. -/
@[simp] lemma scalarFin_atPlace (ν : unitary (𝔸f E)) (w : FinPlace E) :
    ((scalarFin n ν).atPlace w).1 = diagonal fun _ : n ↦ ν.1 w :=
  diagonal_map rfl

namespace IsSplitLevel

variable [h : IsSplitLevel P N]

/-- The element of the finite adelic unitary group that is supported above `N` and has the given
components at `P`. -/
def embedGL : GL n (LocProd P) →* Gf E n :=
  (ofSplitPlaces h.star_notMem).comp (.pi fun w ↦ map (Pi.evalRingHom _ w))

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma atPlaces_embedGL (g : GL n (LocProd P)) : atPlaces P (embedGL g) = g := by
  ext i j w : 3
  have h_at : (embedGL g).atPlace w = GeneralLinearGroup.map (Pi.evalRingHom _ w) g :=
    atPlace_ofSplitPlaces star_notMem _ w
  exact congrArg (fun k : GL n (LocField w.1) ↦ k i j) h_at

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

@[simp] lemma piN_ne_zero : D.piN ≠ 0 := by grind [piN_mul_star, NeZero.natCast_ne]

/-! ### The level of stage `j` -/

lemma card_X : card (D.X j) = D.n j := by
  simpa using Nat.sub_add_cancel (by grind [n] : 1 ≤ D.n j)

/-! ### Source forms and smooth forms -/

/-! ### Restriction of forms from `X_m` to `Y_m` -/

end New.Data

end ColumnDefs

namespace New.Data

/-!
## Kernels of the lifts of source forms, translated data and combinations of chains

* `New.Data.liftKernel`: the kernel of lift j + 1, built from `New.thetaKernel`.
* `New.Data.Translations`, `New.Data.translateDatum`: tuples of translations, and the translated
  vacua they define.
* `New.Data.restrictedChain`: a combination of chains with such data, restricted to `Y_m`.
-/

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
and X_{j+1}. -/
abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

end LiftKernelDefs

/-!
## Chain data

A chain datum is a finitely supported function `Ψ` on tuples of translations, with conditions on
denominators, integrality and size, whose glued tensor `Glue φ♭` is jointly invariant. Here `φ♭` is
the combination `Ψ` of translates of the integral vacuum, and `Glue` applies to each double lift a
sum of translates with simple poles above `N` (`gluedDoubleLiftDatum`).
-/

end New.Data

end
end GRHReadable
end


