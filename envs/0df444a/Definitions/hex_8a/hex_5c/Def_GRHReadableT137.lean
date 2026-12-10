-- Prove2me | Definitions.hex_8a.hex_5c.Def_GRHReadableT137
-- name    : GRHReadableT137
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:42:05.833552+00:00
-- url     : https://prove2.me/theorems/8a5c13d0-0bff-549c-b553-b9cd9997c26b
-- title:
--   Definitions bundle GRHReadableT137 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 60 declarations of that development: 5 definitions and 55 theorems. The definitions and types are `GRHReadable.New.Exchange.IsSelfDualTestPair`, `GRHReadable.New.Exchange.dualIndex`, `GRHReadable.New.Exchange.lineVector`, `GRHReadable.New.Exchange.siegelBracket`, `GRHReadable.New.Space.Splitting.VanishesAtSelfDual`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.SiegelWeil.SingularForms.CentreCoefficients`, `Lib.SiegelWeil.SingularForms.UnimodularCoefficients`, `Lib.SiegelWeil.Tower.LineGaussSums`, `Lib.Weil.MixedModel.TargetZeroTerm`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.NegativeIndices`, `New.Determinant.Exchange.StableSpacesStandardData`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT111`, `GRHReadableT114`, `GRHReadableT115` and `GRHReadableT116` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT152` and `GRHReadableT153`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108
import Definitions.hex_0c.hex_18.Def_GRHReadableT111
import Definitions.hex_76.hex_60.Def_GRHReadableT114
import Definitions.hex_6f.hex_21.Def_GRHReadableT115
import Definitions.hex_47.hex_a4.Def_GRHReadableT116

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.CentreCoefficients
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.IsDualFamily end GRHReadable.New.IsDualFamily
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier coefficients along the centre of a unipotent radical and their partial means

This file studies the Fourier coefficients `New.Space.Splitting.centreCoeff` of a continuous
function f on the adelic unitary group of W that is left invariant under the rational points. The
coefficients are taken along the centre of the unipotent radical of the stabiliser of an isotropic
frame. The splitting `A` splits off a hyperbolic plane with isotropic vectors u, u', `B` splits off
a frame of p vectors from its complement, and `D` splits off the image k of that frame in W. The
shifts n₊(a), n₋(b) move u and u' along k. The file studies the partial mean f⁺ of the coefficient
along `D` at a p×p matrix T over the shifts n₋(b), and the function φ⁺_g(a) = f⁺(n₊(a) g).
Exchanging u and u' gives f⁻ and φ⁻_g; the functions φ⁺_g and φ⁻_g behave like a function and its
Fourier transform. The file also defines equivariant lifts of local data and representability at the
infinite places for comparing theta integrals.

## Main definitions and results

* `New.Exchange.IsEquivariantLift`: a linear map from local data at `𝔠.ramifiedPlaces` to functions
  on the unitary group of `X`, sending a given submodule of Schwartz–Bruhat functions to automorphic
  functions.
* `New.Space.Splitting.lineShift`, `New.Space.Splitting.partialMean`,
  `New.Space.Splitting.shiftedMean`: the shifts n₊(a), the partial mean f⁺ and the function φ⁺_g.
* `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
  `New.Space.Splitting.shiftedMean_symm_eq_smul`: for det T ≠ 0, a relation φ⁺_{g'} = c φ⁺_g passes
  to the coefficients along `D` at the points n₋(b) n₊(a) g and to φ⁻.
* `New.Space.Splitting.partialMean_radicalElement_mul`: singularity. Let f⁺ be invariant under the
  shears at a nonempty set of finite places (`New.Space.Splitting.ShearInvariant`) at all points
  that fix e·k for an adele e (`New.Space.Splitting.frameStabilizer`). Then f⁺(h g) = f⁺(g) for h in
  the adelic radical of the stabiliser of the line of u, whenever g and h g fix e·k. The proof
  compares f⁺ with `New.Space.Splitting.borderedCentreCoeff`.

Notions from other files:
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; `W.Γ` is the group of rational points
  x⁻¹ U(J)(E) x in the adelic unitary group `New.G`.
* `New.Space.Splitting`: a decomposition W = (lE^p ⊕ kE^p) ⊥ iW₀ with dual isotropic frames l, k.
* `New.Space.Splitting.radicalCentre`: z(M) = 1 + k(M − M*)k*ε (ε the standard form), an element of
  the centre of the unipotent radical of the stabiliser of the frame k.
* `New.Exchange.SplitTameChar`: a character of [U(1)] of a given weight, positive at every infinite
  place, with tame part non-trivial exactly on a non-empty finite set S of places disjoint from its
  conjugate.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
-/

/-!
## Laws of the Fourier coefficients along the centre of the radical

In this section `H` is the splitting and `D` the function.
-/

/-!
## Equivariant lifts of local data and forms represented at infinite places
Definitions for the comparison of theta integrals attached to a tamely ramified character `𝔠`, with
set of ramified places `𝔠.ramifiedPlaces`; `New.LocProd P` is the product of the completions of E at
the finite places in P.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n b m : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (x : Matrix n b (𝔸 E))

omit [WeilData E] [Fintype b] [DecidableEq b] in
/-- For an adelic matrix x and an infinite place v with component x_v (`atRealPlace x v`), the Gram
matrix x_vᴴ diag(s) x_v is the component at v of xᴴ ε x, where ε = `stdForm E s` is the standard
form with signs s. -/
lemma gram_atRealPlace (v : InfinitePlace E) :
    (atRealPlace x v)ᴴ * signMatrix s * atRealPlace x v = atRealPlace (xᴴ * stdForm E s * x) v := by
  ext i j
  simp [mul_apply, stdForm, signMatrix, diagonal, Prod.fst_sum]

end New.Exchange

namespace New.Space.Splitting

/-!
## Coordinates of opposite and composite splittings

A splitting `H : W.Splitting W₂ p` consists of dual isotropic frames `k`, `l` of p vectors and an
embedding of the orthogonal complement `W₂`. Below, `A : W.Splitting W₀ Unit` splits off one line,
`B : W₀.Splitting W₂ p` splits `W₀`, and `A.comp B` is the splitting of `W` whose frame is the line
of `A` followed by the frame of `B`.
-/

/-!
## Shifts of an isotropic line and partial means

The splitting `A` splits off a hyperbolic plane with isotropic vectors u (its frame) and u' (the
frame of `A.symm`), and the frame k of `D` is the image in W of the frame of `B`. The shifts
n₊(a) = `A.lineShift B a` and n₋(b) = `A.symm.lineShift B b` move u and u' along k. Each statement
about `A` has a second form for `A.symm`, with the two signs exchanged.
-/

section PartialMeans

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.IsDualFamily

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

variable [WeilData E] (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p)

variable (D : W.Splitting W₁ p) (T : Matrix p p E) (f : G E s → ℂ)

lemma shiftedMean_apply_zero (g : G E s) :
    A.shiftedMean B D T f g 0 = A.partialMean B D T f g := by
  rw [shiftedMean, lineShift_zero, one_mul]

variable {A B D T f}

/-- If the frame of D is the image of the frame of B and f is automorphic, then the coefficient of f
along D at T at the point n₊(a) g is a continuous function of a, periodic under rational rows. -/
lemma isContPeriodic_centreCoeff_lineShift (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (g : G E s) :
    IsContPeriodic (ratMatrices E Unit p)
      fun a : Matrix Unit p (𝔸 E) ↦ D.centreCoeff T f (A.lineShift B a * g) := by
  refine ⟨by fun_prop (disch := exact hf), fun γ hγ a ↦ ?_⟩
  simp only [lineShift_add, mul_assoc]
  exact D.centreCoeff_rat_mul_of_actsOnFrame_one hf (A.lineShift_mem B hγ)
    (actsOnFrame_lineShift_one hD γ) _

/-- If the frame of D is the image of the frame of B and f is automorphic, the partial mean f⁺ is
continuous. -/
lemma continuous_partialMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f) :
    Continuous (A.partialMean B D T f) := by
  -- The mean is an integral over a compact quotient of a jointly continuous function.
  unfold partialMean quotMean
  refine (continuous_parametric_integral_of_continuous
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_lift_prod_right ?_) isCompact_univ).congr
      fun _ ↦ MeasureTheory.setIntegral_univ
  simp only [Function.uncurry_apply_pair,
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _).apply_out_mk]
  exact (D.continuous_centreCoeff hf).comp (by fun_prop)

/-- If the frame of D is the image of the frame of B, the partial mean is additive on automorphic
functions. -/
lemma partialMean_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    {f' : G E s → ℂ} (hf' : IsAutFunction W f') (g : G E s) :
    A.partialMean B D T (f + f') g = A.partialMean B D T f g + A.partialMean B D T f' g := by
  simp only [partialMean, D.centreCoeff_add hf hf']
  exact MeasureTheory.integral_add
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf g).integrable_out
    (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf' g).integrable_out

/-- If the frame of D is the image of the frame of B and f is automorphic, the partial mean f⁺ is
left invariant under all shifts n₋(b). -/
lemma partialMean_lineShift_symm_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.partialMean B D T f (A.symm.lineShift B b * g) = A.partialMean B D T f g := by
  simpa only [partialMean, lineShift_add, mul_assoc] using
    quotMean_translate (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf g) b

/-- Replacing g by n₊(a) g translates φ⁺_g by a. -/
lemma shiftedMean_lineShift_mul (a x : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f (A.lineShift B a * g) x = A.shiftedMean B D T f g (x + a) := by
  rw [shiftedMean, shiftedMean, lineShift_add, mul_assoc]

/-- Replacing g by n₊(a) g multiplies φ⁻_g(b) by ψ(−tr T aᴴ b), for f automorphic and the frame of D
the image of the frame of B. -/
lemma shiftedMean_symm_lineShift_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (a b : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.symm.shiftedMean B D T f (A.lineShift B a * g) b =
      stdAddChar E (T.map toAdele * -(aᴴ * b)).trace * A.symm.shiftedMean B D T f g b := by
  -- Move n₊(a) to the left, where it fixes f⁻.
  have h_fix : A.symm.partialMean B D T f (A.lineShift B a * (A.symm.lineShift B b * g)) =
      A.symm.partialMean B D T f (A.symm.lineShift B b * g) :=
    partialMean_lineShift_symm_mul (A := A.symm) hD hf a _
  rw [shiftedMean, shiftedMean, ← h_fix, ← mul_assoc (A.lineShift B a),
    lineShift_mul_lineShift_symm hD, mul_assoc, mul_assoc,
    partialMean_radicalCentre_mul (A := A.symm) hD hf]

/-- Let the frame of D be the image of the frame of B and let f be automorphic. For a rational row
a₀, the value φ⁺_g(a₀ + a) is the Fourier coefficient at −T a₀ᴴ of the function that sends b to the
coefficient of f along D at T at the point n₋(b) n₊(a) g. -/
lemma shiftedMean_rat_add (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (a₀ : Matrix Unit p E) (a : Matrix Unit p (𝔸 E)) (g : G E s) :
    A.shiftedMean B D T f g (a₀.map toAdele + a) =
      quotMean (ratMatrices E Unit p) fun b : Matrix Unit p (𝔸 E) ↦
        stdAddChar E ((-(T * a₀ᴴ)).map toAdele * b).trace *
          D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by
  -- Move n₊(a₀) to the left, where it fixes the coefficient along D.
  have h_rat (x : G E s) :
      D.centreCoeff T f (A.lineShift B (a₀.map toAdele) * x) = D.centreCoeff T f x :=
    D.centreCoeff_rat_mul_of_actsOnFrame_one hf (A.lineShift_mem B ⟨a₀, rfl⟩)
      (actsOnFrame_lineShift_one hD _) x
  have h_index (b : Matrix Unit p (𝔸 E)) :
      T.map toAdele * -((a₀.map toAdele)ᴴ * b) = (-(T * a₀ᴴ)).map toAdele * b := by
    simp [Matrix.map_neg, Matrix.map_mul, Matrix.mul_assoc]
  simp only [shiftedMean, partialMean, lineShift_add, mul_assoc,
    centreCoeff_lineShift_symm_mul_lineShift hD hf (a₀.map toAdele), h_rat, h_index]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If
φ⁺_{g'} = c φ⁺_g, then the coefficient of f along D at T at each point n₋(b) n₊(a) g' is c times
that at n₋(b) n₊(a) g. -/
lemma centreCoeff_eq_mul_of_shiftedMean_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) (a b : Matrix Unit p (𝔸 E)) :
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g')) =
      c * D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * g)) := by
  -- As T is invertible, the values φ⁺(a₀ + a) are all the Fourier coefficients in b.
  let F (x : G E s) (b : Matrix Unit p (𝔸 E)) : ℂ :=
    D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * x))
  have hF (x : G E s) : IsContPeriodic (ratMatrices E Unit p) (F x) :=
    isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _
  have h_sub : IsContPeriodic (ratMatrices E Unit p) fun b ↦ F g' b - c * F g b :=
    ⟨(hF g').1.sub ((hF g).1.const_mul c), fun γ hγ b ↦ by simp [(hF g').2 γ hγ, (hF g).2 γ hγ]⟩
  refine sub_eq_zero.1 (eq_zero_of_quotMean_mul_eq_zero h_sub (fun (R : Matrix p Unit E) _ ↦ ?_) b)
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : Matrix Unit p E, -(T * a₀ᴴ) = R := ⟨-(T⁻¹ * R)ᴴ, by simp [hT]⟩
  let χ (b : Matrix Unit p (𝔸 E)) : ℂ := stdAddChar E ((-(T * a₀ᴴ)).map toAdele * b).trace
  calc quotMean (ratMatrices E Unit p) (fun b ↦ χ b * (F g' b - c * F g b))
    _ = quotMean (ratMatrices E Unit p) (fun b ↦ χ b * F g' b) -
          c * quotMean (ratMatrices E Unit p) fun b ↦ χ b * F g b := by
      simp only [mul_sub, mul_left_comm _ c, ← quotMean_const_mul]
      exact MeasureTheory.integral_sub (isContPeriodic_mul (hF g') _).integrable_out
        ((isContPeriodic_mul (hF g) _).integrable_out.const_mul c)
    _ = A.shiftedMean B D T f g' (a₀.map toAdele + a) -
          c * A.shiftedMean B D T f g (a₀.map toAdele + a) := by
      rw [shiftedMean_rat_add hD hf, shiftedMean_rat_add hD hf]
    _ = 0 := by simp [h_eq]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If
φ⁺_{g'} = c φ⁺_g, then φ⁻_{g'} = c φ⁻_g. -/
lemma shiftedMean_symm_eq_smul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g g' : G E s} {c : ℂ}
    (h_eq : A.shiftedMean B D T f g' = c • A.shiftedMean B D T f g) :
    A.symm.shiftedMean B D T f g' = c • A.symm.shiftedMean B D T f g := by
  -- The order of the two shifts matters only by a character that does not depend on the point.
  funext b
  have h_point (a : Matrix Unit p (𝔸 E)) :
      D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g')) =
        c * D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * g)) := by
    have h_swap (x : G E s) : D.centreCoeff T f (A.lineShift B a * (A.symm.lineShift B b * x)) =
        stdAddChar E (T.map toAdele * -(bᴴ * a)).trace *
          D.centreCoeff T f (A.symm.lineShift B b * (A.lineShift B a * x)) :=
      centreCoeff_lineShift_symm_mul_lineShift (A := A.symm) hD hf b a x
    rw [h_swap, h_swap, centreCoeff_eq_mul_of_shiftedMean_eq_smul hD hf hT h_eq, mul_left_comm]
  simp [shiftedMean, partialMean, h_point]

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If φ⁺_g is zero,
then the coefficient of f along D at T is zero at g. -/
lemma centreCoeff_eq_zero_of_shiftedMean_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    (hf : IsAutFunction W f) (hT : T.det ≠ 0) {g : G E s}
    (h_zero : A.shiftedMean B D T f g = 0) : D.centreCoeff T f g = 0 := by
  simpa [lineShift_zero] using
    centreCoeff_eq_mul_of_shiftedMean_eq_smul (c := 0) (g := g) hD hf hT (by simp [h_zero]) 0 0

/-- Let the frame of D be the image of the frame of B, f automorphic and det T ≠ 0. If φ⁺_g is zero,
then so is φ⁻_g. -/
lemma shiftedMean_symm_eq_zero (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hf : IsAutFunction W f)
    (hT : T.det ≠ 0) {g : G E s} (h_zero : A.shiftedMean B D T f g = 0) :
    A.symm.shiftedMean B D T f g = 0 := by
  simpa using shiftedMean_symm_eq_smul (c := 0) (g := g) hD hf hT (by simp [h_zero])

end PartialMeans

/-!
## Singularity of the partial mean

Invariance under the shears at a nonempty set of places spreads, by strong approximation for the
additive group, first to the centre of the radical for `A` and then to the whole radical.
-/

section Singularity

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData

variable {E n n₁ n₂ p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {W : Space E n s}
  {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₁ : Space E n₁ s₁} {W₂ : Space E n₂ s₂}

variable {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {D : W.Splitting W₁ p}

/-- Let `A` split one hyperbolic plane off `W` over `W₀`, `B` split `p` planes off `W₀` over `W₂`,
and `D` split `p` planes off `W` over `W₁`. Let the frame of `D` be the image under `A` of the frame
of `B` (`hD`), and let `f` be automorphic. Then the coefficient of `f` along the composite of `A`
and `B` at `0 ⊕ T` is the mean, over the centre of the radical for `A`, of the partial mean f⁺. Here
f⁺(g) is the mean over adelic rows `b` modulo rational rows of the coefficient of `f` along `D` at
`T` at `n₋(b) g`. -/
lemma borderedCentreCoeff_eq_quotMean (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) (T : Matrix p p E) (g : G E s) :
    A.borderedCentreCoeff B T f g =
      quotMean (ratMatrices E Unit Unit) fun z : Matrix Unit Unit (𝔸 E) ↦
        A.partialMean B D T f (A.radicalCentre z * g) := by
  -- The integrand `Φ M` depends only on M₁₁, on M₁₂ − M₂₁ᴴ and on M₂₂. Take the mean over M₂₂, then
  -- over M₁₂ and M₂₁, then over M₁₁.
  let Φ (M : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E)) : ℂ :=
    stdAddChar E ((fromBlocks 0 0 0 T).map toAdele * M).trace * f ((A.comp B).radicalCentre M * g)
  have hΦ : IsContPeriodic (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) Φ :=
    isDualFamily_ratMatrices.isContPeriodic_mul (isContPeriodic_radicalCentre _ hf g) _
  have hΦ_eq (z : Matrix Unit Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (c : Matrix p Unit (𝔸 E))
      (N : Matrix p p (𝔸 E)) :
      Φ (fromBlocks z b c N) = stdAddChar E (T.map toAdele * N).trace *
        f (D.radicalCentre N * (A.symm.lineShift B (b - cᴴ) * (A.radicalCentre z * g))) := by
    simp [Φ, radicalCentre_comp_fromBlocks hD, mul_assoc, fromBlocks_map, fromBlocks_multiply,
      trace]
  let φ₁ : Matrix Unit Unit (𝔸 E) × Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) →+
      Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) :=
    .mk' (fun (z, M) ↦ fromBlocks z M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)
      fun _ _ ↦ by rw [fromBlocks_add]; rfl
  let φ₂ : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) × Matrix p p (𝔸 E) →+
      Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) :=
    .mk' (fun (M, N) ↦ fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ N)
      fun _ _ ↦ by rw [fromBlocks_add]; rfl
  let π : Matrix (Unit ⊕ p) (Unit ⊕ p) (𝔸 E) →+ Matrix Unit p (𝔸 E) :=
    .mk' (fun M ↦ M.toBlocks₁₂ - M.toBlocks₂₁ᴴ)
      fun _ _ ↦ by ext1; simp [toBlocks₁₂, toBlocks₂₁, add_sub_add_comm]
  obtain ⟨hφ₁, hφ₂, hπ⟩ : Continuous φ₁ ∧ Continuous φ₂ ∧ Continuous π := by
    simp only [φ₁, φ₂, π, AddMonoidHom.mk'_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have hφ₁_rat : ∀ z ∈ ratMatrices E Unit Unit, ∀ M ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p),
      φ₁ (z, M) ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p) := by
    simp +contextual [φ₁, mem_ratMatrices, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  have hφ₂_rat : ∀ M ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p), ∀ N ∈ ratMatrices E p p,
      φ₂ (M, N) ∈ ratMatrices E (Unit ⊕ p) (Unit ⊕ p) := by
    simp +contextual [φ₂, mem_ratMatrices, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁]
  have h_inner (z : Matrix Unit Unit (𝔸 E)) :
      (quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M))) =
        A.partialMean B D T f (A.radicalCentre z * g) := by
    have hΦz : IsContPeriodic (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M)) :=
      ⟨hΦ.1.comp (by fun_prop), fun γ hγ M ↦ by
        simpa [← map_add] using hΦ.2 _ (hφ₁_rat 0 (zero_mem _) γ hγ) (φ₁ (z, M))⟩
    calc (quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦ Φ (φ₁ (z, M)))
      _ = quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦
            quotMean (ratMatrices E p p) fun N ↦ Φ (φ₁ (z, φ₂ (M, N))) :=
        (quotMean_quotMean _ hΦz _ φ₂ hφ₂ hφ₂_rat
          fun M ↦ ⟨(M, M.toBlocks₂₂), M.fromBlocks_toBlocks⟩).symm
      _ = quotMean (ratMatrices E (Unit ⊕ p) (Unit ⊕ p)) fun M ↦
            D.centreCoeff T f (A.symm.lineShift B (π M) * (A.radicalCentre z * g)) := by
        simp [φ₁, φ₂, π, hΦ_eq, centreCoeff]
      _ = A.partialMean B D T f (A.radicalCentre z * g) := by
        refine quotMean_comp _ π (isContPeriodic_centreCoeff_lineShift (A := A.symm) hD hf _) ?_
          (fun b ↦ ⟨fromBlocks 0 b 0 0, by simp [π]⟩) hπ
        rintro _ ⟨M, rfl⟩
        exact ⟨M.toBlocks₁₂ - M.toBlocks₂₁ᴴ, by ext1; simp [π, toBlocks₁₂, toBlocks₂₁]⟩
  simp only [← h_inner]
  exact (quotMean_quotMean _ hΦ _ φ₁ hφ₁ hφ₁_rat
    fun M ↦ ⟨(M.toBlocks₁₁, M), M.fromBlocks_toBlocks⟩).symm

/-- Let the frame of `D` be the image under `A` of the frame of `B` (`hD`), let `f` be automorphic,
`T` a p×p matrix over E and `U` a nonempty set of finite places, and let f⁺(x) be the mean, over
adelic rows b modulo rational rows, of the Fourier coefficient of `f` along `D` at `T` at
`A.symm.lineShift B b * x`. If f⁺ takes the same value at `g` and at νg for every shear
ν = 1 + ē·uc − e·a (e the idempotent adele of `U`, u = `A.kAdelic`, cu = 0), then
f⁺(`A.radicalCentre z * g`) = f⁺(g) for every adelic 1×1 matrix `z`. -/
lemma ShearInvariant.partialMean_radicalCentre_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    ∀ z : Matrix Unit Unit (𝔸 E),
      A.partialMean B D T f (A.radicalCentre z * g) = A.partialMean B D T f g := by
  -- The function of z is continuous and invariant under rational z and under z supported on U; the
  -- sums of these are dense.
  let e : 𝔸 E := idemAdele U
  suffices h_dense : ∀ (Y : Matrix Unit Unit E) (y : Matrix Unit Unit (𝔸 E)),
      A.partialMean B D T f (A.radicalCentre (Y.map toAdele + e • y) * g) =
        A.partialMean B D T f g from
    (denseRange_rat_matrix_add hU 1).eq (fun ⟨Y, y⟩ ↦ by simpa using h_dense Y y)
      ((continuous_partialMean hD hf).comp (by fun_prop))
  intro Y y
  -- A rational point of the centre commutes with the shifts n₋(b) and fixes the frame of D.
  have h_rat (x : G E s) :
      A.partialMean B D T f (A.radicalCentre (Y.map toAdele) * x) = A.partialMean B D T f x := by
    have h_comm (b : Matrix Unit p (𝔸 E)) :
        A.symm.lineShift B b * A.radicalCentre (Y.map toAdele) =
          A.radicalCentre (Y.map toAdele) * A.symm.lineShift B b := by
      have h_frame : A.ActsOnFrame (A.symm.lineShift B b) 1 := by
        simp [lineShift, comp_kAdelic, Matrix.add_mul, Matrix.mul_assoc]
      simpa using A.mul_radicalCentre h_frame (Y.map toAdele)
    simp only [partialMean, ← mul_assoc (A.symm.lineShift B _), h_comm]
    have h_mem : A.radicalCentre (Y.map toAdele) ∈ W.Γ := A.radicalCentre_mem ⟨Y, rfl⟩
    simp only [mul_assoc, D.centreCoeff_rat_mul_of_actsOnFrame_one hf h_mem
      (actsOnFrame_radicalCentre_one hD _)]
  -- A point of the centre supported on U ∪ Ū is a shear.
  have h_mat : (A.radicalCentre (e • y)).adeleMatrix =
      1 + (star e • (A.kAdelic * -(yᴴ * A.lCoord) :) - e • -(A.kAdelic * y * A.lCoord)) := by
    rw [adeleMatrix_radicalCentre]
    simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
  rw [AddChar.map_add_eq_mul, mul_assoc, h_rat, h_shear _ _ (by simp [Matrix.mul_assoc]) h_mat]

/-- Let the frame of D be the image of the frame of B, let f be automorphic and U a nonempty set of
finite places. If the partial mean f⁺ is invariant at g under the shears for U, then f⁺(g) is the
coefficient of f along the composite of A and B at 0 ⊕ T. -/
lemma ShearInvariant.borderedCentreCoeff_eq (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {f : G E s → ℂ} (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)}
    (hU : U.Nonempty) {g : G E s} (h_shear : A.ShearInvariant B D T f (idemAdele U) g) :
    A.borderedCentreCoeff B T f g = A.partialMean B D T f g := by
  simp [borderedCentreCoeff_eq_quotMean hD hf, h_shear.partialMean_radicalCentre_mul hD hf hU]

/-- Let the frame of D be the image of the frame of B, let f be automorphic, T a p×p matrix over E
and U a nonempty set of finite places. Let f⁺(g) be the mean over adelic rows b, modulo rational
ones, of the coefficient of f along D at T at n₋(b) g. Suppose f⁺ is invariant at all points z g,
for z in the adelic centre of the radical for A, under the shears for U: the ν with matrix
1 + ē·uc − e·a, where e is the idempotent of U, u the isotropic vector of A and cu = 0. Then the
coefficient of f along the composite of A and B at 0 ⊕ T is invariant at g under the elements
`A.radicalElement c z` of the adelic radical for A. -/
lemma borderedCentreCoeff_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic)
  {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty)
    {g : G E s} (h_shear : ∀ z : Matrix Unit Unit (𝔸 E),
      A.ShearInvariant B D T f (idemAdele U) (A.radicalCentre z * g))
    (z : Matrix Unit Unit (𝔸 E)) :
    ∀ c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E),
      A.borderedCentreCoeff B T f (A.radicalElement c z * g) = A.borderedCentreCoeff B T f g := by
  let e : 𝔸 E := idemAdele U
  -- By strong approximation it suffices to take `c = W₀.x⁻¹ Y + e • y` with `Y` rational.
  refine (denseRange_rat_matrix_add hU W₀.x).eq fun ⟨Y, y⟩ ↦ ?_
  -- The rational point `A.radicalElement (W₀.x⁻¹ Y) 0` acts on the frame of `A.comp B` by a
  -- unipotent matrix `u` with `uᴴ (0 ⊕ T) u = 0 ⊕ T`.
  let Y₀ : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E) := W₀.x⁻¹.val * Y.map toAdele
  let u : Matrix (Unit ⊕ p) (Unit ⊕ p) E := fromBlocks 1 (Yᴴ * W₀.J * B.k) 0 1
  have h_frame : (A.comp B).ActsOnFrame (A.radicalElement Y₀ 0) (u.map toAdele) := by
    have hB : B.kAdelic = W₀.x⁻¹.val * B.k.map toAdele := rfl
    simp [Y₀, u, hB, ← Matrix.mul_assoc, add_comm, map_J, comp_kAdelic, actsOnFrame_radicalElement,
      radicalElement_mul_iAdelic, Matrix.add_mul, fromBlocks_map, fromCols_mul_fromBlocks]
  have h_rat (g' : G E s) :
      A.borderedCentreCoeff B T f (A.radicalElement Y₀ 0 * g') =
        A.borderedCentreCoeff B T f g' := by
    rw [borderedCentreCoeff,
      centreCoeff_rat_mul _ hf _ (A.radicalElement_mem_Gamma Y (by simp)) u h_frame]
    simp [u, fromBlocks_conjTranspose, fromBlocks_multiply]
  -- The centre of the radical for `A` pairs trivially with `0 ⊕ T`.
  have h_centre (M : Matrix Unit Unit (𝔸 E)) (g' : G E s) :
      A.borderedCentreCoeff B T f (A.radicalCentre M * g') = A.borderedCentreCoeff B T f g' := by
    simpa [radicalCentre_comp_fromBlocks hD, lineShift_zero, fromBlocks_map, fromBlocks_multiply]
      using centreCoeff_radicalCentre_mul (A.comp B) hf (T := fromBlocks 0 0 0 T)
        (fromBlocks M 0 0 0) g'
  -- The element `ν` of the radical is a shear, and it commutes with the centre.
  let ν : G E s := A.radicalElement (e • y) 0
  have h_local : A.borderedCentreCoeff B T f (ν * g) = A.borderedCentreCoeff B T f g := by
    let c₁ : Matrix Unit n (𝔸 E) := yᴴ * stdForm E (hyperbolicSigns p ⊕ᵥ s₂) *
      (A.iCoord - toAdele (2⁻¹ : E) • e • y * A.lCoord)
    have h_mat : ν.adeleMatrix = 1 + (star e • (A.kAdelic * c₁ :) - e •
      (A.iAdelic * y * A.lCoord)) := by
      simp [ν, c₁, Splitting.radicalElement, Matrix.mul_assoc, sub_eq_add_neg, Matrix.mul_add]
      module
    have h_comm (w : Matrix Unit Unit (𝔸 E)) :
        A.radicalCentre w * (ν * g) = ν * (A.radicalCentre w * g) := by
      rw [← mul_assoc ν, A.mul_radicalCentre (A.actsOnFrame_radicalElement _ _), mul_assoc]
      simp [ν]
    simp only [borderedCentreCoeff_eq_quotMean hD hf, h_comm,
      h_shear _ c₁ _ (by simp [c₁, sub_eq_add_neg, Matrix.mul_assoc, Matrix.add_mul]) h_mat]
  -- The element is a product of a rational point, a point of the centre and the shear.
  let z' : Matrix Unit Unit (𝔸 E) :=
    z - toAdele (j : E) • Y₀ᴴ * stdForm E (hyperbolicSigns p ⊕ᵥ s₂) * (e • y)
  have h_central : A.radicalCentre (-toAdele (j * 2 : E)⁻¹ • z') = A.radicalElement 0 z' := by
    change A.radicalElement 0 (-toAdele (j * 2 : E) • -toAdele (j * 2 : E)⁻¹ • z') = _
    rw [smul_smul, neg_mul_neg, ← map_mul, mul_inv_cancel₀ (by simp [j_ne_zero]), map_one, one_smul]
  have h_split : A.radicalElement (Y₀ + e • y) z =
      A.radicalElement Y₀ 0 * (A.radicalElement 0 z' * ν) := by
    simp [ν, z', radicalElement_mul]
  rw [h_split, mul_assoc, mul_assoc, h_rat, ← h_central, h_centre, h_local]

/-- Singularity. Let the frame of D be the image of the frame of B, let f be automorphic, T a p×p
matrix over E, U a nonempty set of finite places and e an adele. Let f⁺(g) be the mean over adelic
rows b, modulo rational ones, of the coefficient of f along D at T at n₋(b) g. Suppose f⁺ is
invariant under the shears 1 + 1̄_U·uc − 1_U·a for U (1_U the idempotent of U, u the isotropic
vector of A, cu = 0) at all points that fix e·k, k the frame of D. If g and h g fix e·k, for
h = `A.radicalElement c z` in the adelic radical of the stabiliser of the line of A, then
f⁺(h g) = f⁺(g). -/
lemma partialMean_radicalElement_mul (hD : D.kAdelic = A.iAdelic * B.kAdelic) {f : G E s → ℂ}
    (hf : IsAutFunction W f) {T : Matrix p p E} {U : Set (FinPlace E)} (hU : U.Nonempty) {e : 𝔸 E}
    (h_shear : ∀ g ∈ D.frameStabilizer e, A.ShearInvariant B D T f (idemAdele U) g) {g : G E s}
    {c : Matrix ((p ⊕ p) ⊕ n₂) Unit (𝔸 E)} {z : Matrix Unit Unit (𝔸 E)}
    (hg : g ∈ D.frameStabilizer e) (h_mem : A.radicalElement c z * g ∈ D.frameStabilizer e) :
    A.partialMean B D T f (A.radicalElement c z * g) = A.partialMean B D T f g := by
  calc A.partialMean B D T f (A.radicalElement c z * g)
    _ = A.borderedCentreCoeff B T f (A.radicalElement c z * g) :=
      ((h_shear _ h_mem).borderedCentreCoeff_eq hD hf hU).symm
    _ = A.borderedCentreCoeff B T f g := borderedCentreCoeff_radicalElement_mul hD hf hU
      (fun w ↦ h_shear _ (mul_mem ((actsOnFrame_radicalCentre_one hD w).mem_frameStabilizer e) hg))
      z c
    _ = A.partialMean B D T f g := (h_shear g hg).borderedCentreCoeff_eq hD hf hU

end Singularity

end New.Space.Splitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.SingularForms.UnimodularCoefficients
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Singular forms governed by unimodular coefficients

The file first computes how conjugation scales Haar measure on the hermitian `1 × 1` matrices, which
parametrise the centre of the unipotent radical of the stabiliser of an isotropic line. Its main
result, after Freitag, concerns an automorphic function `f` that is right invariant under the
integral points supported on `S ∪ S̄` and whose partial means along extra isotropic lines are
invariant under shears; `S` is a set of finite places away from the level of `f`. Suppose the
Fourier coefficient of `f` at an invertible `T` vanishes at the points that act on the frame by a
matrix `γ` on `S ∪ S̄` and by `1` elsewhere, where the normalised index `δ⁻¹ γᴴ T γ` is unimodular
on `S ∪ S̄` and `δ = ȷκκ̄`. Then this coefficient vanishes at all points that fix the frame off
`S ∪ S̄`. Lattices on `S ∪ S̄` are given by matrices `γ` whose columns span them.

## Main definitions and results

* `New.Exchange.closurePart`: the endomorphism that keeps the components on `S ∪ S̄` and replaces
  all others by 1.
* `New.Exchange.StraightPoint`, `New.Exchange.exists_straightPoint`: points whose lattice splits
  along the two isotropic lines, and the straightening of a point by singularity.
* `New.Exchange.centreCoeff_eq_zero_of_unimodular`: the vanishing theorem.

Notions from other files:
* `New.Space.Splitting`: a decomposition of a hermitian space into two dual isotropic frames k, l
  and an orthogonal complement with inclusion ι and form ε₀; `A.symm` exchanges k and l, and
  `A.comp B` has the frame (k_A, ι_A k_B).
* `New.Space.Splitting.radicalElement`: For adelic c (n₀×p, where n₀ indexes the complement) and b
  (p×p), the element of G with k ↦ k, ι ↦ ι + kc*ε₀, l ↦ l − ιc − k(½ȷ⁻¹(b + b*) + ½c*ε₀c).
* `New.Space.Splitting.lineShift`: n₊(a) = `A.lineShift B a` shifts the isotropic vector u of A to
  u − ι k_B aᴴ; n₋(b) = `A.symm.lineShift B b` shifts that of `A.symm`.
* `IsBaseAdapted`: the frames of a splitting are orthonormal at the infinite places and integral at
  the finite ones. `stdLevel E n` consists of the points that are integral at the finite places.
* `New.Space.Splitting.partialMean`, `New.Space.Splitting.shiftedMean`: f⁺(g) is the mean over b of
  the coefficient of f along D at T at n₋(b) g, and φ⁺_g(a) = f⁺(n₊(a) g); f⁻ and φ⁻ are those for
  `A.symm`.
* `New.Space.Splitting.frameStabilizer`: the points that fix a given multiple of the frame of D.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Singular forms are governed by their coefficients at unimodular indices. Here the
setting is adelic, unitary and not holomorphic, and singularity comes from invariance under shears
at a nonempty set of places. The result here is the vanishing criterion
`centreCoeff_eq_zero_of_unimodular`, proved by choosing a point at which the denominator of the
inverse determinant of the index is least. Source: E. Freitag, Singular Modular Forms and Theta
Relations, Lecture Notes in Math. 1487, Springer 1991; see also J.-S. Li, Automorphic forms with
degenerate Fourier coefficients, Amer. J. Math. 119 (1997).

The tower property for the constant term of a theta lift along an isotropic line is in
`Lib.SiegelWeil.Tower.LargeSideConstantTerm`.
-/

noncomputable section

namespace New.Exchange

/-! ## Haar measure on the centre of the radical of an isotropic line -/

/-!
## Singular forms and unimodular coefficients

The proof takes a point with the least value of a subgroup index that measures how far the
determinant of the normalised index is from a unit.
-/

section SingularForms

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.RingHom _root_.RingHom _root_.NumberField _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.G _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.GRHReadable.New.stdLattice

variable {E n n₁ n₂ p : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₁ : n₁ → ℤˣ}
variable {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁} {f : G E s → ℂ}
  {D : W.Splitting W₁ p}
variable {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
  {W₂ : Space E n₂ s₂} {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} {U : Set (FinPlace E)}

variable [WeilData E]

lemma snd_invDifferentIdele :
    (invDifferentIdele E).val.2 = algebraMap E (𝔸f E) j * α.val * star α.val :=
  rfl

/-- Siegel's T[γ] = γᴴTγ for a matrix T over E, read in the adeles, and an adelic matrix γ, divided
by the idele δ = ȷκκ̄ (`New.Exchange.invDifferentIdele`). -/
def siegelBracket (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : Matrix p p (𝔸 E) :=
  (invDifferentIdele E)⁻¹.1 • (γᴴ * T.map toAdele * γ)

lemma star_invDifferentIdele_inv :
    star (invDifferentIdele E)⁻¹.val = -(invDifferentIdele E)⁻¹.val := by
  simp [invDifferentIdele, mul_left_comm]

/-! ### Fourier coefficients -/

/-- On the adeles supported on S ∪ S̄, the standard character at δx is the character
`selfDualAddChar E : z ↦ ψ_f(ȷαᾱz)` of the finite adeles at x, for the idele δ = ȷκκ̄. -/
lemma stdAddChar_idemAdele_mul (x : 𝔸 E) :
    (stdAddChar E (idemAdele S.conjClosure * (invDifferentIdele E * x)) : ℂ) =
      selfDualAddChar E (idemAdele S.conjClosure * x).2 := by
  rw [selfDualAddChar_apply, ← snd_invDifferentIdele, ← snd_mul, mul_left_comm]
  simp [stdAddChar]

/-- Let `f` be an automorphic function, let `X` agree on `S ∪ S̄` with a point `g` that acts on the
isotropic frame of `D` by `c`, and let `D.radicalCentre M`, whose matrix is
`1 + D.kAdelic * (M - Mᴴ) * D.lCoord`, be an element of the centre of the unipotent radical. Right
translation of `X` by the part on `S ∪ S̄` of this element divides the Fourier coefficient at `T` by
the value of the character `selfDualAddChar E : z ↦ ψ_f(ȷαᾱz)` of the finite adeles at the part on
`S ∪ S̄` of `tr (M * siegelBracket T c)`. Here `siegelBracket T c = δ⁻¹ cᴴ T c`. -/
lemma centreCoeff_mul_radicalCentre (hf : IsAutFunction W f) {T : Matrix p p E} {X g : G E s}
    {c : Matrix p p (𝔸 E)} (hX : closurePart S X = closurePart S g) (hg : D.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 *
        D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) =
      D.centreCoeff T f X := by
  -- `X` agrees with `g` on `S ∪ S̄`, so the `S ∪ S̄`-part of `D.radicalCentre M` moves across `X`.
  have h_part : closurePart S X * closurePart S (D.radicalCentre M) =
      closurePart S (D.radicalCentre (c * M * cᴴ)) * closurePart S X := by
    rw [hX, ← map_mul, D.mul_radicalCentre hg M, map_mul]
  -- Off `S ∪ S̄` both sides below are `X`; on `S ∪ S̄` they are the two sides of `h_part`.
  have h_comm : X * closurePart S (D.radicalCentre M) =
      closurePart S (D.radicalCentre (c * M * cᴴ)) * X := ext_adeleMatrix <| by
    simpa [smul_sub, Matrix.mul_add, mul_sub, Matrix.add_mul, sub_mul, smul_smul]
      using congrArg adeleMatrix h_part
  have h_char : selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T c).trace).2 =
      stdAddChar E (T.map toAdele * idemAdele S.conjClosure • (c * M * cᴴ)).trace := by
    rw [← stdAddChar_idemAdele_mul]
    simp [M.trace_mul_cycle', siegelBracket, Matrix.mul_assoc]
  rw [h_comm, h_char, closurePart_radicalCentre]
  exact D.centreCoeff_radicalCentre_mul hf _ X

/-! ### The index of a lattice in its dual -/

/-- The denominator (`denomIndex`, an index of subgroups of `Ô`) of the part on `S ∪ S̄` of the
determinant of the inverse of `siegelBracket T γ = δ⁻¹ γᴴ T γ`. If `siegelBracket T γ` is
invertible and integral on `S ∪ S̄`, this is the index there of the lattice spanned by `γ` in its
dual. -/
def dualIndex (S : Set (FinPlace E)) (T : Matrix p p E) (γ : Matrix p p (𝔸 E)) : ℕ :=
  denomIndex (Ô E) (idemAdele S.conjClosure * (siegelBracket T γ)⁻¹.det).2

/-- Let `siegelBracket T γ` (the matrix `γᴴ T γ` divided by the idele `invDifferentIdele E`) and `r`
be integral on `S ∪ S̄`, let `siegelBracket T (γ * r)` be invertible, and let the inverse of `det r`
not be integral on `S ∪ S̄`. Then passing from `γ` to `γ * r` raises `dualIndex`, the denominator of
the part on `S ∪ S̄` of `(siegelBracket T γ)⁻¹.det`. -/
lemma dualIndex_lt_dualIndex_mul_of_det_inv_notMem {T : Matrix p p E} {γ r : Matrix p p (𝔸 E)}
    (hγ : IsIntMatrix (closureIntegers S) (siegelBracket T γ))
    (hr : IsIntMatrix (closureIntegers S) r) (hunit : IsUnit (siegelBracket T (γ * r)).det)
    (hr_inv : Ring.inverse r.det ∉ closureIntegers S) :
    dualIndex S T γ < dualIndex S T (γ * r) := by
  -- With `C = siegelBracket T γ`, the element `det (rᴴ C)` clears the denominator of `det C⁻¹` but
  -- not that of `det (rᴴ C r)⁻¹`.
  have hC_mul : siegelBracket T (γ * r) = rᴴ * siegelBracket T γ * r := by
    simp [siegelBracket, Matrix.mul_assoc]
  rw [hC_mul] at hunit
  rw [dualIndex, dualIndex, hC_mul]
  generalize siegelBracket T γ = C at hγ hunit ⊢
  obtain ⟨⟨hrH_unit, hC_unit⟩, hr_unit⟩ : (IsUnit rᴴ.det ∧ IsUnit C.det) ∧ IsUnit r.det := by
    simpa only [det_mul, IsUnit.mul_iff] using hunit
  have h_inv : (rᴴ * C * r)⁻¹.det = Ring.inverse r.det * (C⁻¹.det * Ring.inverse rᴴ.det) := by
    simp [det_nonsing_inv, Ring.mul_inverse_rev]
  have h_det : C⁻¹.det = (rᴴ * r).det * (rᴴ * C * r)⁻¹.det := by
    grind [det_mul, Ring.mul_inverse_cancel]
  have h_clear : C⁻¹.det * (rᴴ * C).det = rᴴ.det := by
    grind [det_mul, det_nonsing_inv_mul_det]
  have h_not_clear : (rᴴ * C * r)⁻¹.det * (rᴴ * C).det = Ring.inverse r.det := by
    grind [Ring.mul_inverse_cancel]
  refine denomIndex_lt_of_mul_mem_of_mul_notMem
    (mem_closureIntegers_iff.1 (hr.conjTranspose.mul hr).det_mem) ?_
    (mem_closureIntegers_iff.1 (hr.conjTranspose.mul hγ).det_mem) ?_ ?_ <;>
    simp only [← snd_idemAdele_conjClosure_mul_mul, ← h_det, h_clear, h_not_clear,
      ← mem_closureIntegers_iff]
  exacts [hr.conjTranspose.det_mem, hr_inv]

/-! ### Points that agree on `S ∪ S̄` -/

/-! ### Integrality -/

/-- If `T` and `γ` are invertible, then so is `siegelBracket T γ = δ⁻¹ γᴴ T γ`. -/
lemma isUnit_det_siegelBracket {γ : Matrix p p (𝔸 E)} (hT : T.det ≠ 0) (hγ : IsUnit γ.det) :
    IsUnit (siegelBracket T γ).det := by
  simp [hγ, hT, ← mapMatrix_apply, ← map_det, IsUnit.pow, siegelBracket]

/-- For invertible `γ`, a column `x`, a row `b` and a scalar `t`, the pairing `tr (T (γ x tᴴ) b)` is
δ times the value of the form `siegelBracket T γ = δ⁻¹ γᴴ T γ` at the columns `γ⁻¹ bᴴ t` and `x`. -/
lemma invDifferentIdele_mul_siegelBracket_apply {γ : Matrix p p (𝔸 E)} (hγ : IsUnit γ.det)
    (x : Matrix p Unit (𝔸 E)) (b : Matrix Unit p (𝔸 E)) (t : Matrix Unit Unit (𝔸 E)) :
    invDifferentIdele E * ((γ⁻¹ * (bᴴ * t))ᴴ * (siegelBracket T γ * x)) () () =
      (T.map toAdele * (γ * x * tᴴ * b)).trace := by
  have h_prod : (γ⁻¹ * (bᴴ * t))ᴴ * (siegelBracket T γ * x) =
      (invDifferentIdele E)⁻¹.val • (tᴴ * b * (T.map toAdele * (γ * x))) := by
    simp [siegelBracket, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹ᴴ, ← conjTranspose_mul γ, hγ]
  calc _ = (tᴴ * b * (T.map toAdele * (γ * x))).trace := by rw [h_prod]; simp [trace]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- Let `f` be automorphic and right invariant under the integral points supported on `S ∪ S̄`. Let
the splittings `A`, `B` be adapted to the integral structure, and let the frame of `D` be that of
`B` inside the complement of the plane split off by `A`. Let `X` have the same components on
`S ∪ S̄` as a point `u` that acts on the frame of `D` by `γ`. If the Fourier coefficient of `f`
along `D` at `T` is not zero at `X`, then Siegel's bracket `siegelBracket T γ = δ⁻¹ γᴴ T γ` has
entries integral at the places of `S ∪ S̄`, where δ = ȷκκ̄ is the idele `invDifferentIdele`; that
is, the lattice spanned by the columns of `γ` lies in its dual for the form δ⁻¹ T. -/
lemma isIntMatrix_siegelBracket {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p}
    (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S)) (hf : IsAutFunction W f)
    [IsBaseAdapted A] [IsBaseAdapted B] (hD : D.kAdelic = A.iAdelic * B.kAdelic)
    {X u : G E s} {γ : Matrix p p (𝔸 E)}
    (hX : closurePart S X = closurePart S u) (hu : D.ActsOnFrame u γ)
    (h_ne : D.centreCoeff T f X ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T γ) := by
  -- Integral central elements fix the coefficient and multiply it by a character, which must
  -- therefore be trivial; `Ô E` is self-dual under `selfDualAddChar`.
  intro i j
  suffices h_trivial : ∀ a ∈ Ô E,
      selfDualAddChar E ((idemAdele S.conjClosure * siegelBracket T γ i j).2 * a) = 1 from
    (stdLattice.forall_selfDualAddChar_mul_eq_one_iff _).1 h_trivial
  intro a ha
  let O : Subring (𝔸 E) := (Ô E).comap (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  let M : Matrix p p (𝔸 E) := .single j i (0, a)
  have hM : IsIntMatrix O (M - Mᴴ) := by
    refine .sub ?_ ?_ <;> simp [O, M, IsIntMatrix, single_apply, apply_ite, ha, star_mem_Ô]
  have h_mat : IsIntMatrix O (D.radicalCentre M).adeleMatrix := by
    -- the frame of `D` is the second block of the integral frame of `A.comp B`
    obtain ⟨hk, hl⟩ := isIntMatrix_kAdelic_and_lCoord (A.comp B)
    have hk_D : IsIntMatrix O D.kAdelic := fun i j ↦ by
      simpa only [comp_kAdelic, ← hD, fromCols_apply_inr] using hk i (.inr j)
    have hl_D : IsIntMatrix O D.lCoord := fun i j ↦ by
      simpa only [lCoord, comp_kAdelic, ← hD, mul_apply, conjTranspose_apply,
        fromCols_apply_inr] using hl (.inr i) j
    simpa only [adeleMatrix_radicalCentre] using IsIntMatrix.one.add ((hk_D.mul hM).mul hl_D)
  have h_centre : (D.radicalCentre M).2 ∈ stdLevel E n := mem_stdLevel.2 h_mat
  have h_char : selfDualAddChar E (idemAdele S.conjClosure * (M * siegelBracket T γ).trace).2 *
      D.centreCoeff T f (X * closurePart S (D.radicalCentre M)) = D.centreCoeff T f X :=
    centreCoeff_mul_radicalCentre hf hX hu M
  rw [centreCoeff_mul_closurePart hK X h_centre, mul_eq_right₀ h_ne] at h_char
  have h_trace : (M * siegelBracket T γ).trace = siegelBracket T γ i j * (0, a) := by
    simp [M, trace_single_mul, mul_comm]
  rw [h_trace] at h_char
  simpa [mul_assoc] using h_char

omit [WeilData E] in
/-- If a point `k` that is integral at the finite places acts by `a` on the frame of a splitting `D`
adapted to the integral structure, then `a` is integral on `S ∪ S̄`. -/
lemma isIntMatrix_closureIntegers_of_actsOnFrame [IsBaseAdapted D] {k : G E s}
    {a : Matrix p p (𝔸 E)} (hk : k.2 ∈ stdLevel E n) (ha : D.ActsOnFrame k a) :
    IsIntMatrix (closureIntegers S) a := by
  let O : Subring (𝔸 E) := (Ô E).comap (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have hk_int : IsIntMatrix O k.adeleMatrix := mem_stdLevel.1 hk
  -- Read in the integral frame of `D`, `k` is the matrix `a`.
  have ha_int : IsIntMatrix O a := by
    simpa [ha, ← Matrix.mul_assoc] using (isIntMatrix_kAdelic_and_lCoord D.symm).2.mul
      (hk_int.mul (isIntMatrix_kAdelic_and_lCoord D).1)
  intro i j
  simpa [closureIntegers] using mul_mem (idem_mem_Ô S.conjClosure) (ha_int i j)

/-! ### Iwasawa blocks -/

/-- Let the splittings `A`, `B` be adapted to the integral structure, let `h` act on the frame of
`A.comp B` with upper right block `0` and lower blocks `x`, `γ`, and let `h * κ`, with `κ` integral
at the finite places, act by a block upper triangular matrix with last block `γ'`. If
`siegelBracket T γ'` is integral on `S ∪ S̄`, `γ` and `siegelBracket T γ` are invertible and
`γ⁻¹ * x` is not integral on `S ∪ S̄`, then `dualIndex` (the denominator on `S ∪ S̄` of the
determinant of the inverse of `siegelBracket T γ`) is smaller for `γ'` than for `γ`. -/
lemma dualIndex_lt_of_actsOnFrame [IsBaseAdapted A] [IsBaseAdapted B] {h κ : G E s}
    {τ α : Matrix Unit Unit (𝔸 E)} {x : Matrix p Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)}
    {γ γ' : Matrix p p (𝔸 E)} (hκ : κ.2 ∈ stdLevel E n)
    (hh : (A.comp B).ActsOnFrame h (fromBlocks τ 0 x γ))
    (hhκ : (A.comp B).ActsOnFrame (h * κ) (fromBlocks α β 0 γ')) (hγ : IsUnit γ.det)
    (h_unit : IsUnit (siegelBracket T γ).det)
    (h_int : IsIntMatrix (closureIntegers S) (siegelBracket T γ'))
    (h_not_int : ¬IsIntMatrix (closureIntegers S) (γ⁻¹ * x)) :
    dualIndex S T γ' < dualIndex S T γ := by
  -- Let `a` be the integral matrix of `κ⁻¹` on the frame. Then `x = γ' a₂₁` and `γ = γ' a₂₂`, so
  -- `γ⁻¹ x = a₂₂⁻¹ a₂₁`, and `det a₂₂` has no integral inverse.
  obtain ⟨a, ha⟩ : fromBlocks α β 0 γ' ∣ fromBlocks τ 0 x γ := hhκ.isUnit.dvd
  have hκa : (A.comp B).ActsOnFrame κ⁻¹ a := by
    calc κ⁻¹.adeleMatrix * (A.comp B).kAdelic
        = (h * κ)⁻¹.adeleMatrix * (h.adeleMatrix * (A.comp B).kAdelic) := by
          simp [← Matrix.mul_assoc, ← adeleMatrix_mul]
      _ = (A.comp B).kAdelic * a := by
        rw [hh, ha, ← Matrix.mul_assoc (A.comp B).kAdelic, ← hhκ]
        simp [← Matrix.mul_assoc, ← adeleMatrix_mul]
  have ha_int : IsIntMatrix (closureIntegers S) a :=
    isIntMatrix_closureIntegers_of_actsOnFrame (k := κ⁻¹) (inv_mem hκ) hκa
  have ha₂₂ : IsIntMatrix (closureIntegers S) a.toBlocks₂₂ := fun i j ↦ ha_int (.inr i) (.inr j)
  obtain ⟨rfl, rfl⟩ : x = γ' * a.toBlocks₂₁ ∧ γ = γ' * a.toBlocks₂₂ := by
    rw [← a.fromBlocks_toBlocks, fromBlocks_multiply, fromBlocks_inj] at ha
    simp_all
  have hγ' : IsUnit γ'.det := isUnit_of_mul_isUnit_left (by rwa [← det_mul])
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hγ'] at h_not_int
  refine dualIndex_lt_dualIndex_mul_of_det_inv_notMem h_int ha₂₂ h_unit fun h_inv ↦ h_not_int ?_
  rw [inv_def]
  exact .mul (.smul h_inv ha₂₂.adjugate) fun i j ↦ ha_int (.inr i) (.inl j)

/-! ### Straight points -/

namespace StraightPoint

variable (P : StraightPoint S A B D)

/-- Let `f` be automorphic and right invariant under the integral points supported on `S ∪ S̄`, let
`A`, `B` be adapted to the integral structure, and let the frame of `D` be that of `B` inside the
complement of the plane split off by `A`. If the function φ⁺ (`shiftedMean`) of a straight point is
not zero, then `siegelBracket T γ = δ⁻¹ γᴴ T γ` is integral on `S ∪ S̄`. -/
lemma isIntMatrix_siegelBracket (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (h_ne : A.shiftedMean B D T f P.point ≠ 0) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ) := by
  obtain ⟨Y, v, hY, hv, hY_ne⟩ := P.exists_centreCoeff_ne_zero hD h_ne
  exact Exchange.isIntMatrix_siegelBracket hK hf hD hY.closurePart_eq hv hY_ne

end StraightPoint

/-- Straightening. Let `f` be automorphic and right invariant under the integral points supported on
`S ∪ S̄`, let the frame of `D` be that of `B` inside the complement of the plane split off by `A`,
and let the partial mean f⁺ be invariant under the shears for a nonempty set `U` of finite places at
the points that fix the frame of `D` off `S ∪ S̄`. Let `X` be such a point, which agrees with `g` on
`S ∪ S̄`, and let `g * κ`, with `κ` integral at the finite places, act on the frame of `A.comp B` by
a block upper triangular matrix with last block `γ`. If f⁺ is not zero at `X`, then the function φ⁺
(`shiftedMean`) is not zero for some straight point with matrix `γ`. For adapted `A`, `B` the
columns of `γ` span the projection, along the line of `A`, of the part of the lattice of `g` in the
span of the frame of `A.comp B`. -/
lemma exists_straightPoint (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    {X g κ : G E s} {α : Matrix Unit Unit (𝔸 E)} {β : Matrix Unit p (𝔸 E)} {γ : Matrix p p (𝔸 E)}
    (hX : AgreesOnClosure S D X g) (hκ : κ.2 ∈ stdLevel E n)
    (h_flag : (A.comp B).ActsOnFrame (g * κ) (fromBlocks α β 0 γ))
    (h_ne : A.partialMean B D T f X ≠ 0) :
    ∃ P : StraightPoint S A B D, P.γ = γ ∧ A.shiftedMean B D T f P.point ≠ 0 := by
  -- Write `g * κ = h * u` with `h = A.radicalElement c z` in the radical and `u` in the Levi
  -- subgroup, and move `X` by the parts of `h⁻¹` and `κ` on `S ∪ S̄`.
  obtain ⟨c, z, t, t', u, hu, hu_comp, hu_symm, ht⟩ :=
    exists_eq_radicalElement_mul_actsOnFrame h_flag
  have hXκ : AgreesOnClosure S D (X * closurePart S κ) (g * κ) := hX.mul (.closurePart_self κ)
  have hX' :
      AgreesOnClosure S D (closurePart S (A.radicalElement c z)⁻¹ * (X * closurePart S κ)) u := by
    rw [← inv_mul_eq_of_eq_mul hu]
    exact .mul (.closurePart_self _) hXκ
  refine ⟨⟨_, u, t, t', γ, hX', hu_comp, hu_symm, ht⟩, rfl, Function.ne_iff.2 ⟨0, ?_⟩⟩
  -- Singularity removes the part of `h⁻¹`, and the level of `f` that of `κ`.
  have h_radical :
      A.partialMean B D T f (closurePart S (A.radicalElement c z)⁻¹ * (X * closurePart S κ)) =
        A.partialMean B D T f (X * closurePart S κ) := by
    rw [radicalElement_inv, closurePart_radicalElement] at hX' ⊢
    exact partialMean_radicalElement_mul hD hf hU h_shear hXκ.mem_frameStabilizer
      hX'.mem_frameStabilizer
  have h_level : A.partialMean B D T f (X * closurePart S κ) = A.partialMean B D T f X := by
    simp only [partialMean, ← mul_assoc, centreCoeff_mul_closurePart hK _ hκ]
  rwa [shiftedMean_apply_zero, h_radical, h_level]

namespace StraightPoint

variable (P : StraightPoint S A B D)

/-- Supports. Let `f` be automorphic and right invariant under the integral points supported on
`S ∪ S̄`, let `A`, `B` be adapted to the integral structure, let the frame of `D` be that of `B`
inside the complement of the plane split off by `A`, let `det T ≠ 0`, and let the partial mean f⁺ be
invariant under the shears for a nonempty set `U` of finite places at the points that fix the frame
of `D` off `S ∪ S̄`. Let no straight point whose function φ⁺ (`shiftedMean`) is not zero have a
smaller `dualIndex` (the denominator on `S ∪ S̄` of `det (siegelBracket T γ)⁻¹`) than `P`. If the
function φ⁺ of `P` is not zero at `a`, then `γ⁻¹ aᴴ t`, with `t = P.lineScalar`, is integral on
`S ∪ S̄`: the vector `aᴴ t` lies in the lattice spanned by `γ`. -/
lemma isIntMatrix_of_shiftedMean_ne_zero (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_min : ∀ Q : StraightPoint S A B D, A.shiftedMean B D T f Q.point ≠ 0 →
      dualIndex S T P.γ ≤ dualIndex S T Q.γ)
    {a : Matrix Unit p (𝔸 E)} (ha : A.shiftedMean B D T f P.point a ≠ 0) :
    IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)) := by
  -- Otherwise straightening the point n₊(a) P gives a larger lattice, with a smaller index.
  by_contra h_not
  have h_frame : (A.comp B).ActsOnFrame (A.lineShift B a * P.blockPoint)
      (fromBlocks P.lineScalar 0 (-(aᴴ * P.lineScalar)) P.γ) := by
    simp [← (adeleMatrix _).mul_assoc, P.actsOnFrame_comp, Matrix.mul_assoc, actsOnFrame_lineShift,
      fromBlocks_multiply]
  obtain ⟨κ, α, β, γ', hκ, h_flag⟩ :=
    exists_mem_stdLevel_actsOnFrame_fromBlocks A B (A.lineShift B a * P.blockPoint)
  obtain ⟨Q, rfl, hQ⟩ :=
    exists_straightPoint hK hf hD hU h_shear (P.agrees.lineShift_mul hD a) hκ h_flag ha
  have h_lt : dualIndex S T Q.γ < dualIndex S T P.γ :=
    dualIndex_lt_of_actsOnFrame hκ h_frame h_flag (P.isUnit_det hD)
      (isUnit_det_siegelBracket hT (P.isUnit_det hD)) (Q.isIntMatrix_siegelBracket hK hf hD hQ)
      fun h_neg ↦ h_not (by simpa using h_neg.neg)
  exact (h_min Q hQ).not_gt h_lt

/-- Periods. Let `A` split a hyperbolic plane off the hermitian space `W`, let `B` split the
complement `W₀` along an isotropic frame, and let the isotropic frame of `D` be the image in `W` of
that of `B` (`hD`). Let `f` be continuous and left invariant under the rational points of the
unitary group of `W` (`hf`), and let `det T ≠ 0`.

Let `S` be a set of finite places, `S̄` its conjugate, and `P` a straight point. On `S ∪ S̄` the
point `g = P.point` acts on the frame of `D` by `γ = P.γ` and scales the isotropic vector of
`A.symm` by `t' = P.dualScalar`; elsewhere it fixes the frame of `D`. The function
φ⁺ = `A.shiftedMean B D T f g` sends an adelic row `a` to f⁺(n₊(a) g), where n₊(a) is the shift
`A.lineShift B a` and f⁺(g) is the mean over rows `b` of the Fourier coefficient of `f` along `D`
at `T` at the point `A.symm.lineShift B b * g`. The function φ⁻ is the same for `A.symm`.

Suppose that `γ⁻¹ bᴴ t'` has entries integral on `S ∪ S̄` whenever φ⁻(b) ≠ 0 (`h_supp`), and that
`x` is a column with `siegelBracket T γ * x = δ⁻¹ γᴴ T γ x` integral on `S ∪ S̄` (`hx`), where δ is
the idele `invDifferentIdele E`. Then the row that is `(γ x t'ᴴ)ᴴ` on `S ∪ S̄` and zero elsewhere
is a period of φ⁺; `idemAdele S.conjClosure` is the adele that is 1 on `S ∪ S̄` and 0 elsewhere. -/
lemma shiftedMean_add_of_isIntMatrix {S : Set (FinPlace E)} {W : Space E n s} {W₁ : Space E n₁ s₁}
    {f : G E s → ℂ} {D : W.Splitting W₁ p} {T : Matrix p p E} {s₂ : n₂ → ℤˣ}
    {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)} {W₂ : Space E n₂ s₂}
    {A : W.Splitting W₀ Unit} {B : W₀.Splitting W₂ p} (P : StraightPoint S A B D)
    (hf : IsAutFunction W f) (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_supp : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar)))
    {x : Matrix p Unit (𝔸 E)} (hx : IsIntMatrix (closureIntegers S) (siegelBracket T P.γ * x))
    (y : Matrix Unit p (𝔸 E)) :
    A.shiftedMean B D T f P.point (y + idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ) =
      A.shiftedMean B D T f P.point y := by
  -- Left translation by n₊(a) multiplies φ⁻ by a character that is trivial on its support. So it
  -- does not change φ⁻, nor therefore φ⁺, which it translates by `a`.
  set a : Matrix Unit p (𝔸 E) := idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ with ha
  have h_char (b : Matrix Unit p (𝔸 E)) (hb : A.symm.shiftedMean B D T f P.point b ≠ 0) :
      (stdAddChar E (T.map toAdele * -(aᴴ * b)).trace : ℂ) = 1 := by
    let c : 𝔸 E := ((P.γ⁻¹ * (bᴴ * P.dualScalar))ᴴ * (siegelBracket T P.γ * x)) () ()
    have hc : -c ∈ closureIntegers S := neg_mem ((h_supp b hb).conjTranspose.mul hx () ())
    have h_trace : (T.map toAdele * -(aᴴ * b)).trace =
        idemAdele S.conjClosure * (invDifferentIdele E * -c) := by
      rw [mul_neg _ c, invDifferentIdele_mul_siegelBracket_apply (P.isUnit_det hD)]
      simp [ha]
    rw [h_trace, stdAddChar_idemAdele_mul,
      selfDualAddChar_eq_one_of_mem (mem_closureIntegers_iff.1 hc)]
  have h_minus : A.symm.shiftedMean B D T f (A.lineShift B a * P.point) =
      (1 : ℂ) • A.symm.shiftedMean B D T f P.point := by
    funext b
    rw [one_smul, shiftedMean_symm_lineShift_mul hD hf]
    rcases eq_or_ne (A.symm.shiftedMean B D T f P.point b) 0 with hb | hb
    · rw [hb, mul_zero]
    · rw [h_char b hb, one_mul]
  have h_plus : A.shiftedMean B D T f (A.lineShift B a * P.point) =
      (1 : ℂ) • A.shiftedMean B D T f P.point :=
    shiftedMean_symm_eq_smul (A := A.symm) hD hf hT h_minus
  calc A.shiftedMean B D T f P.point (y + a)
      = A.shiftedMean B D T f (A.lineShift B a * P.point) y :=
        (shiftedMean_lineShift_mul a y P.point).symm
    _ = A.shiftedMean B D T f P.point y := by rw [h_plus, one_smul]

/-- Let `f` be automorphic, let the frame of `D` be that of `B` inside the complement of the plane
split off by `A`, and let `det T ≠ 0`. Let the function φ⁺ (`shiftedMean`) of the straight point `P`
be nonzero. Suppose that `γ⁻¹ aᴴ t`, with `t = P.lineScalar`, is integral on `S ∪ S̄` at each `a` in
the support of φ⁺, and `γ⁻¹ bᴴ t'`, with `t' = P.dualScalar`, at each `b` in the support of φ⁻. Then
the inverse of `siegelBracket T γ = δ⁻¹ γᴴ T γ` is integral on `S ∪ S̄`: the lattice spanned by `γ`
contains its dual. -/
lemma isIntMatrix_inv_siegelBracket (hf : IsAutFunction W f)
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0)
    (h_ne : A.shiftedMean B D T f P.point ≠ 0)
    (h_plus : ∀ a : Matrix Unit p (𝔸 E), A.shiftedMean B D T f P.point a ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)))
    (h_minus : ∀ b : Matrix Unit p (𝔸 E), A.symm.shiftedMean B D T f P.point b ≠ 0 →
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar))) :
    IsIntMatrix (closureIntegers S) (siegelBracket T P.γ)⁻¹ := by
  -- A column `x` of the inverse gives a period `a` of φ⁺, the difference of two points of the
  -- support.
  intro i j
  let x : Matrix p Unit (𝔸 E) := replicateCol Unit fun k ↦ (siegelBracket T P.γ)⁻¹ k j
  let a : Matrix Unit p (𝔸 E) := idemAdele S.conjClosure • (P.γ * x * P.dualScalarᴴ)ᴴ
  have hx : IsIntMatrix (closureIntegers S) (siegelBracket T P.γ * x) := fun k _ ↦ by
    change (siegelBracket T P.γ * (siegelBracket T P.γ)⁻¹) k j ∈ closureIntegers S
    rw [mul_nonsing_inv _ (isUnit_det_siegelBracket hT (P.isUnit_det hD))]
    exact IsIntMatrix.one k j
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h_ne
  have hy_add : A.shiftedMean B D T f P.point (y + a) ≠ 0 :=
    (P.shiftedMean_add_of_isIntMatrix hf hD hT h_minus hx y).trans_ne hy
  have h_diff : P.γ⁻¹ * ((y + a)ᴴ * P.lineScalar) - P.γ⁻¹ * (yᴴ * P.lineScalar) = idemAdele
    S.conjClosure • x := by
    simp [a, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, P.conjTranspose_mul,
      P.isUnit_det hD]
  have h_part := (h_plus _ hy_add).sub (h_plus y hy)
  rw [h_diff] at h_part
  simpa [x, mem_closureIntegers_iff, ← mul_assoc] using h_part i ()

end StraightPoint

/-- After Freitag: a singular form is governed by its unimodular coefficients.

Let `f` be an automorphic function that is right invariant under the integral points supported on
`S ∪ S̄` (`hK`, `hf`), and let the splittings `A`, `B` be adapted to the integral structure. Let the
frame of `D` be that of `B` inside the complement of the plane split off by `A` (`hD`), let
`det T ≠ 0`, and let `U` be a nonempty set of finite places. Suppose that the partial means f⁺ and
f⁻ are invariant under the shears for `U` (`ShearInvariant … (idemAdele U)`; in the proof this lets
f⁺ drop a left factor `A.radicalElement c z` taken on `S ∪ S̄`) at the points that fix the frame of
`D` off `S ∪ S̄` (`h_shear`, `h_shear_symm`). Suppose that the Fourier coefficient of `f` along `D`
at `T` vanishes at the points that act on the frame by `γ` on `S ∪ S̄` and trivially elsewhere,
whenever `siegelBracket T γ = δ⁻¹ γᴴ T γ` and a left inverse of it are integral on `S ∪ S̄`
(`h_unimodular`). Then the coefficient vanishes at all points that fix the frame of `D` off
`S ∪ S̄`. -/
theorem centreCoeff_eq_zero_of_unimodular (hK : HasLevel f (stdLevel E n ⊓ supportedOn n S))
    (hf : IsAutFunction W f)
    {T : Matrix p p E} {s₂ : n₂ → ℤˣ} {W₀ : Space E ((p ⊕ p) ⊕ n₂) (hyperbolicSigns p ⊕ᵥ s₂)}
    {W₂ : Space E n₂ s₂} {U : Set (FinPlace E)}
    (A : W.Splitting W₀ Unit) (B : W₀.Splitting W₂ p) [IsBaseAdapted A] [IsBaseAdapted B]
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (hT : T.det ≠ 0) (hU_ne : U.Nonempty)
    (h_shear : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.ShearInvariant B D T f (idemAdele U) g)
    (h_shear_symm : ∀ g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure),
      A.symm.ShearInvariant B D T f (idemAdele U) g)
    (h_unimodular : ∀ (X : G E s) (γ : Matrix p p (𝔸 E)),
      D.ActsOnFrame X (idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1) →
      IsPrimitiveMatrix (closureIntegers S) (siegelBracket T γ) → D.centreCoeff T f X = 0)
    {g : G E s} (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    D.centreCoeff T f g = 0 := by
  -- Otherwise some straight point has φ⁺ ≠ 0. For one with the least index, φ⁺ and φ⁻ are supported
  -- on its lattice up to the scales `P.lineScalar`, `P.dualScalar`. The lattice is then self-dual,
  -- and `h_unimodular` makes φ⁺ zero.
  by_contra hg_ne
  have h_exists : {P : StraightPoint S A B D | A.shiftedMean B D T f P.point ≠ 0}.Nonempty := by
    -- φ⁺ determines the coefficient at `g`, so it is not zero; straighten a shift of `g`
    obtain ⟨a, ha⟩ := Function.ne_iff.1 <|
      mt (centreCoeff_eq_zero_of_shiftedMean_eq_zero hD hf hT) hg_ne
    obtain ⟨κ, α, β, γ, hκ, h_flag⟩ :=
      exists_mem_stdLevel_actsOnFrame_fromBlocks A B (A.lineShift B a * g)
    obtain ⟨P, -, hP⟩ := exists_straightPoint hK hf hD hU_ne h_shear
      (AgreesOnClosure.lineShift_mul hD ⟨rfl, hg⟩ a) hκ h_flag ha
    exact ⟨P, hP⟩
  obtain ⟨P, hP, h_least⟩ :=
    (measure fun P : StraightPoint S A B D ↦ dualIndex S T P.γ).wf.has_min _ h_exists
  have h_min (Q : StraightPoint S A B D) (hQ : A.shiftedMean B D T f Q.point ≠ 0) :
      dualIndex S T P.γ ≤ dualIndex S T Q.γ := not_lt.1 (h_least Q hQ)
  have h_min_symm (Q : StraightPoint S A.symm B D) (hQ : A.symm.shiftedMean B D T f Q.point ≠ 0) :
      dualIndex S T P.γ ≤ dualIndex S T Q.γ :=
    h_min Q.symm (mt (shiftedMean_symm_eq_zero hD hf hT) hQ)
  have h_plus (a : Matrix Unit p (𝔸 E)) (ha : A.shiftedMean B D T f P.point a ≠ 0) :
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (aᴴ * P.lineScalar)) :=
    P.isIntMatrix_of_shiftedMean_ne_zero hK hf hD hT hU_ne h_shear h_min ha
  have h_minus (b : Matrix Unit p (𝔸 E)) (hb : A.symm.shiftedMean B D T f P.point b ≠ 0) :
      IsIntMatrix (closureIntegers S) (P.γ⁻¹ * (bᴴ * P.dualScalar)) :=
    P.symm.isIntMatrix_of_shiftedMean_ne_zero hK hf hD hT hU_ne h_shear_symm h_min_symm hb
  have h_prim : IsPrimitiveMatrix (closureIntegers S) (siegelBracket T P.γ) :=
    ⟨P.isIntMatrix_siegelBracket hK hf hD hP, _,
      P.isIntMatrix_inv_siegelBracket hf hD hT hP h_plus h_minus,
      nonsing_inv_mul _ (isUnit_det_siegelBracket hT (P.isUnit_det hD))⟩
  obtain ⟨Y, v, hY, hv, hY_ne⟩ := P.exists_centreCoeff_ne_zero hD hP
  exact hY_ne (h_unimodular Y P.γ (hY.actsOnFrame hv) h_prim)

end SingularForms

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineGaussSums
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts

Let `s` be an integral `b × n` matrix over a semilocal field (`New.SemilocalField`) with compact
open subring `O`, and let `χ` be a character; where `χ` is tame (`TameLocalChar`), `invOnUnits χ` is
locally constant and `χ` has absolute value one on units of `O`. The file constructs the standard
pair of partners attached to `s`. Finally it describes the Fourier coefficients `H.centreCoeff T`
along a splitting `H` of a hermitian space `X` of an equivariant lift `𝒟`
(`New.Exchange.IsEquivariantLift`) on a space `M` of local data.

## Main definitions and results

* `New.stdColDatum`: `y ↦ χ⁻¹ (det (s y))` for integral `y` with `det (s y)` a unit of `O`, else
  zero.
* `New.stdRowDatum`: `x ↦ χ⁻¹ (det (s; x))` if `s` stacked on `x` lies in `GL_n(O)`, else zero.
* `New.areMatched_stdRowDatum_stdColDatum`: these two are partners (`New.AreMatched`): they are
  carried by the blocks of rows of `k⁻¹` and of columns of `k`, for `k ∈ GL_n(O)`, and their values
  there differ by the factor `χ (det k)`.
* `New.Exchange.map_shear_stdColDatum_eq`: if a linear form is invariant, on a space `M` of
  Schwartz–Bruhat functions, under the shears `y ↦ y + u z s y`, then it takes the same value on the
  standard datum `New.stdColDatum χ s` and on its composite with `y ↦ y + u r y`, when both lie in
  `M`, `s` is integral, `s u = 0` and `r u = 0`.
* `New.Exchange.exists_lineTerm_localDatum`: the operator `New.Exchange.lineTerm`, the term along a
  line split off each of two hermitian spaces, sends a standard datum for the large pair of spaces
  to a scalar times a standard datum for the small pair. The scalar at the adele `x` depends on
  `a = x κ⁻¹`, where κ is a fixed idele. It is zero unless `a` is integral outside `S ∪ S̄` and both
  `a` and `ϖ ā` are units of `O` at the set `S` of places where `χ` is read. Then it is
  `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, where `l β` is a nonzero constant for each of the two terms `β` and
  `|γ|²` is the inverse of the order of the residue ring.
* `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff`: the coefficient at a point is a linear
  functional of the datum. A shear of the datum by `z` along the centre of the radical multiplies it
  by the additive character at `S` of `tr (T_S z)`, where `T_S` is the component at `S` of the
  product of `T` with the inverse of the idele `invDifferentIdele E`.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.invOnUnits`: `χ⁻¹` on the units of `O`, zero elsewhere.
* `New.Space.Splitting.centreCoeff`: `H.centreCoeff T D g` is the mean of
  `ψ (tr (T M)) * D (H.radicalCentre M * g)` over adelic matrices `M` modulo rational ones;
  `H.radicalCentre M` has matrix `1 + H.kAdelic * (M - Mᴴ) * H.lCoord`.
* `New.Exchange.SplitTameChar`: A character ν of the idele classes of norm one with positive weight
  at every infinite place, whose tame part is non-trivial exactly on a non-empty finite set S of
  places disjoint from its conjugate.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` and
`Lib.SiegelWeil.SingularForms.UnimodularCoefficients` for sources.
-/

noncomputable section

/-! ## The standard pair of partners attached to an integral matrix -/

/-! ## Shear invariance of linear forms on the standard datum -/

/-! ## Terms along a line as Gauss sums -/

/-!
## Fourier coefficients of an equivariant lift as functionals of the datum

Here `S = 𝔠.ramifiedPlaces`, and `componentsAt 𝔠` takes the components of an adele at `S`.

* `New.Exchange.IsEquivariantLift.apply_shear`: translation by an element supported on `S ∪ S̄` that
  is a shear at `S` corresponds to a shear of the datum.
-/

namespace New.Exchange.IsEquivariantLift

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.G _root_.GRHReadable.New.Space.Splitting

variable {E n₀ a b m p : Type} [Field E] [CMType E] [WeilData E] [Fintype a] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {r : m → ℤˣ} {X : Space E m r}
  {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
  {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}

omit [WeilData E] in
/-- An element of the adelic unitary group with matrix `1 + (e C - ē C')`, where `e` is the
idempotent of `S`, is trivial at infinity, is supported on `S ∪ S̄` and has component `1 + C`
at `S`. -/
lemma components_of_mat_eq_one_add (g : G E r) (C C' : Matrix m m (𝔸 E))
    (hg : g.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C')) :
    ((1, g.2) : G E r) = g ∧ g.2 ∈ New.Gf.supportedOn m 𝔠.ramifiedPlaces ∧
      (atPlaces 𝔠.ramifiedPlaces g.2).1 = (1 + C).map (componentsAt 𝔠) := by
  refine ⟨?_, ?_, ?_⟩
  · -- both idempotents vanish at infinity
    aesop (add simp [Prod.ext_iff, funext_iff, one_apply, ext_iff.symm])
  · -- both idempotents vanish at the places outside `S ∪ S̄`
    aesop (add simp [Gf.supportedOn, Gf.atPlace, star_idem, one_apply, ext_iff.symm, Prod.ext_iff,
      funext_iff])
  · -- at the places of `S` the first idempotent is `1` and the second is `0`
    aesop (add simp [atPlaces, 𝔠.star_notMem, funext_iff, star_idem, one_apply, ext_iff.symm,
      Prod.ext_iff])

end New.Exchange.IsEquivariantLift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.TargetZeroTerm
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Zero terms of the mixed models of the Weil representation at the real places

The hermitian space `W'` splits as an isotropic line, `W` and a dual line (the splitting
`A : W'.Splitting W Unit`), and `V'` splits as an isotropic line `B`, `V` and a dual line (the
splitting `X : V'.Splitting V Unit`). This file studies the zero term along `Hom(W, B)` of slices of
vectors in the mixed models of the Weil representation at the real places.

## Main definitions and results

* `New.Exchange.realTargetZeroTerm W X`: the zero term along `Hom(W, B)` at the real places.
* `New.Exchange.lineTermReal_true_eq_realTargetZeroTerm`: the real part of the line term is this
  zero term of a slice.
* `New.Exchange.exists_realTargetZeroTerm_eq`: every Schwartz vector is such a zero term.
* `New.Exchange.realSlice_realPairWeil`, `New.Exchange.exists_realTargetZeroTerm_realPairWeil`: real
  points of the target group act on slices, and those with `lineVector X` as an eigenvector at every
  place act on zero terms when `2 ∣ card n`.

Notions from other files:
* `New.Space.Splitting V' V p`: a decomposition of `V'` into isotropic frames `l`, `k` with `p`
  columns and an isometric copy of `V`; `kAdelic`, `lAdelic`, `iAdelic` are its adelic frames, and
  `IsBaseAdapted` says that together they are orthonormal at the infinite places and integral at the
  finite places.
* `homSource`, `homTarget`: the splittings of `Hom(W', V')` over `Hom(W, V')` and of `Hom(W, V')`
  over `Hom(W, V)` induced by `A` and by `X`; `zeroTerm` is the zero term of a splitting.
* `IsAdapted.mixedModel`: the mixed model at the real places of a splitting adapted to a basis; its
  `slice` at a point, and `realSlice` for the splitting `homSource`, map the Fock space `PairFock`
  of one space of homomorphisms to that of a smaller one.
* `lineTerm`, `lineTermReal`: the operator that translates along the line and takes both zero terms,
  and its real part; `realPairWeil γ γ'` is the real Weil action of a pair with weights.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## The zero term along `Hom(W, B)` at the real places

The real part `lineTermReal A X true a` of the line term is the zero term along `Hom(W, B)` of the
slice along `A` at `a` times the frame of `B` (`lineTermReal_true_eq_realTargetZeroTerm`). Every
Schwartz vector for `(W, V)` is such a zero term (`exists_realTargetZeroTerm_eq`).
-/

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

/-!
## Real points of the target group on slices and zero terms

The slice along `A` of `h v` at `x` is `h` applied to the slice of `v` at `h⁻¹ x`, for real `h`
(`realSlice_realPairWeil`). A real point that preserves the line `B` acts on the zero term along
`Hom(W, B)` through a real point of `U(V)`, a phase and a power of the modulus
(`exists_realTargetZeroTerm_realPairWeil`). Both statements are the real parts of the adelic laws of
the mixed models.
-/

section RealSliceLaws

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.WeilData

/-- The component at the infinite place `w` of the vector that spans the isotropic line of `X`. -/
def lineVector (w : InfinitePlace E) : r' → ℂ := fun i : r' ↦ (X.kAdelic i ()).1 w

end RealSliceLaws

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.NegativeIndices
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta coefficients vanish off negative forms

This file finds a unit vector, supported on the negative signs, that kills the columns of a
frame. The rotations of its line lie in the maximal compact subgroup of `U (signMatrix s)`. It
shows that a polynomial whose Fock vector is fixed by the compact stabiliser of the frame is zero.
It proves that right translation by an element of a compact subgroup preserves the left Haar
measure. Here `New.Exchange.negCount s` is the number of signs `-1`.

## Main definitions and results

* `New.Exchange.centreCoeff_eq_zero_of_not_representedBy`: a Fourier coefficient of the theta
  integral `New.Exchange.thetaIntegral` vanishes, under conditions on weights, signs and
  integrability, at an invertible form that fails to be negative definite at some real place. After
  unfolding, the coefficient is an integral modulo the stabiliser of a frame, and the mean of the
  integrand over a compact subgroup is an invariant functional on Fock space, which is zero.
* `New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero`: let a compact group act by bounded operators
  `ρ g` on a Banach space, and let `W` be a stable subspace of finite dimension in which only `0` is
  fixed. Then an invariant bounded functional `l` vanishes at every vector of `W` with continuous
  orbit: the mean of the orbit is a fixed vector of `W`.

Notions from other files:
* `thetaIntegral S T α β f`: the integral over `[U(T)]` of the theta kernel of the datum `f`.
* `PairFock E s t`, `realPairWeil`: the Fock space of the pair and its real Weil representation.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

section NonnegativeVanishing

open _root_.GRHReadable.New _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Space _root_.Pointwise _root_.Pi _root_.MeasureTheory.Pi _root_.Fintype _root_.MulAction _root_.ComplexConjugate _root_.ComplexOrder _root_.MatrixOrder _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.Finset _root_.Finset _root_.CStarAlgebra _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.DiscreteSeries

section Rotation

open _root_.MvPolynomial hiding funext_iff

variable {E : Type} [Field E] [NumberField E] {a b n : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ}

/-- Let `s` be a vector of signs and `U (signMatrix s)` the unitary group of the diagonal Hermitian
form with entries `s` (`u.val.val` is the matrix of `u`). If the Gram matrix of the columns of `x`
for this form is not of the form `-cᴴ * c` for any `c`, then some element of the group carries a
vector in the span of the columns to the positive basis vector `i`. -/
lemma New.Exchange.exists_unitary_mulVec_eq_single {i : n} (hs_pos : s i = 1) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ (u : U (signMatrix s)) (v : b → ℂ), (u.val.val * x) *ᵥ v = Pi.single i 1 := by
  have hs_herm : (signMatrix s)ᴴ = signMatrix s := Fock.conjTranspose_signMatrix
  have h_herm : (xᴴ * signMatrix s * x).IsHermitian := isHermitian_conjTranspose_mul_mul x hs_herm
  -- the Gram form is not negative semidefinite, so it represents `1`
  have h_not_nsd : ¬(-(xᴴ * signMatrix s * x)).PosSemidef := fun h_psd ↦ by
    obtain ⟨c, hc⟩ := nonneg_iff_eq_star_mul_self.mp h_psd.nonneg
    exact hx ⟨c, by simpa [neg_eq_iff_eq_neg, star_eq_conjTranspose] using hc.symm⟩
  obtain ⟨v, -, hv⟩ := exists_mem_dotProduct_mulVec_eq_one h_herm ⊤ fun h_nonpos ↦ h_not_nsd <|
    .of_dotProduct_mulVec_nonneg h_herm.neg fun v ↦ by simpa [neg_mulVec] using h_nonpos v trivial
  -- `x v` and the basis vector `i` both have length `1`, so Witt's theorem maps one to the other
  have x_length : star (x *ᵥ v) ⬝ᵥ signMatrix s *ᵥ x *ᵥ v = 1 := by
    rw [← hv, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have i_length : star (basisFun ℂ n i) ⬝ᵥ signMatrix s *ᵥ basisFun ℂ n i = 1 := by
    simp [signMatrix, hs_pos]
  obtain ⟨u, hu⟩ : ∃ u : U (signMatrix s),
      u.val.val * replicateCol Unit (x *ᵥ v) = replicateCol Unit (basisFun ℂ n i) := by
    refine witt ⟨.I, by simp⟩ hs_herm IsHermitianInvolution.isUnit
      (.of_ne_zero fun h ↦ by simp [h] at x_length) (.of_ne_zero ((basisFun ℂ n).ne_zero i)) ?_
    ext
    simp only [conjTranspose_replicateCol, ← replicateRow_vecMul,
      replicateRow_mul_replicateCol_apply, ← dotProduct_mulVec, x_length, i_length]
  exact ⟨u, v, by simpa [← replicateCol_mulVec] using hu⟩

/-- Let `s` have `card b` more negative signs than `t`, and let the positive basis vector `i` be in
the span of the columns of `x`. There is a unit vector `r`, supported on the negative signs of `s`,
that kills the columns of `x` and the columns `j` of `y` with `t j = -1`. -/
lemma New.Exchange.exists_unit_dotProduct_col_eq_zero {a b n : Type} [Fintype a] [Fintype b]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ} {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) (y : n → a → ℂ) :
    ∃ r : n → ℂ, (∀ j : b, (r ⬝ᵥ fun k : n ↦ x k j) = 0) ∧
      (∀ j : a, t j = -1 → (r ⬝ᵥ fun k : n ↦ y k j) = 0) ∧
      (∀ k : n, s k ≠ -1 → r k = 0) ∧ r ⬝ᵥ star r = 1 := by
  -- the kernel of `f` is cut out by the three linear conditions
  let f : (n → ℂ) →ₗ[ℂ] ((b → ℂ) × ({j // t j = -1} → ℂ)) × ({k // s k ≠ -1} → ℂ) :=
    (x.vecMulLinear.prod (of fun k (j : {j // t j = -1}) ↦ y k j).vecMulLinear).prod
      (.funLeft ℂ ℂ Subtype.val)
  suffices h_ker : ∃ r ∈ f.ker, star r ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ r = 1 by
    simpa [f, funext_iff, dotProduct_comm (star _), and_assoc, vecMul] using h_ker
  -- otherwise `f` is injective, so onto by `h_negCount`; but `hv` ties two of its coordinates
  refine exists_mem_dotProduct_mulVec_eq_one isHermitian_one f.ker fun h_nonpos ↦ ?_
  have f_inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun r hr ↦ by
    simpa [(dotProduct_star_self_nonneg r).ge_iff_eq'] using h_nonpos r hr
  have h_rank : Module.finrank ℂ (n → ℂ) =
      Module.finrank ℂ (((b → ℂ) × ({j // t j = -1} → ℂ)) × ({k // s k ≠ -1} → ℂ)) := by
    have h_count : card b + card {j // t j = -1} = card {k // s k = -1} := h_negCount
    simp [h_count, Nat.add_sub_cancel' (card_subtype_le _)]
  obtain ⟨r, hr⟩ : ∃ r : n → ℂ, f r = (0, 1) := (f.linearEquivOfInjective f_inj h_rank).surjective _
  obtain ⟨⟨r_x, -⟩, r_eq_one⟩ : (r ᵥ* x = 0 ∧ ∀ j : a, t j = -1 → (r ⬝ᵥ fun k ↦ y k j) = 0) ∧
      ∀ k : n, s k ≠ -1 → r k = 1 := by
    simpa [f, funext_iff, vecMul] using hr
  have h_coord : r i = r ᵥ* x ⬝ᵥ v := by simp [← dotProduct_mulVec, hv]
  simp [r_x, r_eq_one i (by simp [hs_pos])] at h_coord

/-- Let `s` be a vector of signs and `U (signMatrix s)` the unitary group of the diagonal Hermitian
form with entries `s`; its maximal compact subgroup `maxCompactU s` consists of its elements that
are also unitary for the standard form. Let `r` be a unit vector supported on the negative signs,
and `|η| = 1`. The rotation by `conj η` of the line of `star r` lies in `maxCompactU s`. -/
lemma New.Exchange.exists_mem_maxCompactU_eq_rotation {r : n → ℂ}
    (r_supp : ∀ k : n, s k ≠ -1 → r k = 0) (r_unit : r ⬝ᵥ star r = 1) {η : ℂ}
    (hη : η * conj η = 1) :
    ∃ c ∈ maxCompactU s, c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r := by
  set P : Matrix n n ℂ := vecMulVec (star r) r with hP
  have P_herm : Pᴴ = P := by simp [hP]
  have P_sq : P * P = P := by simp [hP, vecMulVec_mul_vecMulVec, r_unit]
  have sign_P : signMatrix s * P = -P := by
    ext j k
    by_cases hj : s j = -1 <;> simp [hP, signMatrix, vecMulVec_apply, hj, r_supp j]
  have P_sign : P * signMatrix s = -P := by simpa [P_herm] using congrArg conjTranspose sign_P
  have h_adjoint : (1 + (conj η - 1) • P)ᴴ = 1 + (η - 1) • P := by simp [P_herm]
  -- the rotation preserves every form `J` with `J * P = P * J = ε • P`, as `η * conj η = 1`
  have h_form {J : Matrix n n ℂ} (ε : ℂ) (h_left : J * P = ε • P) (h_right : P * J = ε • P) :
      (1 + (conj η - 1) • P)ᴴ * J * (1 + (conj η - 1) • P) = J := by
    simp only [h_adjoint, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      h_left, h_right, P_sq]
    linear_combination (norm := module) hη • ε • P
  exact ⟨U.of IsHermitianInvolution.isUnit _ (h_form (-1) (by simp [sign_P]) (by simp [P_sign])),
    h_form 1 (by simp) (by simp), rfl⟩

open _root_.NumberField (InfinitePlace)

omit [NumberField E] in
/-- An element of the maximal compact subgroup, placed at `τ`, is block diagonal at every place. -/
lemma New.Exchange.mulSingle_mem_blockDiagAlg (τ : InfinitePlace E) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (w : InfinitePlace E) :
    ((mulSingle τ c : GInf E s) w).val.val ∈ blockDiagAlg s := by
  obtain rfl | hw := eq_or_ne w τ <;> simp [mem_maxCompactU.mp c_mem, *]

/-- Let `c` be the rotation by `conj η`, `|η| = 1`, of the line of `star r`, for a unit vector `r`
supported on the negative signs of `s`. Placed at `τ`, it acts on the vector of `P` by a
substitution times `η ^ N`, where `N` is the number of positive signs of `t` minus `μ τ`. For each
`j` the substitution multiplies `∑ i, conj (r i) • X (τ, i, j)` by `conj η` if `t j = -1`, and
`∑ i, r i • X (τ, i, j)` by `η` if `t j = 1`. It fixes the combinations of the `X (τ, i, j)`
orthogonal to these, and all variables at other places. -/
lemma New.Exchange.realPairWeil_rotation_polyVector {τ : InfinitePlace E} {N : ℕ}
    (hN : μ τ + N = negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {η : ℂ} (hη : η * conj η = 1) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (hc : c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
      η ^ N • polyVector (realSigns E (homSigns t s)) (aeval (fun (w, k, j) ↦ X (w, k, j) +
        if w ≠ τ then 0
        else if t j = -1 then ((conj η - 1) * r k) • ∑ i : n, conj (r i) • X (τ, i, j)
        else ((η - 1) * conj (r k)) • ∑ i : n, r i • X (τ, i, j)) P) := by
  have c_inv : c⁻¹.val.val = 1 + (η - 1) • vecMulVec (star r) r :=
    ((coe_units_inv c.val).trans (maxCompactU.coe_inv ⟨c, c_mem⟩)).trans (by simp [hc])
  -- the positive block of `c` is `1`, and the negative block has determinant `η⁻¹`
  have pos_det : principalMinor c.val.val (s · = 1) = 1 := by
    have proj_r : posProj s *ᵥ star r = 0 := by
      simp +contextual [funext_iff, posProj, r_supp, mulVec]
    simp [hc, principalMinor_eq_det, ← posProj.eq_1, mul_vecMulVec, proj_r]
  have neg_det : principalMinor c.val.val (s · = -1) = η⁻¹ := by
    have neg_r : (diagonal fun k : n ↦ if s k = -1 then (1 : ℂ) else 0) *ᵥ star r = star r :=
      funext fun k ↦ by simpa [mulVec_diagonal, eq_comm (a := (0 : ℂ))] using r_supp k
    -- a rank one update of the identity
    have c_det : (1 + (conj η - 1) • vecMulVec (star r) r).det = η⁻¹ := by
      rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_mul_comm]
      simp [r_unit, eq_inv_of_mul_eq_one_right hη]
    simp [hc, principalMinor_eq_det, mul_vecMulVec, neg_r, c_det]
  rw [realPairWeil_polyVector (hx := by simp) (hy := mulSingle_mem_blockDiagAlg τ c_mem),
    Fintype.prod_eq_single τ fun w hw ↦ by simp [hw]]
  congr 1
  · simp [pos_det, neg_det, eq_sub_of_add_eq hN, negCount]
  -- a variable is moved by a column of `c` if `s k = t j`, and by a row of `c⁻¹` otherwise
  refine congrArg (fun σ ↦ polyVector _ (aeval σ P)) (funext fun ⟨w, k, j⟩ ↦ ?_)
  obtain rfl | hw := eq_or_ne w τ
  · simp only [mulSingle_eq_same, c_inv, hc]
    by_cases hk : s k = -1
    · by_cases hj : t j = -1 <;>
        simp [hk, hj, eq_comm (a := (-1 : ℤˣ)), Matrix.one_apply, vecMulVec_apply, add_smul,
          sum_add_distrib, smul_sum, smul_smul, mul_assoc, mul_comm (r k)]
    · simp [r_supp k hk, Matrix.one_apply, vecMulVec_apply]
  · simp [hw, Matrix.one_apply]

/-- Let `μ τ` be less than the number `negCount (-t)` of positive signs of `t`, and let `r` be a
unit vector supported on the negative signs of `s`. If the elements `1 + δ • star r rᵀ` of the
maximal compact subgroup `maxCompactU s`, placed at `τ` (`mulSingle`) and `1` elsewhere, fix the
vector of `P`, then `P` vanishes at every point `z` at which the variables
`∑ k, conj (r k) • X (τ, k, j)` with `t j = -1` vanish. -/
lemma New.Exchange.eval_eq_zero_of_rotation_fixed {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, ∀ δ : ℂ, c.val.val = 1 + δ • vecMulVec (star r) r →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P)
    {z : InfinitePlace E × n × a → ℂ}
    (hz : ∀ j : a, t j = -1 → ∑ k : n, conj (r k) * z (τ, k, j) = 0) : eval z P = 0 := by
  -- At `z` the rotation by `conj η` brings in only nonnegative powers of `η`, and the vacuum a
  -- positive power. So `eval z P` is the value on the unit circle of a polynomial `g` with
  -- `g 0 = 0`, which is zero by the mean value property.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, μ τ + M.succ = negCount (-t) := hμ.dest
  -- the substitution moves `z` to `z + (η - 1) • z'`
  let z' : InfinitePlace E × n × a → ℂ := fun (w, k, j) ↦
    if w ≠ τ ∨ t j = -1 then 0 else conj (r k) * ∑ i : n, r i * z (τ, i, j)
  let g (η : ℂ) : ℂ := η ^ M.succ * eval (z + (η - 1) • z') P
  have h_circle (η : ℂ) (hη : η * conj η = 1) : g η = eval z P := by
    obtain ⟨c, c_mem, hc⟩ := exists_mem_maxCompactU_eq_rotation r_supp r_unit hη
    let σ : InfinitePlace E × n × a → MvPolynomial (InfinitePlace E × n × a) ℂ :=
      fun (w, k, j) ↦ X (w, k, j) + if w ≠ τ then 0
        else if t j = -1 then ((conj η - 1) * r k) • ∑ i : n, conj (r i) • X (τ, i, j)
        else ((η - 1) * conj (r k)) • ∑ i : n, r i • X (τ, i, j)
    have h_poly : η ^ M.succ • aeval σ P = P :=
      polyVector_injective (ε := realSigns E (homSigns t s)) <| by
        rw [map_smul, ← realPairWeil_rotation_polyVector hM r_supp r_unit hη c_mem hc,
          h_fixed c c_mem _ hc]
    have h_point : (fun p ↦ aeval z (σ p)) = z + (η - 1) • z' := by
      funext ⟨w, k, j⟩
      by_cases hw : w = τ <;> by_cases hj : t j = -1 <;> simp [σ, z', hw, hj, hz j, mul_assoc]
    calc g η = η ^ M.succ * aeval z (aeval σ P) := by rw [comp_aeval_apply, h_point, aeval_eq_eval]
      _ = eval z P := by rw [aeval_eq_eval, ← smul_eval, h_poly]
  have g_diff : Differentiable ℂ g := by simpa only [g, eval_eq'] using by fun_prop
  calc eval z P = ∫ θ : UnitAddCircle, g θ.toCircle := by
        simp [h_circle, Circle.norm_coe, RCLike.mul_conj, Measure.real]
    _ = 0 := by simp [integral_comp_toCircle_eq_apply_zero g_diff.differentiableOn, g]

/-- Let a compact group act by bounded operators `ρ g` on a Banach space, and let `W` be a stable
subspace of finite dimension in which only `0` is fixed. Then an invariant bounded functional `l`
vanishes at every vector of `W` with continuous orbit: the mean of the orbit is a fixed vector of
`W`. -/
lemma New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (ρ : G →* V →L[ℂ] V) {W : Submodule ℂ V}
    [FiniteDimensional ℂ W] (h_stable : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ g : G, ρ g w = w) → w = 0) {l : V →L[ℂ] ℂ}
    (l_inv : ∀ (g : G) (v : V), l (ρ g v) = l v) {v : V} (hv : v ∈ W)
    (h_cont : Continuous fun g : G ↦ ρ g v) : l v = 0 := by
  borelize G
  let κ : Measure G := haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨haarMeasure_self⟩
  have h_int : Integrable (fun g : G ↦ ρ g v) κ := integrable_of_compactSpace h_cont
  have mean_mem : ∫ g : G, ρ g v ∂κ ∈ W :=
    (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional
      (.of_forall fun g ↦ h_stable g v hv) h_int
  have mean_fixed (k : G) : ρ k (∫ g : G, ρ g v ∂κ) = ∫ g : G, ρ g v ∂κ := by
    simpa [← (ρ k).integral_comp_comm h_int] using integral_mul_left_eq_self (ρ · v) k
  calc l v = l (∫ g : G, ρ g v ∂κ) := by simp [← l.integral_comp_comm h_int, l_inv]
    _ = 0 := by rw [h_fixed _ mean_mem mean_fixed, map_zero]

omit [DecidableEq b] in
/-- Let the weight `μ τ` be less than the number `negCount (-t)` of positive signs of `t`. Let `s`
have `card b` more negative signs than `t`, and let the positive basis vector `i` be in the span of
the columns of `x`. Suppose every `c` in `maxCompactU s` with `c * x = x`, placed at `τ` and acting
by `realPairWeil μ 0`, fixes the Fock vector `polyVector` of a polynomial `P`. Then `P = 0`. -/
lemma New.Exchange.eq_zero_of_stabilizer_fixes_polyVector {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, c.val.val * x = x →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P) : P = 0 := by
  -- For each point `z`, counting dimensions gives a line in the span of the negative basis vectors,
  -- spanned by `star r`, that is orthogonal to `x` and whose variables with `t j = -1` vanish at
  -- `z`. The rotations of this line fix `x`.
  refine MvPolynomial.funext fun z ↦ ?_
  obtain ⟨r, r_x, r_z, r_supp, r_unit⟩ :=
    exists_unit_dotProduct_col_eq_zero hs_pos h_negCount hv fun k j ↦ conj (z (τ, k, j))
  have rotation_fixes (δ : ℂ) : (1 + δ • vecMulVec (star r) r) * x = x := by
    simp [← Matrix.ext_iff, r_x, Matrix.add_mul, vecMulVec_mul, vecMulVec_apply, vecMul]
  have hz (j : a) (hj : t j = -1) : ∑ k : n, conj (r k) * z (τ, k, j) = 0 := by
    simpa [dotProduct] using congrArg conj (r_z j hj)
  refine eval_eq_zero_of_rotation_fixed hμ r_supp r_unit (fun c c_mem δ hc ↦ ?_) hz
  exact h_fixed c c_mem (by rw [hc, rotation_fixes])

/-- An element `c` of the maximal compact subgroup, placed at `τ`, maps the Fock vector of a
homogeneous polynomial of degree `d` to the Fock vector of another such polynomial. -/
lemma New.Exchange.realPairWeil_mulSingle_mem_map_homogeneousSubmodule (τ : InfinitePlace E)
    {c : U (signMatrix s)} (c_mem : c ∈ maxCompactU s) {d : ℕ}
    {P : MvPolynomial (InfinitePlace E × n × a) ℂ} (hP : P.IsHomogeneous d) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) ∈
      (homogeneousSubmodule (InfinitePlace E × n × a) ℂ d).map
        (polyVector (realSigns E (homSigns t s))) := by
  -- `c` acts by a scalar times a linear substitution, which keeps the degree
  rw [realPairWeil_polyVector (hx := by simp) (hy := mulSingle_mem_blockDiagAlg τ c_mem)]
  refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
  rw [mem_homogeneousSubmodule, ← one_mul d]
  refine hP.aeval _ fun p ↦ ?_
  -- each variable goes to a linear form
  exact IsHomogeneous.sum _ _ 1 fun i _ ↦ IsHomogeneous.sum _ _ 1 fun j _ ↦
    (homogeneousSubmodule _ ℂ 1).smul_mem _ (isHomogeneous_X ℂ _)

/-- Let the weight `μ τ` be less than the number `negCount (-t)` of positive signs of `t`. Let `s`
have a positive sign, and `card b` more negative signs than `t`. Let the Gram matrix of the columns
of `x` not be of the form `-cᴴ * c`. For some isometry `u` at the place `τ`, a functional on Fock
space that is invariant under the compact stabiliser of `u * x`, acting by the real Weil
representation of weight `μ` (`realPairWeil`), is zero. -/
lemma New.Exchange.exists_isometry_fock_functional_eq_zero (τ : InfinitePlace E)
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ u : U (signMatrix s), ∀ l : PairFock E t s →L[ℂ] ℂ,
      (∀ c ∈ maxCompactU s, c.val.val * (u.val.val * x) = u.val.val * x →
        ∀ v : PairFock E t s, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0 := by
  -- By Witt's theorem choose `u` with the positive basis vector `i` in the span of `u x`. The
  -- compact stabiliser `C` of `u x` acts on the polynomial vectors of each degree, and these span
  -- a dense subspace, so it suffices that `C` fixes no nonzero polynomial vector.
  obtain ⟨u, v, hu⟩ := exists_unitary_mulVec_eq_single hs_pos hx
  refine ⟨u, fun l l_inv ↦ ?_⟩
  let C : Subgroup (maxCompactU s) := stabilizer (maxCompactU s) (u.val.val * x)
  have hC : IsClosed (C : Set (maxCompactU s)) := isClosed_singleton.preimage
    (f := fun c : maxCompactU s ↦ c.val.val.val * (u.val.val * x)) (by fun_prop)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let ρ : C →* PairFock E t s →L[ℂ] PairFock E t s := (realPairWeil μ 0).comp <|
    (MonoidHom.inr _ _).comp <| (MonoidHom.mulSingle _ τ).comp <|
      (maxCompactU s).subtype.comp C.subtype
  let ε : InfinitePlace E × n × a → ℤˣ := realSigns E (homSigns t s)
  have homogeneous_zero (d : ℕ) (P : MvPolynomial (InfinitePlace E × n × a) ℂ)
      (hP : P.IsHomogeneous d) : l (polyVector ε P) = 0 := by
    let W : Submodule ℂ (PairFock E t s) := (homogeneousSubmodule _ ℂ d).map (polyVector ε)
    have : FiniteDimensional ℂ W := Module.Finite.of_fg ((homogeneousSubmodule_fg _ ℂ d).map _)
    have h_stable (c : C) : ∀ w ∈ W, ρ c w ∈ W := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact realPairWeil_mulSingle_mem_map_homogeneousSubmodule τ c.val.prop hQ
    have h_fixed : ∀ w ∈ W, (∀ c : C, ρ c w = w) → w = 0 := by
      rintro _ ⟨Q, -, rfl⟩ hQ
      rw [eq_zero_of_stabilizer_fixes_polyVector (P := Q) hμ hs_pos h_negCount hu
        fun c c_mem c_fix ↦ hQ ⟨⟨c, c_mem⟩, c_fix⟩, map_zero]
    have h_cont : Continuous fun c : C ↦
        realPairWeil μ 0 (1, mulSingle τ c.val.val) (polyVector ε P) := by
      have := continuous_mulSingle (A := fun _ : InfinitePlace E ↦ U (signMatrix s)) τ
      fun_prop
    exact apply_eq_zero_of_forall_fixed_eq_zero ρ h_stable h_fixed
      (fun ⟨⟨c, c_mem⟩, c_fix⟩ ↦ l_inv c c_mem c_fix) (Submodule.mem_map_of_mem hP) h_cont
  -- a polynomial is the sum of its homogeneous components, and polynomial vectors are dense
  refine ContinuousLinearMap.ext (isClosed_property denseRange_polyVector l.isClosed_ker fun P ↦ ?_)
  rw [← P.sum_homogeneousComponent, _root_.map_sum]
  exact l.ker.sum_mem fun d _ ↦ homogeneous_zero d _ (homogeneousComponent_isHomogeneous d P)

end Rotation

open _root_.NumberField (InfinitePlace)

/-- Right translation by an element of a compact subgroup preserves the left Haar measure of a
locally compact group: the modular function is `1` on compact subgroups. -/
lemma New.Exchange.haar_map_mul_right_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {C : Subgroup H} (hC : IsCompact (C : Set H)) (k : C) :
    (haar : Measure H).map (· * (k : H)) = haar := by
  -- both sides are Haar measures, and they agree on the compact neighbourhood `A * C`, which is
  -- stable under right translation by `k`
  obtain ⟨A, hA, hCA⟩ := exists_compact_superset hC
  let K : TopologicalSpace.PositiveCompacts H := ⟨⟨A * C, hA.mul hC⟩,
    (k : H) * k, subset_interior_mul_left (Set.mul_mem_mul (hCA k.prop) k.prop)⟩
  have h_eq : (haar : Measure H).map (· * (k : H)) K = haar (K : Set H) := by
    simp [K, Set.preimage, (measurableEmbedding_mulRight _).map_apply,
      ← QuotientGroup.preimage_image_mk_eq_mul]
  rw [haarMeasure_unique (map _ _) K, h_eq, ← haarMeasure_unique]

end NonnegativeVanishing
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.StableSpacesStandardData
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.IsIntMatrix end GRHReadable.New.IsIntMatrix
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.schwartzBruhat end GRHReadable.New.schwartzBruhat
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Criteria for a function with a matched function to lie in a stable space; vanishing of lifts

Let χ be tame (`New.TameLocalChar`), and let P be a GL_n(F)-stable space of Schwartz–Bruhat
functions on n × b matrices. Let Ψ be a locally constant function that has a matched function
(`New.AreMatched`). The file gives two criteria for Ψ ∈ P in terms of the standard data
`New.stdColDatum χ s`, the function y ↦ χ⁻¹(det s y) for integral y with det s y a unit of O, and 0
otherwise.

## Main definitions and results

* `New.Exchange.match_mem_of_stdColDatum`: if P contains a standard datum multiplied by an ℕ-valued
  function that is non-zero at a suitable point, then Ψ ∈ P; the proof averages over GL_n(O).
* `New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing`: if a space M contains the
  shears of a standard datum and P contains what certain functionals kill in M, then Ψ ∈ P; a Gauss
  sum of the shears lies in P, and `New.Exchange.match_mem_of_stdColDatum` applies to it.
* `New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum`: the partial means
  (`New.Space.Splitting.partialMean`) of the coefficients of the image of the standard datum of the
  frame are invariant under the local shears along one more isotropic line.
* `New.Exchange.IsSelfDualTestPair`, `New.Space.Splitting.VanishesAtSelfDual`: the pairs of an index
  and a Levi component at which vanishing at self-dual lattices is tested, and that vanishing.
* `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched`: `𝒟` vanishes on every locally
  constant datum with a matched function, once the image of the standard datum of the frame vanishes
  at self-dual lattices.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.Exchange.IntegralFrame.stdDatum`: For a function G, the function equal to G(x·(K I)) at
  integral x and 0 elsewhere, with K and I two of the column blocks K, I, L of the frame.
* `New.Space.Splitting.partialMean`: the mean of a Fourier coefficient over the shifts of one more
  isotropic vector; `New.Space.Splitting.ShearInvariant` is its invariance under local shears.
-/

/-! ## Stable spaces containing a standard datum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.schwartzBruhat _root_.GRHReadable.New.IsIntMatrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {F a b m n : Type} [V : SemilocalField F] [Fintype a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {χ : MulChar F ℂ}
  {P : Submodule ℂ (Matrix n b F → ℂ)} {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
  [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)}

/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO) and let Ψ
be locally constant with a matched function Φ for χ over O (`AreMatched`: for k in GL_n(O), Φ at the
rows a of k⁻¹ is χ(det k) times Ψ at the columns b of k, in the order e, and both vanish
elsewhere). Then for some c, the function Ψ is invariant under translation by ϖ ^ c times integral
matrices. -/
lemma exists_pow_smul_add_eq (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ) :
    ∃ c : ℕ, ∀ t : Matrix n b F, IsIntMatrix O t →
      ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y := by
  classical
  -- `Ψ` is locally constant with compact support, so the `t` that fix it form an open set. It
  -- contains `0`; the integral matrices are compact and `ϖ ^ c` tends to `0`.
  obtain ⟨-, hΨ_mem, -⟩ := mem_sameSectionPairs_iff.1 (hΦΨ.mem_sameSectionPairs hχ hΨ)
  have h_translate : IsLocallyConstant fun t y : Matrix n b F ↦ Ψ (t + y) :=
    isLocallyConstant_curry hΨ_mem (· + ·) (-· + ·) neg_add_cancel_left
  have h_maps : ∀ᶠ c : ℕ in .atTop, Set.MapsTo (V.ϖ.1 ^ c • ContinuousMap.id (Matrix n b F))
      (SetLike.coe V.O).matrix {t | (fun y ↦ Ψ (t + y)) = Ψ} :=
    (V.isTopologicallyNilpotent_ϖ.smul_const (.id _)).eventually <| ContinuousMap.eventually_mapsTo
      isCompact_O.matrix (h_translate.isOpen_fiber Ψ) (by simp_intro _ _)
  exact h_maps.exists.imp fun c hc t ht ↦ congrFun (hc ht)

/-- Let π : O → R be a homomorphism to a finite ring, η a primitive character of R, φ a primitive
additive character of R with φ(π x) = ψ(ϖ⁻¹ x), and l a section of the reduction of matrices by π.
If η vanishes at the determinant of the reduction of T, then the sum over b × b matrices r over R of
η(det r) ψ(ϖ⁻¹ trace(T l(r))) is zero. -/
lemma sum_mul_addChar_lift_eq_zero {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {π : V.O →+* R} {η : MulChar R ℂ} (h_prim : IsPrimitiveMulChar η)
    {φ : AddChar R ℂ} (hφ : φ.IsPrimitive) {ψ : AddChar F ℂ}
    (hφπ : ∀ x : V.O, φ (π x) = ψ (V.ϖ⁻¹.1 * x)) {l : Matrix b b R → Matrix b b V.O}
    (hl : ∀ r : Matrix b b R, (l r).map π = r) {T : Matrix b b V.O}
    (h_det : η (T.map π).det = 0) :
    ∑ r : Matrix b b R, η r.det * ψ (↑V.ϖ⁻¹ * (T.map Subtype.val * (l r).map Subtype.val).trace) =
      0 := by
  obtain ⟨γ, -, h_fourier⟩ := exists_matrixFourier_eq_mul_inv_det (a := b) hφ h_prim
  calc
    _ = matrixFourier φ (fun r ↦ η r.det) (T.map π) := by
      refine sum_congr rfl fun r _ ↦ congrArg _ ?_
      -- the pairing of `T` with the lift of `r` reduces to that of `T.map π` with `r`
      simpa [trace, mul_apply, ← congrFun₂ (hl r)] using (hφπ (T * l r).trace).symm
    -- The transform at `T.map π` is a constant times `η⁻¹ (det (T.map π))`.
    _ = 0 := by simp [h_fourier _, MulChar.inv_apply_eq_inv', h_det]

/-- For tame χ with reduction π and residue character η, and a matrix N over O, the value of χ⁻¹,
cut off to the units of O, at det N is η(det π(N)). -/
lemma invOnUnits_det_eq_resChar_det (N : Matrix b b V.O) :
    invOnUnits χ (N.map Subtype.val).det = hχ.resChar (N.map hχ.reduction).det := by
  simpa [RingHom.map_det, ← V.O.subtype_apply, -Subring.subtype_apply] using
    hχ.isPrimitive_resChar_and_invOnUnits_eq.right N.det

end New.Exchange

/-!
## Vanishing of an equivariant lift on the data with a matched function

`New.Exchange.IsEquivariantLift` says that `𝒟` maps local data at the places `𝔠.ramifiedPlaces`
equivariantly to automorphic functions. `New.Space.Splitting.centreCoeff` is the Fourier coefficient
along the centre of the unipotent radical of the parabolic subgroup attached to a splitting
`New.Space.Splitting`. The standard datum of the frame of a splitting `D` is `New.stdColDatum` of
the dual block `dualL` of `adaptedFrame 𝔠.readsAt D`.
-/

section StandardCoefficients

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.GRHReadable.New _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.G _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Gf _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New.WeilData

/-- Let `S` be the set of finite places outside `𝔠.ramifiedPlaces` and its conjugate and let `e` be
the idempotent adele `idemAdele S.conjClosure`, which is `1` on `S` and `0` elsewhere. If `P` is
integral at the places of `S` and their conjugates and the hermitian `Q` is integral at
`𝔠.ramifiedPlaces`, then `e • P + (1 - e) • Q` has integral finite part. -/
lemma New.Exchange.SplitTameChar.isIntMatrix_glue_hermitian {E : Type} [Field E] [CMType E]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {ι : Type*} [Fintype ι]
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ)
    {P Q : Matrix ι ι (𝔸 E)} (hQ : Qᴴ = Q) (P_int : IsIntMatrix (closureIntegers S) P)
    (Q_int : IsIntMatrix O (Q.map (componentsAt 𝔠))) :
    let e : 𝔸 E := idemAdele S.conjClosure
    IsIntMatrix (Ô E) ((e • P + (1 - e) • Q).map Prod.snd) := by
  subst hS
  intro e i j
  -- at a place conjugate to one of `𝔠.ramifiedPlaces`, the entry `Q i j` is the conjugate of
  -- `Q j i`
  have entry_int (v : FinPlace E)
      (hv : v ∉ ((𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ).conjClosure) :
      Valued.v ((Q i j).snd v) ≤ 1 := by
    obtain hv | hv : v ∈ 𝔠.ramifiedPlaces ∨ star v ∈ 𝔠.ramifiedPlaces :=
      Set.notMem_compl_iff.1 fun h ↦ hv (Or.inl h)
    · exact Q_int i j ⟨v, hv⟩ trivial
    · rw [← hQ]
      exact (v_star_apply ..).trans_le (Q_int j i ⟨star v, hv⟩ trivial)
  exact add_mem (P_int i j) (by simpa [e, ← idem_compl, idem_mul_mem_Ô] using entry_int)

/-- The pairs `(T, q)` of an index `T` and a point `q` of `GL_b(𝔸)` at which vanishing at self-dual
lattices is tested, for a hermitian space `V'` over the CM field `E` with form `V'.J`, signs `t'`
and adelic frame `V'.x`. Either (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y` (`scaleIdele E` is
the idele of `WeilData E` that makes `Ô` self-dual), where the finite part of `Y` times some
`k ∈ GL_b(Ô)` is unitary for the form `1` (`U 1`), so that the columns of `V'.x * Y` span a lattice
that is self-dual for `T`; or (b) `T` is invertible and not of the form `aᴴ diag(t') a` at some
infinite place, and `q` is arbitrary. -/
def New.Exchange.IsSelfDualTestPair {E : Type} [Field E] [CMType E] [H : WeilData E]
    {b : Type} [Fintype b] [DecidableEq b] {t' : b → ℤˣ} (V' : Space E b t') (T : Matrix b b E)
    (q : GL b (𝔸 E)) : Prop :=
  (∃ Y : GL b (𝔸 E), ∃ k ∈ intGL b (Ô E),
    scaleIdele E • V'.x * Y = q ∧
      Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1 ∧ V'.J = T) ∨
  IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele)

/-- Let `D` be a splitting of the space `X` (indices `m`, signs `r`) as `W₁` (indices `n`, signs
`s`) plus hyperbolic planes along `b` lines. A function `f` on `U(X)` vanishes at self-dual lattices
if its Fourier coefficient along the centre of the unipotent radical of the parabolic of `D`, at the
index `j • T` (`j` is the fixed skew element of `WeilData E`), vanishes at each point
`D.radicalElement c z * D.levi (q, g)` of that parabolic (a radical element times the Levi element
of `q ∈ GL_b(𝔸)` and `g ∈ U(W₁)`) for which `(T, q)` is a test pair for `V'`
(`IsSelfDualTestPair`). -/
def New.Space.Splitting.VanishesAtSelfDual
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
    (D : X.Splitting W₁ b) {t' : b → ℤˣ} (V' : Space E b t') (f : G E r → ℂ) : Prop :=
  ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
      (g : G E s),
    IsSelfDualTestPair V' T q → D.centreCoeff (H.j • T) f (D.radicalElement c z * D.levi (q, g)) = 0

/-- Let `D` be a splitting of `X` over `W₁` along `b` lines, let `j` be the fixed skew element of
`WeilData E` and `scaleIdele E` its idele that makes `Ô` self-dual. Let `f` be an automorphic
function that vanishes at self-dual lattices, tested on the pairs of a hermitian space `V'` with
Gram matrix `V'.J`, adelic frame `V'.x` and signs `t'`: its Fourier coefficient `D.centreCoeff`
along the centre of the unipotent radical, at the index `j • T`, vanishes at the points
`D.radicalElement c z * D.levi (q, g)` if (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y`, where
the finite part of `Y` times some `k ∈ GL_b(Ô)` is unitary, or (b) `T` is invertible and at some
infinite place not of the form `aᴴ diag(t') a`. Let `det β ≠ 0`, and let the columns of `q * k`,
with `k ∈ GL_b(Ô)`, be orthonormal for `β` at the finite places. Then the coefficient at `j • β`
vanishes at `D.radicalElement l z * D.levi (scaleIdele E • q, g)`. -/
lemma New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b)
    {t' : b → ℤˣ} (V' : Space E b t') {f : G E r → ℂ} (h_aut : IsAutFunction X f)
    (h_van : D.VanishesAtSelfDual V' f) {β : Matrix b b E} (hdet : β.det ≠ 0) {q : GL b (𝔸 E)}
    {k : GL b (𝔸f E)} (k_int : k ∈ intGL b (Ô E))
    (h_orth : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1)
    (l : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) :
    D.centreCoeff (H.j • β) f (D.radicalElement l z * D.levi (scaleIdele E • q, g)) = 0 := by
  have hβ : IsUnit β := by simpa [isUnit_iff_isUnit_det] using hdet
  obtain h_real | h_real := em' (RepresentedBy t' (β.map toAdele))
  · -- case (b) of a test pair
    exact h_van _ _ _ _ _ (.inr ⟨hβ, h_real⟩)
  -- Now `β` has frames of signs `t'` at infinity and the orthonormal frame `q * k` at the finite
  -- places. By Landherr's theorem `β = cᴴ * V'.J * c` for a rational `c`, and the adelic frame of
  -- `β` is `c⁻¹ * V'.x * w` with `w` unitary (`hw`).
  choose a ha using h_real
  have a_unit (v : NumberField.InfinitePlace E) : IsUnit (a v) :=
    isUnit_of_mul_isUnit_right ((ha v).substr (hβ.map (mapMatrix _)))
  have h_infinite (v : NumberField.InfinitePlace E) :
      ((a_unit v).unit⁻¹).valᴴ * atRealPlace (β.map toAdele) v * ((a_unit v).unit⁻¹).val =
        signMatrix t' := gram_inv_of_gram_eq (ha v)
  have h_finite : (q.map (.snd ..) * k).valᴴ * β.map (↑) * (q.map (.snd ..) * k).val = 1 := by
    simpa [← coe_snd, mul_assoc] using! h_orth
  obtain ⟨c, w, rfl : _ = β, hw, -⟩ :=
    V'.exists_x_eq_and_ratEmbed_conj_eq ⟨β, _, gram_mkAdelicGL h_infinite h_finite⟩
  -- Move `c` from the index to the point (`centreCoeff_rat_mul` for the rational point
  -- `D.levi (c, 1)`), then commute that point past the radical: the new Levi part is
  -- `scaleIdele E • (c * q)`.
  rw [← smul_mul, ← mul_smul_comm,
    ← centreCoeff_rat_mul _ h_aut _ (levi_mem_Gamma _ _ (one_mem _)) _ (actsOnFrame_levi ..),
    ← mul_assoc, levi_conj_radicalElement, mul_assoc, ← map_mul]
  refine h_van _ _ _ _ _
    (.inl ⟨V'.x⁻¹ * (c.map toAdele * q), k, k_int, Units.ext (by simp), ?_, rfl⟩)
  -- The finite part of `V'.x⁻¹ * c * q * k` is that of the unitary point `w`, which is in `U 1`.
  have h_snd := congrArg (GeneralLinearGroup.map (.snd _ (𝔸f E))) (inv_mul_eq_of_eq_mul hw)
  convert w.2.2
  simpa [mul_assoc] using! h_snd

end StandardCoefficients
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

omit [WeilData E] [Fintype b] [DecidableEq b] in
/-- The finite part of `k⁻¹ Y` is the inverse of the finite component of `k` times the finite part
of `Y`. -/
lemma map_snd_adeleMatrix_inv_mul (k : G E t) (Y : Matrix a b (𝔸 E)) :
    (k⁻¹.adeleMatrix * Y).map Prod.snd =
      ((k.2⁻¹ : GL a (𝔸f E)) : Matrix a a (𝔸f E)) * Y.map Prod.snd :=
  Matrix.map_mul (f := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))

/-- Let `Y k` be unitary at the finite places, with `k` in `GL_b(Ô E)`. Suppose that the finite part
of the inverse of `(y ⊕ y') (h, u)` maps the columns `(Y, 0)` to integral ones. Then some block
diagonal translate of `u` lies in `stdLevel`, the stabiliser of the standard lattice. -/
lemma exists_blockSumOne_mul_mem_stdLevel {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1) {y : G E t'}
    {y' : G E s} {h : GInf E (t' ⊕ᵥ s)} {u : U (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E))}
    (h_int : IsIntMatrix (Ô E) (((G.sum (y, y') * (h, u))⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd)) :
    ∃ u₀ : U (1 : Matrix b b (𝔸f E)) × U (1 : Matrix n n (𝔸f E)),
      U.blockSumOne u₀ * u ∈ stdLevel E (b ⊕ n) := by
  -- Witt's theorem over `Ô E`: some `g₀ ∈ stdLevel` moves the first columns `Z` of `u⁻¹ w` to
  -- those of `1`, so `g₀ u⁻¹ w` lies in the second block.
  rw [map_snd_adeleMatrix_inv_mul] at h_int
  let Yk : Gf E b := ⟨Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k, hY⟩
  let w : Gf E b × Gf E n := (y.2⁻¹ * Yk, y'.2⁻¹)
  let Z : Matrix (b ⊕ n) b (𝔸f E) := fun j i ↦ (u⁻¹ * U.blockSumOne w).val.val j (Sum.inl i)
  let Z₀ : Matrix (b ⊕ n) b (𝔸f E) := fromRows 1 0
  have hZ_int : IsIntMatrix (Ô E) Z := by
    simpa [Z, w, Yk, G.sum, U.sum, blockGL, IsIntMatrix, ← fromCols_fromRows_eq_fromBlocks,
      Matrix.mul_assoc, fromRows_map, fromCols_mul_fromRows] using h_int.mul hk.isIntMatrix
  have hZ_orth : Zᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z = 1 :=
    (congrArg toBlocks₁₁ (u⁻¹ * U.blockSumOne w).prop).trans (by simp [← fromBlocks_one])
  have hZ₀_int : IsIntMatrix (Ô E) Z₀ := by simp [Z₀, IsIntMatrix, ite_mem, Matrix.one_apply]
  have hZ₀_orth : Z₀ᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z₀ = 1 := by
    simp [Z₀, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨g₀, hg₀, h_cols⟩ : ∃ g₀ ∈ stdLevel E (b ⊕ n), g₀.val.val * Z = Z₀ :=
    witt_Ô_of_orthonormal hZ_orth hZ₀_orth hZ_int hZ₀_int
  obtain ⟨w', hw'⟩ : ∃ w' : Gf E n, U.blockSumOne (1, w') = g₀ * (u⁻¹ * U.blockSumOne w) :=
    ((New.U.exists_sum_eq_iff_toCols_eq fromBlocks_one).2 isUnit_one).mpr h_cols
  have h_eq : U.blockSumOne ((1, w') / w) * u = g₀ := by
    rw [map_div, hw', ← mul_assoc, mul_div_cancel_right, inv_mul_cancel_right]
  exact ⟨(1, w') / w, by rwa [h_eq]⟩

omit [WeilData E] in
/-- If `x` is integral and `x * k` is unitary for some `k` in `GL_b(Ô E)`, then `det x` is a unit at
every finite place. -/
lemma det_mem_idelesUnitOff_of_mul_mem {x k : GL b (𝔸f E)} (hk : k ∈ intGL b (Ô E))
    (hx : IsIntMatrix (Ô E) x.val) (hxk : x * k ∈ U 1) : x.det ∈ idelesUnitOff ∅ := by
  have h_mem : (⟨x * k, hxk⟩ : Gf E b) ∈ stdLevel E b := mem_stdLevel.2 (hx.mul hk.isIntMatrix)
  exact idelesUnitOff_empty.ge
    ⟨hx.det_mem, ((mul_mem_cancel_right hk).1 h_mem).isIntMatrix_inv.det_mem⟩

omit [WeilData E] in
/-- The inverse of `(y ⊕ y') k` maps the columns `(Y, 0)` to `k⁻¹ (y⁻¹ Y, 0)`. -/
lemma adeleMatrix_inv_sum_mul_mul_fromRows (y : G E t') (y' : G E s) (k : G E (t' ⊕ᵥ s))
    (Y : Matrix b b (𝔸 E)) :
    (G.sum (y, y') * k)⁻¹.adeleMatrix * fromRows Y (0 : Matrix n b (𝔸 E)) =
      k⁻¹.adeleMatrix * fromRows (y⁻¹.adeleMatrix * Y) (0 : Matrix n b (𝔸 E)) := by
  simp [← map_inv, Matrix.mul_assoc, fromBlocks_mul_fromRows]

end New.Exchange
end GRHReadable
end


