-- Prove2me | Definitions.hex_ff.hex_5b.Def_GRHReadableT129
-- name    : GRHReadableT129
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:40:25.666093+00:00
-- url     : https://prove2.me/theorems/ff5bfb4a-fdae-54f5-a8c5-bdcecc30b338
-- title:
--   Definitions bundle GRHReadableT129 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 92 declarations of that development: 17 definitions, 1 inductive type or structure, 2 instances and 72 theorems. The definitions and types are `GRHReadable.New.Exchange.lValueProd`, `GRHReadable.New.Exchange.pointDatum`, `GRHReadable.New.Kernel.lift`, `GRHReadable.New.PrimePadicIso.integers`, `GRHReadable.New.Seesaw.translations`, `GRHReadable.New.Seesaw.weightedTranslations`, `GRHReadable.New.SiegelWeil.CompleteSplitting.lagrangian`, `GRHReadable.New.SiegelWeil.Lagrangian`, `GRHReadable.New.SiegelWeil.Lagrangian.chosenSplitting`, `GRHReadable.New.SiegelWeil.Lagrangian.completeSplitting`, `GRHReadable.New.SiegelWeil.Lagrangian.numPlanes`, `GRHReadable.New.SiegelWeil.Lagrangian.zeroTerm`, `GRHReadable.New.SiegelWeil.isometrySplitting`, `GRHReadable.New.SiegelWeil.mixedValue`, `GRHReadable.New.SiegelWeil.pairWeilSource`, `GRHReadable.New.SiegelWeil.pairWeilTarget`, `GRHReadable.New.SiegelWeil.shearSplitting`, `GRHReadable.New.TwistedLattice`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.CM.FormalGroup.PrimeNotation`, `Lib.GLn.Dual`, `Lib.SiegelWeil.Formula.LagrangianZeroTerms`, `Lib.SiegelWeil.Formula.WeilRange`, `Lib.SiegelWeil.OneVector.SiegelClassSum`, `Lib.SiegelWeil.Tower.FiniteTateIntegral`, `Lib.Weil.CompactLift.ThetaKernelDefs`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.DualPair.FiniteAction`, `Lib.Weil.DualPair.GaloisLaw`, `Lib.Weil.DualPair.MixedModel`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Derivatives.Vacuum.TightFrames`, `New.Determinant.Chain.SquareLaw`, `New.Reduction.Lattices.TwistedLattice`, `New.Spanning.Bessel.Average`, `New.UpperBound.Objects.LiftLawsModuloN`, `New.UpperBound.Seesaw.AdmissibleCombinations`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110` and `GRHReadableT111` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT146`, `GRHReadableT147`, `GRHReadableT148`, `GRHReadableT149`, `GRHReadableT150`, `GRHReadableT151`, `GRHReadableT152`, `GRHReadableT153`, `GRHReadableT156` and `GRHReadableT157`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_0c.hex_18.Def_GRHReadableT111

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal

For hermitian spaces `S`, `T` (`New.Space`) of ranks `n`, `n'`, the `n' × n` matrices form a space
`Hom(S, T)`. The pair `(g, h)` acts on it by `x ↦ h x g⁻¹`. The Weil representation `New.Space.ω` of
that space restricts to the pair. Theta kernels are also built from a polynomial at the real places
and a function modulo an ideal at the finite places.

## Main definitions and results

* `New.Space.hom`, `New.G.onHom`: the space `Hom(S, T)` and the map `U(S) × U(T) → U(Hom(S, T))`.
* `New.pairWeil S T a b`: the representation of the pair, twisted by `a (det h) * b (det g)⁻¹`
  (`New.pairChar`), for characters `a, b` of `[U(1)]` (`New.AutChar`).
* `New.pairTheta`: the theta kernel, the theta functional `New.Space.θ` of
  `pairWeil S T a b (g, h) f`.
* `New.Modulus`: a non-zero ideal `𝔪` of `𝓞 E` such that no prime `w` divides it together with the
  complex conjugate of `w`; `New.Modulus.ResidueRing` is the finite ring `𝓞 E ⧸ 𝔪`,
  `New.Modulus.places` the set of primes dividing `𝔪` and `New.Modulus.reduction` a reduction map
  from `New.Ô E`.
* `New.modDatum`: the vector in the data space of `New.Space.hom S T` with real part `v`, with `Ψ`
  at the primes dividing `𝔪` (`New.Space.schrodingerOp`) and the vacuum elsewhere.
* `New.modKernel`: its theta kernel `New.pairTheta`, for `v` the Fock vector of a polynomial;
  `New.stdKernel`: this kernel for the standard characters `New.stdChar` of `S` and `T`.

Notions from other files:
* `New.Space`: a hermitian space over a CM field E with `CMType E` (a chosen embedding at each
  infinite place; it contains `NumberField E` and `IsCMField E`), with a point, given by a matrix J
  over E and x in GL_n(𝔸) with xᴴJx equal to diag(s), for a sign vector s, at the infinite places
  and 1 at the finite places; `𝒮 V` is the data space of such a space V, on which the Weil
  representation acts.
* `New.WeilData`: the fixed choices that the Weil representation needs, among them a splitting
  character `υ` of the ideles of E.
* `New.AutChar`: a continuous circle-valued character of U(1)(𝔸), the norm-one adeles of E, that is
  trivial on the elements coming from E.
* `New.Fock.polyVector`: the vector P(ζ(x)) exp(−|x|²/2) of the Fock space, for a polynomial P in
  the Fock coordinates ζ(x) of a real vector x.
* `New.Space.integrated`: the bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy over real vectors y, for
  v in the Fock space and f in 𝒮(V), with ϱ the Heisenberg representation on 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.MixedModel.ZeroTerm` and
`Lib.Adelic.Unitary.WeakApproximation` for sources.
-/

noncomputable section

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

namespace New.Modulus

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice

variable {E : Type _} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n] (𝔪 : Modulus E)
  (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E) [WeilData E]

/-! ### The primitive character modulo `𝔪` -/

/-- Let `u` be an integral vector, and let `Ψ x = ψ′(x ⬝ᵥ (u mod 𝔪))`, where ψ′(x mod 𝔪) = ψ₀(t⁻¹x)
is `𝔪.primAddChar` and `t = 𝔪.generator`. Then the operator `V.schrodingerOp` on 𝒮(V) attached to
the lift `𝔪.liftFn Ψ` sends `f` to `V.ϱ` applied to `V.projOn 𝔪.places f`. Here `V.ϱ` is taken at
the adelic vector with zero real part and finite part α times the conjugate of the part of `t⁻¹ u`
at the primes dividing `𝔪`. The map `𝔪.liftFn Ψ` is `Ψ` of the reduction of the part at those primes
when integral and `0` otherwise, and `projOn` is the mean of the finite Heisenberg operators over
integral vectors supported at the primes dividing `𝔪` and their conjugates. -/
lemma schrodingerOp_char_eq_translate_projOn {s : n → ℤˣ} (V : Space E n s) {f : 𝒮 V}
    (u : n → Ô E) :
    V.schrodingerOp 𝔪.places (𝔪.liftFn fun x : n → 𝔪.ResidueRing ↦
      𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ u)) f =
      V.ϱ (finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u))) (V.projOn 𝔪.places f) := by
  -- the lift of the character is an adelic character times the box function
  have h_lift : (𝔪.liftFn fun x ↦ 𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ u)) =
      fun x : n → 𝔸f E ↦ selfDualAddChar E ((𝔪.generator⁻¹.val • (↑) ∘ u) ⬝ᵥ idem 𝔪.places • x) *
        boxIndicator n 𝔪.places x := by
    ext x
    by_cases hx : ∀ i : n, idem 𝔪.places * x i ∈ Ô E
    · have h_dot : (fun i : n ↦ 𝔪.reduction ⟨idem 𝔪.places * x i, hx i⟩) ⬝ᵥ 𝔪.reduction ∘ u =
          𝔪.reduction (∑ i : n, ⟨idem 𝔪.places * x i, hx i⟩ * u i) := by
        simp [dotProduct]
      have h_arg : 𝔪.generator⁻¹.val * ↑(∑ i : n, (⟨idem 𝔪.places * x i, hx i⟩ * u i : Ô E)) =
          (𝔪.generator⁻¹.val • (↑) ∘ u : n → 𝔸f E) ⬝ᵥ idem 𝔪.places • x := by
        simp [dotProduct, mul_sum, mul_assoc, mul_comm, mul_left_comm]
      rw [liftFn_apply, dite_eq_left hx, h_dot, primAddChar_reduction, h_arg, boxIndicator_apply,
        ite_eq_left (mem_integralBox.2 hx), mul_one]
    · simp [liftFn_apply, hx, mem_integralBox]
  -- a translation above the conjugate places multiplies the box function by the character
  rw [h_lift, star_smul, 𝔪.rho_star_idem_smul_projOn V, star_star]

/-- The operator named by the indicator of a class `a` modulo `𝔪` is a weighted mean of translates.
Choose for every class `b` of vectors modulo `𝔪` an integral vector `u b` in it, and let `y b` be
the conjugate of the part of `t⁻¹ u b` at the places dividing `𝔪`, where `t = 𝔪.generator`. Then the
operator `V.schrodingerOp` attached to the lift of the point mass at `a` sends `f` to the mean over
`b` of `ψ′(-a ⬝ b)` times the translate of `V.projOn 𝔪.places f` by the finite Heisenberg operator
`V.finHeisenbergOp (y b)`, which equals `V.ϱ (finVec (y b))` because `y b` has norm zero. Here ψ′ is
`New.Modulus.primAddChar`, and `V.projOn 𝔪.places f` is the mean of `f` over integral translations
at those places and their conjugates. -/
lemma schrodingerOp_single_eq_mean_translate_projOn {s : n → ℤˣ} (V : Space E n s) (f : 𝒮 V)
    (a : n → 𝔪.ResidueRing) {u : (n → 𝔪.ResidueRing) → n → Ô E}
    (hu : ∀ b : n → 𝔪.ResidueRing, 𝔪.reduction ∘ u b = b) :
    V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) f =
      ∑ b : n → 𝔪.ResidueRing, (Fintype.card (n → 𝔪.ResidueRing) : ℂ)⁻¹ • 𝔪.primAddChar (-a ⬝ᵥ b) •
        V.finHeisenbergOp (star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u b))
          (V.projOn 𝔪.places f) := by
  -- Fourier inversion writes the point mass as a mean of characters, and each character names a
  -- translate (`schrodingerOp_char_eq_translate_projOn`).
  have h_inv : (Pi.single a 1 : (n → 𝔪.ResidueRing) → ℂ) =
      ∑ b : n → 𝔪.ResidueRing, (Fintype.card (n → 𝔪.ResidueRing) : ℂ)⁻¹ • 𝔪.primAddChar (-a ⬝ᵥ b) •
        fun y : n → 𝔪.ResidueRing ↦ 𝔪.primAddChar (y ⬝ᵥ b) := by
    ext y
    simp [← Finset.mul_sum, ← AddChar.map_add_eq_mul, neg_add_eq_sub, ← sub_dotProduct,
      sum_addChar_dotProduct 𝔪.isPrimitive_primAddChar, sub_eq_zero, Pi.single_apply]
  -- A vector supported at the places conjugate to those of `𝔪` has norm zero.
  have h_norm (w : n → 𝔸f E) :
      star (star (idem 𝔪.places • w)) ⬝ᵥ star (idem 𝔪.places • w) = 0 := by
    rw [star_star, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      idem_mul_star 𝔪.isConjDisjoint_places, zero_smul]
  have h_term (b : n → 𝔪.ResidueRing) :
      V.schrodingerOp 𝔪.places (𝔪.liftFn fun y ↦ 𝔪.primAddChar (y ⬝ᵥ b)) f =
        V.finHeisenbergOp (star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u b))
          (V.projOn 𝔪.places f) := by
    rw [V.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero (h_norm _),
      ← 𝔪.schrodingerOp_char_eq_translate_projOn V (u b), hu b]
  simp only [h_inv, map_smul, map_sum, _root_.smul_apply,
    _root_.sum_apply, h_term]

end New.Modulus

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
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

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.New.HasFiniteType _root_.GRHReadable.Nat _root_.Nat

variable {E V : Type} [Field E] [CMType E] [Fintype V] [DecidableEq V] {p : ℕ} [Fact p.Prime]
  {κ : InfinitePlace E → ℕ → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
  [HasFiniteType Γ K] {B : ℝ} {f : G → WeylIndex V κ → ℂ}

/-- The gauge satisfies the ultrametric inequality. -/
lemma weylGauge_add_le_max (g : Gf E V) {e : InfinitePlace E → ℤ} [PadicPlace p]
    (ξ η : WeylIndex V κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by
  simpa [weylGauge, Matrix.mulVec_add] using IsUltrametricDist.norm_add_le_max _ _

/-- If every `c • f x` has gauge at most one at `g` and `A` is divisible by the orders of all
stabilisers `classAut Γ K x`, then `A * c` times the class sum of `f` has gauge at most one at
`g`. -/
lemma weylGauge_classSum_le_one (g : Gf E V) {e : InfinitePlace E → ℤ} {A : ℕ} [PadicPlace p]
    (hA : ∀ x : G, Nat.card (classAut Γ K x) ∣ A) {c : ℂ}
    (hf : ∀ x : G, weylGauge κ e g (c • f x) ≤ 1) :
    weylGauge κ e g ((A * c) • classSum Γ K f) ≤ 1 := by
  -- The vectors `ξ` with `c • ξ` of gauge at most one form an additive submonoid, because the
  -- gauge is ultrametric, and `A` clears the denominators of the class sum (`smul_classSum_mem`).
  let S : AddSubmonoid (WeylIndex V κ → ℂ) :=
    { carrier := {ξ | weylGauge κ e g (c • ξ) ≤ 1}
      add_mem' := fun {ξ η} hξ hη ↦ by
        simpa [smul_add] using (weylGauge_add_le_max g (c • ξ) (c • η)).trans (max_le hξ hη)
      zero_mem' := by simp [weylGauge] }
  rw [mul_comm, mul_smul, cast_smul_eq_nsmul]
  exact smul_classSum_mem S hA hf

/-- If the conjugate by `σ` of every `f x` has norm at most `B`, that of the class sum of `f` has
norm at most `B` times the number of double cosets. -/
lemma sqrt_weylNormSq_classSum_le (σ : ℂ ≃+* ℂ) (hf : ∀ x : G, √(weylNormSq (σ ∘ f x)) ≤ B) :
    √(weylNormSq (σ ∘ classSum Γ K f)) ≤ Nat.card (DoubleCosets Γ K) * B := by
  -- Triangle inequality over the classes; the rational weight `1 / #classAut` is fixed by `σ`,
  -- comes out of the norm as a factor, and is at most one.
  calc
    _ ≤ ∑ c : DoubleCosets Γ K,
        (Nat.card (classAut Γ K c.out) : ℝ)⁻¹ * √(weylNormSq (σ ∘ f c.out)) := by
      grw [classSum, finsum_eq_sum_of_fintype, sqrt_weylNormSq_sum_le]
      simp [← algebraMap_smul ℂ]
    _ ≤ ∑ _ : DoubleCosets Γ K, 1 * B := by grw [cast_inv_le_one, hf]
    _ = _ := by simp

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.PrimeNotation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Notation at a prime, and elements of prime-power norm at split primes

For primes `p` and `d ≡ 7 mod 8`, the file defines the numbers and sets of exponents attached to `p`
and the imaginary quadratic field `K = ℚ(√-d)`, and computes them when `p` is split, inert or
ramified. For a prime `p` that splits in `K`, it then finds an element whose norm is a power of `p`
and whose conjugate is a unit at the `p`-adic place.

The statements use the following notions, for primes `p` and `d`; from `piPrime_mem_quadInt` on,
`d ≡ 7 mod 8` is assumed, and `quadInt d` is the ring of integers of `K` inside `ℂ`.

* `chiK d p`: the Legendre symbol `(p / d)`; for `d ≡ 7 mod 8` it is `1`, `-1`, `0` when `p` is
  split, inert, ramified in `K`.
* `primeNorm d p`, also written `q_p`: `p ^ 2` if `(p / d) = -1`, and `p` otherwise.
* `ιₚ : ℂ →+* ℂ_[p]`: the embedding given by an instance `PadicPlace p`; the valuation `v` of
  `ℂ_[p]` with `v(p) = 1` is expressed by `‖x‖ = p ^ (-v(x))`.

## Main definitions and results

* `New.piPrime`, `New.piPrimeValuation`: the number `π_p`, which is `√-d` for `p = d` and `p`
  otherwise, and its valuation `v(π_p)`, which is `1 / 2` for `p = d` and `1` otherwise.
* `New.varpiValuation`, `New.gammaPrime`: the numbers `ρ_p = v(π_p) / (q_p - 1)` and
  `γ_p = 1 / (p - 1) - ρ_p`.
* `New.partnerExponents`, `New.positivePartnerExponents`: the sets `I_p°` and `I_p`. The set `I_p°`
  consists of the odd numbers if `p` is inert, of all numbers if `p = d`, and is empty if `p`
  splits; `I_p` consists of its positive elements.
* `New.hasSum_gammaPrime`: `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.
* `New.piPrime_mul_conj`, `New.norm_piPrime`, `New.norm_piPrime_eq_rpow_pow`: the norm of `π_p` at a
  non-split prime, its valuation, and the relation `v(π_p) = (q_p - 1) ρ_p`.
* `New.exists_mul_conj_eq_pow`: for a prime `p` that splits in `K` there is an `α` in the ring of
  integers with `α ᾱ` a positive power of `p` and `ᾱ` a `p`-adic unit; the proof takes a generator
  of a power of the prime of `K` induced by the `p`-adic place.

## Relation to the literature

Known result: decomposition of primes in `ℚ(√-d)` and elements of prime-power norm at split primes.
The existence of `α` follows from the finiteness of the class group. The numbers `ρ_p`, `γ_p` and
the sets of exponents are notation, and the sum for `γ_p` is a geometric series.
-/

section PrimeNotation

open _root_.ComplexConjugate

namespace New

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

lemma varpiValuation_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    varpiValuation d p = 1 / (p - 1) := by
  have hd : p ≠ d := ne_of_chiK_ne_zero (by simp [h_split])
  simp [varpiValuation, primeNorm, h_split, piPrimeValuation_of_ne hd]

lemma varpiValuation_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    varpiValuation d p = 1 / (p ^ 2 - 1) := by
  have hd : p ≠ d := ne_of_chiK_ne_zero (by simp [h_inert])
  simp [varpiValuation, primeNorm, h_inert, piPrimeValuation_of_ne hd]

lemma gammaPrime_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    gammaPrime d p = 0 := by
  rw [gammaPrime, varpiValuation_of_split h_split, sub_self]

/-- If the prime `p` is inert, that is, `chiK d p = (p / d) = -1`, then `γ_p = p / (p² - 1)`. -/
lemma gammaPrime_of_inert {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (h_inert : chiK d p = -1) :
    gammaPrime d p = p / (p ^ 2 - 1) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  grind [gammaPrime, varpiValuation_of_inert h_inert]

lemma gammaPrime_le_one_div (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    gammaPrime d p ≤ 1 / ((p : ℝ) - 1) :=
  sub_le_self _ (varpiValuation_nonneg d p)

/-! ### The sets `I_p°` and `I_p` of exponents -/

lemma mem_positivePartnerExponents {d p e : ℕ} [Fact d.Prime] :
    e ∈ positivePartnerExponents d p ↔ 0 < e ∧ e ∈ partnerExponents d p := Iff.rfl

noncomputable instance instDecidablePredNatMemSetPositivePartnerExponents (d p : ℕ) [Fact d.Prime] :
    DecidablePred (· ∈ positivePartnerExponents d p) :=
  fun _ ↦ decidable_of_iff _ mem_positivePartnerExponents.symm

lemma one_mem_positivePartnerExponents {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : 1 ∈ positivePartnerExponents d p := by
  obtain ⟨hd, -⟩ | ⟨-, h_split | h_inert⟩ := chiK_cases d p <;>
    simp_all [mem_positivePartnerExponents, mem_partnerExponents]

/-- For primes `d` and `p`, the number `(1 - χ_K(p) ^ e) / 2` is `v(π_p)` if `e ∈ I_p`, and `0`
otherwise. Here `χ_K(p) = chiK d p` is the Legendre symbol `(p / d)`,
`v(π_p) = piPrimeValuation d p` and `I_p = positivePartnerExponents d p`. -/
lemma one_sub_chiK_pow_div_two (d p e : ℕ) [Fact d.Prime] [Fact p.Prime] :
    ((1 - chiK d p ^ e) / 2 : ℝ) =
      if e ∈ positivePartnerExponents d p then piPrimeValuation d p else 0 := by
  simp only [mem_positivePartnerExponents, mem_partnerExponents, piPrimeValuation]
  obtain ⟨hd, h_zero⟩ | ⟨hd, h_split | h_inert⟩ := chiK_cases d p
  · rw [h_zero]
    cases e <;> simp [hd]
  · simp [hd, h_split]
  · obtain he | he := e.even_or_odd
    · simp [hd, h_inert, he.neg_one_pow, Nat.not_odd_iff_even.2 he]
    · simp [hd, h_inert, he.neg_one_pow, he, he.pos]

/-- For primes `d` and `p`, the number `γ_p = gammaPrime d p` (defined as
`1 / (p - 1) - varpiValuation d p`) equals the sum of `v(π_p) p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p`. Here `v(π_p) = piPrimeValuation d p` is `1/2` if `p = d`
and `1` otherwise. `I_p` consists of the positive odd numbers if `chiK d p = -1`, of all positive
numbers if `p = d`, and is empty otherwise (for `d ≡ 7 mod 8`: `p` inert, ramified, split in
`ℚ(√-d)`). -/
lemma hasSum_gammaPrime (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    HasSum
      (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then piPrimeValuation d p / p ^ e else 0)
      (gammaPrime d p) := by
  -- With `χ = chiK d p`, the `e`-th term is `(p⁻¹ ^ e - (χ / p) ^ e) / 2`: half the difference
  -- of two geometric series.
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_inv : |(p : ℝ)⁻¹| < 1 := by simp [inv_lt_one_of_one_lt₀ hp]
  have h_quot : |(chiK d p / p : ℝ)| < 1 := by
    obtain ⟨-, hχ⟩ | ⟨-, hχ | hχ⟩ := chiK_cases d p <;>
      simp [hχ, neg_div, inv_lt_one_of_one_lt₀ hp]
  have h_term (e : ℕ) :
      (if e ∈ positivePartnerExponents d p then piPrimeValuation d p / p ^ e else 0) =
        ((p : ℝ)⁻¹ ^ e - (chiK d p / p) ^ e) / 2 := by
    rw [← zero_div ((p : ℝ) ^ e), ← ite_div, ← one_sub_chiK_pow_div_two, div_pow, inv_pow]
    ring
  have h_value : gammaPrime d p = ((1 - (p : ℝ)⁻¹)⁻¹ - (1 - chiK d p / p : ℝ)⁻¹) / 2 := by
    have h_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    obtain ⟨rfl, h_zero⟩ | ⟨-, h_split | h_inert⟩ := chiK_cases d p
    · rw [gammaPrime_self, h_zero]
      grind
    · simp [gammaPrime_of_split h_split, h_split]
    · rw [gammaPrime_of_inert h_inert, h_inert]
      grind
  simp only [h_term, h_value]
  exact ((hasSum_geometric_of_abs_lt_one h_inv).sub
    (hasSum_geometric_of_abs_lt_one h_quot)).div_const 2

/-- For primes `d` and `p` and a real number `c`, the sum of `c p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p` is `c γ_p / v(π_p)`, where `γ_p = gammaPrime d p` and
`v(π_p) = piPrimeValuation d p`. -/
lemma hasSum_div_pow_positivePartnerExponents (d p : ℕ) [Fact d.Prime] [Fact p.Prime] (c : ℝ) :
    HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then (c / p ^ e : ℝ) else 0)
      (c * gammaPrime d p / piPrimeValuation d p) := by
  exact (((hasSum_gammaPrime d p).mul_left c).div_const (piPrimeValuation d p)).congr_fun
    (by grind [piPrimeValuation_pos d p])

/-! ### The norm and the valuation of `π_p` -/

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Dual
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Duality of integral GL(n) representations, mixed weights and the Cartan product

The integral representations of `∏_τ GL(n_τ)` act on lattices with bases of products of minors, and
a weight `κ` counts the columns of each height. For the reversed weight `κ'_τ(h) = κ_τ(|n_τ| - h)`,
the representation of weight `κ` composed with `g ↦ g⁻¹ᵀ` is that of weight `κ'` twisted by a power
of the determinant, through a unimodular, isometric, equivariant integer matrix. With this matrix,
the representation of mixed weight with positive part `kp` and negative part `km` embeds integrally
into the tensor product of the representation of weight `kp` with that of weight `km` composed with
`g ↦ g⁻¹ᵀ`. For a splitting `ε : N ⊕ m ≃ n` of the letters, this embedding sends the Cartan product
of vectors of weights `kp` and `km` to their tensor, and the squared norm of the product is
multiplicative. Finally, the representations of `GL n` with parameters `l` and `-l` are paired
invariantly by an integer matrix.

## Main definitions and results

* `New.GL.exists_star_matrix`: the product of the Hodge stars of the columns, a signed bijection
  between basis tensors that replaces each column by its complement.
* `New.GL.exists_int_duality_matrix`: the integer matrix by which the star maps one Weyl module to
  the other.
* `New.GL.IsDualIsometry`, `New.exists_isDualIsometry`: this matrix is unimodular, isometric and
  equivariant; `New.exists_dual_isometry` states these properties as one conjunction.
* `New.GL.MixedCartanEmbedding`: the integer matrix of the embedding and the four properties asked
  of it; `New.GL.weylEvalAt` is the evaluation vector at the array `New.permArray` of a map of rows.
* `New.mixedWeight`: the weight with `kp τ i + km τ (card n - i)` columns of height `i`.
* `New.nonempty_mixedCartanEmbedding`, `New.mixedCartan`: such an embedding exists for this weight,
  and a chosen one.
* `New.Rows.cartanProduct`: the product; `New.Rows.mixedCartan_mulVec_cartanProduct`: `mixedCartan`
  sends it to the tensor of the factors.
* `New.exists_isDualPairing_of_isHCParam`: the pairing is invariant and computes `New.ofAlgForm` at
  `-l`. It is invertible up to the hook number. It is isometric for the Gram norms `New.weylNormSq`.

Notions from other files:
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.nablaFamily`: The module of Borel semi-invariant polynomials of weight `New.diagramWeight`,
  in which `New.nablaBasis` gives coordinates (`New.sum_coords_nablaBasis`).
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ.
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.weylEval`: The vector of values of the basis minor products at an array y.

## Relation to the literature

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. Here
the results are stated for products of GL_n. The duality and the Cartan map are given by integer
matrices that are isometric and equivariant over fields of characteristic 0. The duality has an
integral inverse and the Cartan map has an integral left inverse. Source: Fulton, Harris,
Representation Theory, 1991, section 15.5; Jantzen 2003; for Jacobi's identity, Grinberg, An
Introduction to Algebraic Combinatorics, Thm 6.4.48.
-/

namespace New

/-!
## A unimodular isometry between the Weyl lattices of dual weights

Coordinates refer to the basis `New.nablaBasis` of products of minors, indexed by
`New.WeylIndexFamily`, and `New.weylGram` is the Gram matrix. Throughout, `rankAt n τ` is `|n_τ|`,
the number of rows at `τ`, and `e'` is the enumeration `e` reversed. The diagrams `κ` and `κ'` are
complementary if `κ'_τ(h) = κ_τ(|n_τ| - h)` for `1 ≤ h < |n_τ|`. Basis tensors are indexed by
`New.ColumnFilling`, and the Weyl modules lie in the tensors through `New.fillingMatrix`.
-/

section Duality

open _root_.ComplexOrder _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.«GL» _root_.SetLike _root_.Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

variable [DecidableEq Φ]

/-- Let `e'` be the enumeration `e` of the rows reversed, and let `κ'_τ(h) = κ_τ(|n_τ| - h)` for
`1 ≤ h < |n_τ|`. There are integer matrices `J` and `K`, inverse to each other, such that `J` is an
isometry for the Gram matrices `New.weylGram`, and over every field of characteristic zero `J`
sends the evaluation vector at the frame `e` to that at `e'` and satisfies
`S_κ(g⁻¹ᵀ) J = J W(g)`, where `S` is `New.schur` and `W = New.weylRep κ' (-d)` is
`∏_τ det(g_τ)^(-d_τ)` times `S_κ'`, with `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. These are the fields of
`New.GL.IsDualIsometry` written out. -/
lemma exists_dual_isometry (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : e' = fun τ : Φ ↦ (e τ).trans Fin.revPerm)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ)
      (K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ),
      J * K = 1 ∧ K * J = 1 ∧
      Jᵀ * weylGram n κ * J = weylGram n κ' ∧
      ∀ (R : Type) [Field R] [CharZero R],
        J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') ∧
        ∀ g : ∀ τ : Φ, GL (n τ) R,
          schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
            J.map (Int.cast : ℤ → R) *
              weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
  subst h_rev
  obtain ⟨J, hJ⟩ := exists_isDualIsometry e hκ
  obtain ⟨K, hJK, hKJ⟩ := hJ.exists_inv
  exact ⟨J, K, hJK, hKJ, hJ.gram_eq, fun R _ _ ↦ ⟨hJ.mulVec_weylEval R, hJ.equivariant⟩⟩

/-- Let the column counts of `κ'` be those of `κ` reversed. Then the hook number
`hookNumber κ' (rankAt n)` of `κ'`, by which the matrix of Fock pairings inverts the Gram matrix of
`κ'`, times the inverse of the Gram matrix of `κ` is an integer matrix. -/
lemma GL.exists_weylGram_mul_eq_hookNumber_dual_smul
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      weylGram n κ * B = hookNumber κ' (rankAt n) • 1 := by
  -- The duality `J` is unimodular and carries the Gram matrix of `κ` to that of `κ'`, which the
  -- matrix `F` of Fock pairings inverts up to the hook number of `κ'`.
  obtain ⟨J, K, hJK, -, h_gram, -⟩ := exists_dual_isometry (rowEquivFin n) _ rfl hκ
  let F : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ') ℤ :=
    of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ' i) (nablaBasis ℤ n κ' j)
  have h_fock : weylGram n κ' * F = hookNumber κ' (rankAt n) • 1 := weylGram_mul_fockPairing
  have h_inv : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  refine ⟨J * F * Jᵀ, ?_⟩
  calc weylGram n κ * (J * F * Jᵀ) = Kᵀ * Jᵀ * weylGram n κ * (J * F * Jᵀ) := by
        rw [h_inv, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * weylGram n κ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = hookNumber κ' (rankAt n) • 1 := by
        rw [h_gram, h_fock, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h_inv]

/-- The hook number of the dual weight clears denominators. Let `κ'` be `κ` with its column counts
reversed, `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|`, and let `f` be a Borel semi-invariant
polynomial of weight `κ` over a commutative ring `R` (`f ∈ nablaFamily R n κ`). Then
`hookNumber κ' (rankAt n) • f` equals `toPoly n κ ζ = Σ_i (Gζ)_i b_i` for some vector `ζ` of the
Weyl module, where `ζ` has coordinates indexed by `WeylIndexFamily n κ`, `G` is the integer Gram
matrix `weylGram`, `b_i` are the basis minor products `nablaBasis`, and the hook number is the Fock
norm `F(∂)F(0)` of the product `F` of the leading principal `h×h` minors raised to `κ'_τ(h)`. -/
lemma GL.exists_toPoly_eq_hookNumber_dual_smul {R : Type} [CommRing R]
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ' (rankAt n) • f := by
  -- With `G B = hookNumber • 1` for the Gram matrix `G` and `c` the coordinates of `f` in
  -- `nablaBasis`, take `ζ = B *ᵥ c`.
  obtain ⟨B, hB⟩ := exists_weylGram_mul_eq_hookNumber_dual_smul hκ
  obtain ⟨c, rfl⟩ : f ∈ (nablaCombination κ).range := range_nablaCombination.ge hf
  refine ⟨B.map (↑) *ᵥ c, ?_⟩
  rw [← nablaCombination_weylGramOver_mulVec, mulVec_mulVec, ← map_mul_intCast, hB]
  simp [Matrix.map_intCast, ← C_mul']

end Duality

/-!
## Integral embedding of a mixed weight into a tensor product with an inverse-transpose twist

The embedding is the product of the multiplication table `New.GL.comulMatrix` of the bases of minor
products and the duality matrix of `New.exists_isDualIsometry`. Here `WeylIndex n κ` is
`WeylIndexFamily (fun _ : Φ ↦ n) κ`, with the same rows `n` at every place.
-/

end New

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

/-!
## The invariant integral pairing of opposite weights

`New.IsHCParam κ e l` says that `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`.
`New.ofAlgForm` passes from vector-valued algebraic forms to functions on the adelic group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.MixedModel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mixed models and zero terms of a pair with one split space: Levi and radical laws

Let V = range l ⊕ ιV₀ ⊕ range k be a splitting of a hermitian space V over V₀
(`New.Space.Splitting`: isotropic dual frames k, l and an isometry ι, the field `i`, from V₀), and
let T be another space. The splitting induces splittings of Hom(V,T) and Hom(T,V). This file
computes, for these, the zero term and the mixed model of the representation `New.pairWeil` of the
pair.

* `New.Space.Splitting.homSource`, `New.Space.Splitting.homTarget`: the induced splittings of
  Hom(V,T) over Hom(V₀,T) and of Hom(T,V) over Hom(T,V₀).
* `New.Space.Splitting.homSlice`: the term f[x] of an adelic n' × p matrix x in the mixed model;
  `New.Space.Splitting.hasSum_theta_homSlice`: θ(f) is the sum of the θ(f[T.x⁻¹x]) over rational
  x; `New.Space.Splitting.symm_homSource_zeroTerm_eq_integral`: the integral of the terms over
  adelic x is the zero term for the splitting with k and l exchanged;
  `New.Space.Splitting.homSlice_rho`: the law of f[x] under the Heisenberg operators.
* `New.Space.Splitting.homSource_zeroTerm_pairWeil`,
  `New.Space.Splitting.homTarget_zeroTerm_pairWeil`: the zero term of ω(g,h)f, resp. ω(h,g)f, when
  gk = km.
* `New.Space.Splitting.homSlice_levi`, `New.Space.Splitting.homSlice_radicalElement`: the laws of
  f[x] under the Levi subgroup and under the radical of the stabiliser of range k.

Notions from other files:
* `New.pairWeil V T a b (g, h)`, written ω_{a,b}(g,h): the Weil representation of x ↦ h x g⁻¹ on the
  data of Hom(V,T), twisted by a(det h) b(det g)⁻¹.
* `New.Space.ϱ`: the Heisenberg operators on the data space 𝒮 of a space.
* `New.Space.Splitting.zeroTerm` (ev): the mean of f(ιy + kb) over b in 𝔸^p / E^p;
  `New.Space.Splitting.slice x f` is ev(ϱ(lx) f).

`kAdelic`, `iAdelic` and `lAdelic` are the frames in adelic coordinates; `kCoord`, `iCoord` and
`lCoord` send kb + ιw + la to b, w and a. In formulas ȷ is `WeilData.j`, ψ is `stdAddChar`, υ is the
splitting character and * is the conjugate transpose.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Space

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.New.AutChar

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}
  {n₀ p : Type} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) (T : Space E n' s')
  (a b : AutChar E) {n₁ q : Type} [Fintype n₁] [DecidableEq n₁] [Fintype q] [DecidableEq q]
  {s₁ : n₁ → ℤˣ} {V₁ : Space E n₁ s₁}

namespace Splitting

/-! ### The induced splittings and their frames -/

/-- The zero term on Hom(V,T) is the same for two splittings of V with orthogonal frames k and
equal ι. -/
lemma zeroTerm_homSource_congr {D' : V.Splitting V₀ q} (hk : D'.kᴴ * V.J * D.k = 0)
    (hi : D'.i = D.i) :
    (D'.homSource T).zeroTerm = (D.homSource T).zeroTerm := by
  apply zeroTerm_congr
  · simp [hk, hom, homSource, conjTranspose_kronecker, conjTranspose_J,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
  · simp [hi, homSource]

/-- Zero terms on Hom(·, T) can be taken in stages: for splittings D of V over V₀ and D' of V₀ over
V₁, the zero term for the splitting of Hom(V,T) induced by the composite `D.comp D'` is the zero
term for D' applied after the zero term for D. -/
lemma zeroTerm_homSource_comp (D' : V₀.Splitting V₁ q) (f : 𝒮 (V.hom T)) :
    ((D.comp D').homSource T).zeroTerm f =
      (D'.homSource T).zeroTerm ((D.homSource T).zeroTerm f) := by
  -- By `zeroTerm_congr`, as `(D.comp D').k` is isotropic, the zero term is that of
  -- `(D.homSource T).comp (D'.homSource T)`, which `zeroTerm_comp` computes in stages.
  have h_iso := (D.comp D').gram_kk
  have h_zeroTerm_eq :
      ((D.comp D').homSource T).zeroTerm = ((D.homSource T).comp (D'.homSource T)).zeroTerm := by
    apply zeroTerm_congr
    · -- simp_all, not simp: the blocks of `h_iso` are needed to simplify the goal.
      simp_all [comp, hom, homSource, ← ext_iff, Matrix.mul_assoc, conjTranspose_kronecker,
        conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_J, ← mul_kronecker_mul,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul]
    · simp [comp, hom, homSource, Matrix.mul_assoc, ← mul_kronecker_mul, ← transpose_mul,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
  rw [h_zeroTerm_eq, zeroTerm_comp]

section

omit [WeilData E]

/-- The adelic k-frame of the splitting `New.Space.Splitting.homSource` of Hom(V,T) is the Kronecker
product of the inverse of `New.Space.dualFrame` of T with the transpose of `lCoord`. -/
lemma homSource_kAdelic : (D.homSource T).kAdelic = ↑T.dualFrame⁻¹ ⊗ₖ D.lCoordᵀ := by
  simp [kAdelic, hom, homSource, Matrix.mul_assoc, map_kronecker, map_J_inv, transpose_map, map_J,
    ← mul_kronecker_mul, ← transpose_mul, dualFrame, lCoord]

/-- The adelic l-frame of the splitting `New.Space.Splitting.homSource` of Hom(V,T) is the Kronecker
product of x_T⁻¹ with the transpose of `kCoord`, where x_T is the point of T. -/
lemma homSource_lAdelic : (D.homSource T).lAdelic = ↑T.x⁻¹ ⊗ₖ D.kCoordᵀ := by
  simp [lAdelic, hom, homSource, Matrix.mul_assoc, map_kronecker, transpose_map, map_J,
    ← mul_kronecker_mul, ← transpose_mul, kCoord]

lemma homSource_iAdelic : (D.homSource T).iAdelic = 1 ⊗ₖ D.iCoordᵀ := by
  simp [iAdelic, ratMap, hom, homSource, Matrix.mul_assoc, map_kronecker, transpose_map, map_J_inv,
    map_J, ← mul_kronecker_mul, ← transpose_mul, iCoord]

end

/-! ### The mixed model on Hom(V,T) -/

/-- For a splitting `D` of V over V₀ and an adelic n′ × p matrix x, `New.Space.Splitting.homSlice`
at x_T⁻¹x (x_T the point of T) equals `New.Space.Splitting.slice` at x, read as a vector on n′ × p,
for `homSource`. That is the splitting of Hom(V,T) over Hom(V₀,T) induced by `D`. A slice at x is
the bounded map f ↦ ev(ϱ(lx)f) from 𝒮(Hom(V,T)) to 𝒮(Hom(V₀,T)). -/
lemma homSlice_eq_slice (x : Matrix n' p (𝔸 E)) :
    D.homSlice T (T.x⁻¹.val * x) = (D.homSource T).slice (matrixToVec x) := by
  simp [homSlice, slice, homSource_lAdelic, kronecker_mulVec_eq_matrixToVec]

/-- Suppose g k = k m with m ∈ GL_p(𝔸) (`hk`), and g₀ is the block of g on ιV₀ (`hi`). On Hom(V,T),
ev ω_{aυ^p,b}(g,h)f = χ_T(det m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) ev f,
with ev the zero term, n′ the rank of T and χ_T(x) = b(x/x̄)υ(x)^(−n′) (`New.AutChar.spaceChar`). -/
lemma homSource_zeroTerm_pairWeil (g : G E s) (g₀ : G E s₀) (m : GL p (𝔸 E))
    (hk : D.ActsOnFrame g m.val)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = adeleMatrix (s := s₀) g₀) (h : G E s')
    (f : 𝒮 (V.hom T)) :
    (D.homSource T).zeroTerm (pairWeil V T (a * upsilonU1 ^ card p) b (g, h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) ((D.homSource T).zeroTerm f) := by
  -- On the maps `x' * D.lCoord` the pair `(g, h)` acts by `x' ↦ h x' mᴴ` (in the coordinates
  -- `T.dualFrame`).
  let M : Matrix (n' × p) (n' × p) (𝔸 E) :=
    (T.dualFrame.val * h.adeleMatrix * T.dualFrame⁻¹.val) ⊗ₖ m.valᴴᵀ
  have h_lCoord_inv : D.lCoord * g⁻¹.adeleMatrix = m.valᴴ * D.lCoord := by
    have h_adj : (g.adeleMatrix * D.kAdelic)ᴴ = (D.kAdelic * m.val)ᴴ := congrArg conjTranspose hk
    simpa [lCoord, adeleMatrix_inv, Matrix.mul_assoc] using congrArg (· * stdForm E s) h_adj
  have h_onHom_kAdelic :
      (G.onHom (g, h)).adeleMatrix * (D.homSource T).kAdelic = (D.homSource T).kAdelic * M := by
    simp [M, h_lCoord_inv, homSource_kAdelic, ← mul_kronecker_mul,
      ← transpose_mul, Matrix.mul_assoc]
  have h_onHom_iAdelic :
      (D.homSource T).iCoord * ((G.onHom (g, h)).adeleMatrix * (D.homSource T).iAdelic) =
        (G.onHom (g₀, h)).adeleMatrix := by
    -- Without -coord_mul_frame_mul, simp loops between it and the bracketing by mul_assoc.
    simp [iCoord, ← hi, adeleMatrix_inv, -coord_mul_frame_mul, homSource_iAdelic, Matrix.mul_assoc,
      conjTranspose_kronecker, conjTranspose_transpose_eq_transpose_conjTranspose,
      ← mul_kronecker_mul, ← transpose_mul]
  have h_det_M : M.det = (Unitary.toUnits h.det ^ card p * star m.det ^ card n').val := by
    rw [det_kronecker, det_units_conj, det_transpose, det_conjTranspose]
    simp
  -- The factors `upsilonU1 (det h) ^ p` cancel, and `det g = (det m / star (det m)) * det g₀`.
  -- ↓: map_mul and map_pow split the character values before simp unfolds the characters.
  have h_char : pairChar (a * upsilonU1 ^ card p) b (g, h) *
        (chiAdelic (Unitary.toUnits h.det ^ card p * star m.det ^ card n'))⁻¹ =
      ((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n' *
        pairChar a b (g₀, h) := by
    simp [pairChar_apply, D.det_eq_divStar_mul g g₀ m hk hi, ↓map_mul, ↓map_pow, chiAdelic, υ_star,
      mul_pow, spaceChar, baseChange_apply_coe_toFun]
    field_simp
  rw [pairWeil_apply, map_smul, (D.homSource T).zeroTerm_omega (G.onHom (g₀, h)) h_onHom_iAdelic
    h_onHom_kAdelic _ h_det_M, pairWeil_apply, smul_smul, smul_smul, h_char]

/-! ### The Levi and radical laws -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For the Levi element g = `New.Space.Splitting.levi` (m, g₀), which has gk = km and gι = ιg₀:
(ω_{aυ^p,b}(g,h)f)[x] = χ_T(det m)⁻¹ |det m|^(n′/2) ω_{a,b}(g₀,h) f[h⁻¹xm],
with f[x] = `New.Space.Splitting.homSlice` x f, n′ the rank of T and χ_T(y) = b(y/ȳ)υ(y)^(−n′). -/
lemma homSlice_levi (m : GL p (𝔸 E)) (g₀ : G E s₀) (h : G E s') (x : Matrix n' p (𝔸 E))
    (f : 𝒮 (V.hom T)) :
    D.homSlice T x (pairWeil V T (a * upsilonU1 ^ card p) b (D.levi (m, g₀), h) f) =
      (((b.spaceChar (card n')).val m.det).val⁻¹ * √(ideleAbs m.det) ^ card n') •
        pairWeil V₀ T a b (g₀, h) (D.homSlice T (h⁻¹.adeleMatrix * x * m.val) f) := by
  -- Move the pair past `ϱ` by `rho_pairWeil`, then past the zero term.
  -- The hole is the matrix form of `D.levi (m, g₀)`, which simp reaches by unfolding `levi`.
  simp [D.homSource_zeroTerm_pairWeil T a b _ g₀ m, homSlice, levi, Matrix.mul_assoc,
    rho_pairWeil, Matrix.mul_add, Matrix.add_mul]

end Splitting

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.FiniteAction
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil representation of unitary pairs: finite action, sums, negation and change of point

This file studies the Weil representation `New.pairWeil` S T a b of a pair of unitary groups on
data on Hom(S,T). Here S and T are hermitian spaces of ranks n and n′, Hom(S,T) is the space of
n′ × n matrices, and θ denotes the theta functional. The file describes the action of finite points
on named data. It also describes the behaviour of the action and of θ when a space is split as a
sum, when the form of one space is negated, and when a point is moved.

## Main definitions and results

* `New.pairWeil_schrodingerOp_of_mem_supportedOn`: a pair supported on `A` and its conjugate
  (`New.Gf.supportedOn`) replaces `Ψ` by `Ψ (h⁻¹ · g)`, up to an explicit scalar.
* `New.pairWeil_schrodingerOp_of_mem`: an integral pair (`New.stdLevel`) moves `Ψ` and the vector
  together.
* `New.conj_weilMultiplier_of_eq_neg`, `New.exists_theta_negSource`: negation conjugates the
  multiplier and θ, up to a factor; `New.pairWeil_negSource`: it intertwines the actions of the pair
  once the characters are changed.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.weilMultiplier`: Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ), with d_τ the block of g_τ on the negative
  coordinates.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.
-/

noncomputable section

namespace New

/-!
## Action of finite points of a pair on named data

The action `New.pairWeil S T a b` of a pair `(g, h)`, finite or integral at `A`, on named data. Let
`A` be a set of finite places disjoint from its conjugate. A Schwartz–Bruhat function `Ψ` above `A`
(`New.IsSchwartzBruhat`) names the operator `(S.hom T).schrodingerOp A Ψ` on the space of data of
Hom(S, T).

* `New.pairWeil_eq_smul_of_projOn_eq`, `New.SiegelWeil.projOn_pairWeil`: the action on vectors that
  are vacua above `A` (fixed by `New.Space.projOn`).
-/

section PairFinite

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.Kronecker _root_.Unitary _root_.Fintype _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.Space

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)}

/-! ### Supports, integrality and determinants -/

/-! ### Scalars and the finite multiplier -/

/-- Scalar finite points are central in the finite adelic unitary group. -/
lemma Seesaw.commute_scalarFin {ν : unitary (𝔸f E)} (g : Gf E n) : Commute (scalarFin n ν) g :=
  Subtype.ext (scalar_commute ..)

end

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} [WeilData E] {S : Space E n s}
  {T : Space E n' s'} {a b : AutChar E}

/-! ### The action on named data -/

/-- Let `A` be disjoint from its conjugate, `Ψ` a Schwartz–Bruhat function above `A`, and `g`, `h`
finite points supported on `A` and its conjugate. Let `pairWeil` be the representation
(g, h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮 of `S.hom T`, the space of n' × n matrices, and let
`schrodingerOp A Ψ` be the operator Ψ⊗ on that 𝒮. Then `pairWeil` at `(g, h)` applied to
`schrodingerOp A Ψ f` equals `schrodingerOp A Ψ' f`, with Ψ'(x) = Ψ(h⁻¹ x g), times the factor
`χ_S (det h) / χ_T (det g) * |det g| ^ (n' / 2) / |det h| ^ (n / 2)`. Here determinants are on `A`
(`detOn`), `ideleAbs` is the idele norm, `χ_S = a.spaceChar n` and `χ_T = b.spaceChar n'`, with
`a.spaceChar k` the base change of `a` times `υ⁻ᵏ`. -/
lemma pairWeil_schrodingerOp_of_mem_supportedOn (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : Gf E n} {h : Gf E n'} (hg : g ∈ supportedOn n A)
    (hh : h ∈ supportedOn n' A) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      ((a.spaceChar (card n)).val (detOn A h.val) / (b.spaceChar (card n')).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card n' / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec (h⁻¹.val.val * vecToMatrix x * g.val.val))) f := by
  let u : Gf E (n' × n) := (onHom ((1, g), 1, h) : G E (homSigns s s')).2
  -- the matrix of `u` is the Kronecker product `h ⊗ₖ g⁻¹ᵀ`
  have h_det : detOn A u.val = detOn A h.val ^ card n / detOn A g.val ^ card n' :=
    eq_div_of_mul_eq' (by aesop (add simp [u, det_kronecker, det_ne_zero]))
  -- `a (det h)` and `b (det g)` are values of the base changes at `detOn A h` and `detOn A g`
  have h_scalar : pairChar (s := s) (s' := s') a b ((1, g), 1, h) *
        (starRingEnd ℂ) (chiAdelic (detOn A u.val)) =
      (a.spaceChar (card n)).val (detOn A h.val) / (b.spaceChar (card n')).val (detOn A g.val) *
        √(ideleAbs (detOn A g.val)) ^ card n' / √(ideleAbs (detOn A h.val)) ^ card n := by
    rw [h_det, map_div, map_pow, map_pow]
    simp [detFin_of_mem_supportedOn hA, AutChar.spaceChar, AutChar.baseChange_apply_coe_toFun, hg,
      hh,
      chiAdelic, mul_pow, field, ← Complex.inv_eq_conj, Circle.norm_coe]
  -- `ω u` moves `Ψ` to `Ψ (u⁻¹ ·)`, with the factor `conj (chiAdelic (detOn A u))`
  rw [pairWeil_apply, onHom_fin, omega_schrodingerOp_of_mem_supportedOn hA _
    (onHom_mem_supportedOn hg hh), smul_smul, h_scalar]
  simp only [onHom_snd_inv_mulVec]

end PairFinite

/-!
## Pairs under sums of spaces, negation of a form and change of point

* `New.negSource`: the change of coordinates `x ↦ (1, u⁻¹) x` from Hom(S⁻,T) to Hom(S,T), with
  u ∈ Ô of norm −1 and S⁻ = `S.neg` the space with the negated form; `negSource.map` pulls data
  on Hom(S,T) back to data on Hom(S⁻,T).
* `New.theta_boxProd_target`, `New.theta_boxProd_source`: θ of a product f ⊠ f' of data is
  θ(f)θ(f').
-/

section PairSumNegation

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.New.CoordChange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.New.Fock _root_.ComplexConjugate _root_.GRHReadable.New.Weil _root_.Int

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ}
  {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {S V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s} {g₁ : G E s₁}
  {g₂ : G E s₂}

/-! ### Sums -/

/-! ### Negation of the source -/

/-- Let S⁻ = `S.neg` be the space with signs −s and matrix −J. Let `negSource.map` be the antilinear
map from data on Hom(S,T) to data on Hom(S⁻,T) induced by the change of coordinates x ↦ (1, u⁻¹)x,
with u in Ô of norm −1. This map carries ω_{a,b}(g,h) f to ω_{a⁻¹υ^n, b⁻¹υ^(n')}(g⁻,h) applied to
the image of f; these are the characters that belong to the inverse splitting characters. Here υ is
`New.WeilData.upsilonU1`, g⁻ = `New.G.neg` g is the element of signs −s with the same matrix as g,
and n, n' are the ranks of S and T. -/
lemma pairWeil_negSource (h : G E s') (f : 𝒮 (S.hom T)) :
    pairWeil S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') (g.neg, h)
        (negSource.map f) =
      negSource.map (pairWeil S T a b (g, h) f) := by
  -- `negSource` is a scalar map, so it intertwines the two actions on vectors, hence on data up to
  -- the ratio of the multipliers (`CoordChange.map_omega`), which `conj_weilMultiplier_of_eq_neg`
  -- computes.
  have h_signs : homSigns (-s) s' = -homSigns s s' := by simp [funext_iff, pairSign]
  have h_mat : (onHom (g.neg, h)).adeleMatrix = (onHom (g, h)).adeleMatrix := by simp [← map_inv]
  have ω_eq : negSource.map ((S.hom T).ω (onHom (g, h)) f) =
      (upsilonU1.val (onHom (g, h)).det : ℂ) •
        (S.neg.hom T).ω (onHom (g.neg, h)) (negSource.map f) :=
    negSource.map_omega (by simp [negSource, h_mat, ContinuousAddEquiv.mk', mulVec_smul])
      (conj_weilMultiplier_of_eq_neg h_signs h_mat) f
  -- `det (onHom (g, h)) = det h ^ n * (det g)⁻¹ ^ n'`, so the powers of `upsilonU1` in the new
  -- characters give the factor in `ω_eq`; conjugation inverts the values of `a` and `b`.
  have h_char : conj (pairChar a b (g, h)) * (upsilonU1.val (onHom (g, h)).det : ℂ) =
      pairChar (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') (g.neg, h) := by
    simp [det_onHom, Circle.norm_coe, ← Complex.inv_eq_conj, field]
  rw [pairWeil_apply, pairWeil_apply, map_smulₛₗ, ω_eq, smul_smul, h_char]

variable (S T)

/-- There is a complex number `c` of modulus one such that, for every datum `f` on `Hom(S, T)`, the
theta functional `θ` of `Hom(S⁻, T)` (with `S⁻ = S.neg`) at `c • negSource.map f` is the complex
conjugate of `θ f` for `Hom(S, T)`. Here `negSource.map` is the antilinear map from data on
`Hom(S, T)` to data on `Hom(S⁻, T)` induced by the change of coordinates x ↦ (1, u⁻¹)x, where u is
the chosen element of Ô of norm −1. -/
lemma exists_theta_negSource :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : 𝒮 (S.hom T), (S.neg.hom T).θ (c • negSource.map f) = conj ((S.hom T).θ f) := by
  -- `negSource` matches the rational points of the two spaces, so `θ f = c * conj (θ (map f))`
  -- with `‖c‖ = 1` (`CoordChange.exists_theta_omega_map` with `g = 1`).
  have h_rat (x : n' × n → 𝔸 E) (hx : (negSource (s := s) (s' := s')).φ x ∈ (S.hom T).ratVectors) :
      (1 : G E (homSigns (-s) s')) • x ∈ (S.neg.hom T).ratVectors := by
    simp [Space.neg, mem_ratVectors_hom] at hx ⊢
    rwa [← smul_mul, ← T.x.1.mul_smul]
  obtain ⟨c, hc, hθ⟩ := negSource.exists_theta_omega_map (S.hom T) (S.neg.hom T) 1 h_rat
  exact ⟨conj c, by simpa using hc, fun f ↦ by simp [hθ f]⟩

/-! ### Change of point -/

end PairSumNegation

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

omit [DecidableEq n] in
/-- If the `i`-th term is the sum of `y U` over the subspaces `U` of 𝔽_w^n of dimension `i`, then
the sum `New.heckePolyEval` is the sum of `heckePolyCoeff X U • y U` over all subspaces. -/
lemma heckePolyEval_sum_finrank_eq (y : Submodule (ResField w) (n → ResField w) → W) (X : ℂ) :
    heckePolyEval n w (fun i : ℕ ↦ ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) |
        Module.finrank (ResField w) U = i}, y U) X =
      ∑ U : Submodule (ResField w) (n → ResField w), heckePolyCoeff X U • y U := by
  have h_dim (U : Submodule (ResField w) (n → ResField w)) :
      Module.finrank (ResField w) U ∈ range (card n + 1) :=
    mem_range_succ_iff.mpr (U.finrank_le.trans_eq (Module.finrank_pi _))
  rw [← sum_fiberwise_of_maps_to fun U _ ↦ h_dim U, heckePolyEval]
  simp only [smul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun U hU ↦ ?_
  rw [heckePolyCoeff, (mem_filter.mp hU).right, card_ResField]

/-- On K_w-fixed vectors the Hecke polynomials at a split place w and at its conjugate are sums over
the subspaces U of 𝔽_w^n, with coefficients `New.heckePolyCoeff` and coset representatives the
transpose, respectively the inverse, of γ_U = `New.basicCosetRep U`. -/
lemma heckePolyOp_eq_sum (hw : w.IsSplit) {v : W} (hv : v ∈ sphericalAt π w) (X : ℂ) :
    heckePolyOp π hw X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v ∧
    heckePolyOp π hw.star X v =
      ∑ U : Submodule (ResField w) (n → ResField w),
        heckePolyCoeff X U • π (ofSplitPlace hw (basicCosetRep U)⁻¹) v := by
  have hv_level : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  -- The operators `T_{w,i}` and `T_{w̄,i}` are sums over the subspaces `U` of dimension `i`.
  have h_at (i : ℕ) : heckeSplit π hw i v =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | Module.finrank (ResField w) U = i},
        π (ofSplitPlace hw (transposeGL (basicCosetRep U))) v :=
    heckeGL_eq_sum hv_level
  have h_at_star (i : ℕ) : heckeSplit π hw.star i v =
      ∑ U ∈ {U : Submodule (ResField w) (n → ResField w) | Module.finrank (ResField w) U = i},
        π (ofSplitPlace hw (basicCosetRep U)⁻¹) v :=
    (heckeSplit_star hw i hv).trans (heckeFun_basicDoubleCoset_inv hv_level)
  simp only [← heckePolyEval_sum_finrank_eq]
  simp [heckePolyOp, heckePolyEval, h_at, h_at_star]

namespace SiegelWeil

/-! ### The Hecke polynomials on the vacuum -/

/-- The product of `1 - q ^ j * X` over `j < k + l` splits into the first `k` factors and the
product of length `l` at `q ^ k * X`. -/
lemma qPochhammer_add (q k l : ℕ) (X : ℂ) :
    qPochhammer q (k + l) X = qPochhammer q k X * qPochhammer q l ((q : ℂ) ^ k * X) := by
  simp only [qPochhammer, prod_range_add, pow_add, mul_assoc, mul_left_comm ((q : ℂ) ^ k)]

open _root_.Classical in
/-- The `q`-binomial theorem weighted by integrality at `w`. Let `y` be a matrix over `E_w` with
columns indexed by `ι₂`, `c : ℂ`, and `γ_U = basicCosetRep U`. The sum over the subspaces `U` of
`𝔽_w^ι₂` of `heckePolyCoeff X U * c ^ dim U` times the indicator that `y γ_U⁻¹` is integral is
`qPochhammer q (card ι₂ - r) (X * c)` times the indicator that `y` is integral, where `r` is the
rank of `y` modulo `w`. -/
lemma sum_heckePolyCoeff_mul_ite_integral_eq {ι₁ ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂]
    (X c : ℂ) (y : Matrix ι₁ ι₂ (LocField w)) :
    ∑ U : Submodule (ResField w) (ι₂ → ResField w),
        heckePolyCoeff X U * (c ^ Module.finrank (ResField w) U *
          if ∀ (i : ι₁) (j : ι₂), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1 then 1 else 0) =
      qPochhammer w.q (card ι₂ - (y.map residueOrZero).rank) (X * c) *
        if ∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1 then 1 else 0 := by
  -- Only the subspaces `U` of the kernel of `y` modulo `w` contribute, and only for integral `y`.
  have h_integral (U : Submodule (ResField w) (ι₂ → ResField w)) :
      (∀ (i : ι₁) (j : ι₂), v ((y * (basicCosetRep U)⁻¹.val) i j) ≤ 1) ↔
        (∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1) ∧ U ≤ residueKer y := by
    rw [v_mul_inv_le_one_iff (basicCosetRep_mem_and_residueKer_eq U).left,
      (basicCosetRep_mem_and_residueKer_eq U).right]
  have h_coeff (U : Submodule (ResField w) (ι₂ → ResField w)) :
      heckePolyCoeff X U * c ^ Module.finrank (ResField w) U = heckePolyCoeff (X * c) U := by
    simp only [heckePolyCoeff, ← neg_mul, mul_pow, mul_right_comm]
  have h_binom : ∑ U : Submodule (ResField w) (ι₂ → ResField w) with U ≤ residueKer y,
      heckePolyCoeff (X * c) U =
        qPochhammer w.q (card ι₂ - (y.map residueOrZero).rank) (X * c) := by
    rw [q_binomial_submodule, card_ResField, card_sub_rank_eq_finrank_ker]
  simp only [h_integral, ← mul_assoc, h_coeff]
  by_cases hy : ∀ (i : ι₁) (j : ι₂), v (y i j) ≤ 1
  · simp only [← h_binom, sum_filter, ite_eq_left hy, and_iff_right hy, mul_one, mul_boole]
  · simp [hy]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- An adelic matrix lies in the box of vectors integral at w if and only if its component at w has
integral entries. -/
lemma matrixToVec_mem_integralBox_singleton (y : Matrix m n (𝔸f E)) :
    matrixToVec y ∈ integralBox (m × n) {w} ↔ ∀ (i : m) (j : n), v (y.map (evalAt w) i j) ≤ 1 := by
  simp [mem_integralBox, idem_mul_mem_Ô, matrixToVec, evalAt_apply]

variable [WeilData E]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {f : 𝒮 (S.hom T)} {p : ℂ → ℂ}

/-- The Weil representation `New.pairWeil S T a b` restricted to the finite adelic points of the
unitary group of S. -/
noncomputable def pairWeilSource (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E n) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inl (G E s) (G E t)).comp (MonoidHom.inr (GInf E s) (Gf E n))

/-- The Weil representation `New.pairWeil S T a b` restricted to the finite adelic points of the
unitary group of T. -/
noncomputable def pairWeilTarget (S : Space E n s) (T : Space E m t) (a b : AutChar E) :
    Representation ℂ (Gf E m) (𝒮 (S.hom T)) :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp <| (pairWeil S T a b).comp <|
    (MonoidHom.inr (G E s) (G E t)).comp (MonoidHom.inr (GInf E t) (Gf E m))

lemma pairWeilSource_apply (g : Gf E n) :
    pairWeilSource S T a b g f = pairWeil S T a b ((1, g), 1, 1) f :=
  rfl

lemma pairWeilTarget_apply (h : Gf E m) :
    pairWeilTarget S T a b h f = pairWeil S T a b ((1, 1), 1, h) f :=
  rfl

/-! ### Transfer through equivariant maps and lifts -/

end SiegelWeil

/-! ### The Hecke polynomial of a character -/

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.LagrangianZeroTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.SiegelWeil.CompleteSplitting end GRHReadable.New.SiegelWeil.CompleteSplitting
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lagrangians, zero terms of the Weil representation and vanishing of dominated functionals

Let `S` and `T` be hermitian spaces. The two unitary groups act by `New.SiegelWeil.splitWeil S T` on
the function space of `Hom(S, T)`. The file defines complete splittings of `S`, Lagrangians and the
zero term of a Lagrangian: the mean of `θ (ϱ z f)` over the maps `z : S → T` vanishing on it, adelic
modulo rational, where `ϱ z` is the Heisenberg translation by `z`. It computes the norm of the zero
term `P.lagrangian.zeroTerm T` of a splitting `P` under the parabolic, and bounds it along the
normalised torus of a second splitting. It then shows, by the Hecke maximum principle, that a
continuous invariant functional vanishes if it is dominated by the norms of the zero terms of the
vacuum and `rank T > rank S > 0`.

## Main definitions and results

* `New.SiegelWeil.CompleteSplitting S p`: splittings of `S` into `p` hyperbolic planes;
  `New.SiegelWeil.Lagrangian S`: Lagrangians. Every Lagrangian comes from a splitting
  (`New.SiegelWeil.Lagrangian.exists_completeSplitting`), and one is chosen for each
  (`New.SiegelWeil.Lagrangian.chosenSplitting`).
* `New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm`: the value `f[x]` in the model
  of a splitting, and the zero term `f[0]` of a Lagrangian, which depends on the Lagrangian only
  (`New.SiegelWeil.zeroTerm_lagrangian_eq_theta`).
* `New.SiegelWeil.theta_normalisedTorus_le`: if `rank T > rank S`, an integrable bound for theta,
  uniform along the torus `New.SiegelWeil.normalisedTorus`.
* `New.SiegelWeil.norm_zeroTerm_parabolic_mul`: an element `g` with `g k = k a` multiplies the norm
  of the zero term by `√|det a| ^ rank T`.
* `New.SiegelWeil.exists_zeroTerm_normalisedTorus_le`: an upper bound, along the normalised torus
  `New.SiegelWeil.normalisedTorus T P x`, for the zero term of a second splitting.
* `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm`: let `S` have even positive rank less than that of
  `T`, with summable zero terms. A continuous functional `ℓ` that is invariant under the group of
  `T` and is dominated, up to an additive constant, by the sum of the norms of the zero terms of the
  translated vacuum is zero.

Notions from other files:
* `New.pairWeil`: the representation `(g, h) ↦ a (det h) b (det g)⁻¹ ω (x ↦ h x g⁻¹)` of the product
  of the two adelic unitary groups on the function space of `Hom(S, T)`.
* `New.Space.Splitting.homSource`, `New.Space.Splitting.homSlice`: the splitting of `Hom(S, T)` over
  `Hom(S₁, T)` induced by a splitting of `S` over `S₁`, and the term `f ↦ f[x]` of its mixed model
  at an adelic matrix `x`.
* `New.Space.schrodingerOp`: the operator on `𝒮 V` attached to a function `Ψ` above a set of split
  places; the indicator `New.boxIndicator` gives the projection `New.Space.projOn` on the vacua
  there.

## Relation to the literature

Known; see `Lib.SiegelWeil.Formula.WeilRange` for sources.
-/

noncomputable section

/-!
## Splittings, Lagrangians and zero terms

A splitting `D : S.Splitting S₁ p` consists of dual isotropic frames `D.k`, `D.l` and an isometry
`D.i` from `S₁` to their complement; `θ _` on the space of rank zero turns a vector into a number.
-/

section Lagrangians

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Filling _root_.Subsingleton _root_.GRHReadable.New.Core _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

/-- The type of Lagrangians of `S`: subspaces `L` of `E ^ n` that are equal to their own orthogonal
complement for the form `x* J y` of `S`. -/
abbrev Lagrangian : Type :=
  {L : Submodule E (n → E) // ∀ y : n → E, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S.J *ᵥ y = 0}

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

attribute [scoped simp] homSlice_zero

attribute [local simp↓] _root_.GRHReadable.New.SiegelWeil.forall_colSpan_dot_eq_zero_iff
/-- Let `D₁` be a splitting of `S` over `S₁`, with isotropic frame `k` and embedding `i` of `S₁`.
Every vector orthogonal to the columns of `k` has the form `k a + i w`. -/
lemma exists_mulVec_add_mulVec_of_orthogonal (y : n → E) (hy : D₁.kᴴ *ᵥ S.J *ᵥ y = 0) :
    ∃ (a : r → E) (w : n₁ → E), D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
  -- The frame `(l, k, i)` has an invertible Gram matrix and is square, so it spans. Write
  -- `y = l b + k a + i w`; orthogonality to `k` gives `b = 0`.
  let M : Matrix n ((r ⊕ r) ⊕ n₁) E := fromCols (fromCols D₁.l D₁.k) D₁.i
  have h_gram : IsUnit (Mᴴ * S.J * M) := by simp only [M, D₁.gram_eq_hyperbolicSum, isUnit_J]
  obtain ⟨X, hXM⟩ : HasLeftInv M := .of_isUnit_gram h_gram
  have hMX : M * X = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp +arith [D₁.card_eq])).1 hXM
  obtain ⟨b, a, w, rfl⟩ :
      ∃ (b a : r → E) (w : n₁ → E), D₁.l *ᵥ b + D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    have h_span : M *ᵥ X *ᵥ y = y := by rw [mulVec_mulVec, hMX, one_mulVec]
    rw [fromCols_mulVec, fromCols_mulVec] at h_span
    exact ⟨(X *ᵥ y) ∘ .inl ∘ .inl, (X *ᵥ y) ∘ .inl ∘ .inr, (X *ᵥ y) ∘ .inr, h_span⟩
  have hb : b = 0 := by simpa [mulVec_add, ← Matrix.mul_assoc] using hy
  exact ⟨a, w, by simp [hb]⟩

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J) (x : p → ℕ)

/-- For a complete splitting `P` of `S` and an adelic matrix `x`, the continuous functional
`f ↦ f[x]`: the slice of `f` at `x`, which is a number, the value at `x` in the Schrödinger model
attached to `P`. -/
def mixedValue (x : Matrix m p (𝔸 E)) : 𝒮 (S.hom T) →L[ℂ] ℂ :=
  θ ((stdSpace E Empty).hom T) ∘L P.homSlice T x

/-- The Lagrangian `k E ^ p` spanned by the columns of the frame `k` of a complete splitting `P`. -/
def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using
                     exists_mulVec_add_mulVec_of_orthogonal P⟩

omit [WeilData E] in
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} (h_le : L.val ≤ L') : L = L' :=
  Subtype.ext (h_le.antisymm fun y hy ↦
    (L.property y).2 fun x hx ↦ (L'.property y).1 hy x (h_le hx))

open _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.New.SiegelWeil.CompleteSplitting

/-- Every Lagrangian `L` of `S` is the span of the isotropic frame `k` of a splitting `P` of `S`
into `r` hyperbolic planes, for some natural number `r`. -/
lemma Lagrangian.exists_completeSplitting (L : Lagrangian S) :
    ∃ (r : ℕ) (P : CompleteSplitting S (Fin r)), P.lagrangian = L := by
  -- Extend a basis `k` of `L` to a splitting `S = ⟨k, l⟩ ⊥ V`. The space `V` is orthogonal to
  -- `L`, so lies in `L`; then its invertible Gram matrix is zero, and `V` has rank zero.
  obtain ⟨k, k_linv, k_range⟩ := exists_hasLeftInv_colSpan_eq L.val
  have mem_iff {y : n → E} : y ∈ colSpan k ↔ (kᴴ * S.J) *ᵥ y = 0 := by
    rw [← mulVec_mulVec, ← forall_colSpan_dot_eq_zero_iff, k_range]
    exact L.property y
  have isotropic : kᴴ * S.J * k = 0 :=
    ext_col fun j ↦ mem_iff.1 ⟨Pi.single j 1, k.mulVec_single_one j⟩
  obtain ⟨d, ε, V, D, rfl⟩ := S.exists_splitting k_linv isotropic
  cases d with
  | zero =>
    let P : CompleteSplitting S (Fin (Module.finrank E L.val)) := by
      use D.k, D.l, 0 <;> simp [D.card_eq, ← ext_iff]
    exact ⟨Module.finrank E L.val, P, Subtype.ext k_range⟩
  | succ d =>
    obtain ⟨c, hc⟩ : ∃ c, D.k * c = D.i :=
      exists_mul_eq_of_col_mem_range fun j ↦ mem_iff.2 (congrArg (col · j) D.gram_ki)
    have h_zero : V.J = 0 :=
      calc V.J = D.iᴴ * S.J * (D.k * c) := by rw [hc, D.gram_ii]
        _ = 0 := by rw [← Matrix.mul_assoc, D.gram_ik, Matrix.zero_mul]
    exact absurd h_zero V.isUnit_J.ne_zero

/-- A natural number `r` and a splitting of `S` into `r` hyperbolic planes whose isotropic frame `k`
spans the Lagrangian `L`, chosen once. -/
def Lagrangian.completeSplitting :
    {P : Σ r : ℕ, CompleteSplitting S (Fin r) // P.snd.lagrangian = L} :=
  Nonempty.some <| by
    obtain ⟨r, P, hP⟩ := L.exists_completeSplitting
    exact ⟨⟨r, P⟩, hP⟩

/-- The number of hyperbolic planes in the splitting chosen for the Lagrangian `L`. -/
abbrev Lagrangian.numPlanes : ℕ := L.completeSplitting.val.fst

/-- The complete splitting of `S` chosen for the Lagrangian `L`; its frame `k` spans `L`
(`New.SiegelWeil.Lagrangian.lagrangian_chosenSplitting`). -/
abbrev Lagrangian.chosenSplitting : CompleteSplitting S (Fin L.numPlanes) :=
  L.completeSplitting.val.snd

lemma Lagrangian.lagrangian_chosenSplitting (L : Lagrangian S) :
    L.chosenSplitting.lagrangian = L :=
  L.completeSplitting.property

/-- The zero term along a Lagrangian `L`: the value at `0` in the Schrödinger model of the chosen
complete splitting `L.chosenSplitting`, whose frame `k` spans `L`. It sends `f` to the mean of
`θ (ϱ z f)` over the maps `z : S → T` that vanish on `L`, adelic modulo rational
(`New.Space.Splitting.zeroTerm_apply`). -/
def Lagrangian.zeroTerm : 𝒮 (S.hom T) →L[ℂ] ℂ := mixedValue T L.chosenSplitting 0

/-- For a complete splitting `P` of `S`, the zero term along its Lagrangian is the value `f[0]` in
the Schrödinger model of `P`, so it does not depend on the splitting chosen. Here `P.homSource T` is
the induced splitting of `Hom(S, T)`, and `θ` on the space of rank zero turns a vector into a
number. -/
lemma zeroTerm_lagrangian_eq_theta (f : 𝒮 (S.hom T)) :
    P.lagrangian.zeroTerm T f = θ ((stdSpace E Empty).hom T) ((P.homSource T).zeroTerm f) := by
  -- The frame `P.k` lies in the span of the chosen frame `Q.k`, so is orthogonal to it.
  let Q : CompleteSplitting S (Fin P.lagrangian.numPlanes) := P.lagrangian.chosenSplitting
  have hQ : Q.lagrangian = P.lagrangian := P.lagrangian.lagrangian_chosenSplitting
  obtain ⟨c, hc⟩ : ∃ c, Q.k * c = P.k := exists_mul_eq_of_col_mem_range fun j ↦
    (congrArg Subtype.val hQ).ge ⟨Pi.single j 1, mulVec_single_one P.k j⟩
  have h_orth : Q.kᴴ * S.J * P.k = 0 := by simp [← hc, ← Matrix.mul_assoc]
  have h_congr : (Q.homSource T).zeroTerm = (P.homSource T).zeroTerm :=
    P.zeroTerm_homSource_congr T h_orth (Subsingleton.elim Q.i P.i)
  change mixedValue T Q 0 f = _
  simp [mixedValue, h_congr]

/-- For a rational isometry `γ` of `S`, the splitting of `S` with no hyperbolic planes whose
complement is `S` itself, mapped in by `γ`. -/
def isometrySplitting : S.Splitting S Empty := by
  use 0, 0, γ <;> simp [↓← mem_U, ← ext_iff]

/-- For a complete splitting `P` of `S` and an isotropic frame `A` with a left inverse, some
rational isometry `γ` makes the columns of `γ P.k` orthogonal to those of `A`. -/
lemma exists_isometry_orthogonal (hA : HasLeftInv A) (h_isotropic : Aᴴ * S.J * A = 0) :
    ∃ γ : U S.J, Aᴴ * S.J * (γ.val.val * P.k) = 0 := by
  -- `A` extends to a splitting of `S`, which has rank `2 * card p`.
  have card_le : card r ≤ card p := by
    obtain ⟨d, ε, V, D, -⟩ := S.exists_splitting hA h_isotropic
    have hP : card n = 2 * card p := by simpa using P.card_eq
    linarith [D.card_eq]
  obtain ⟨ι⟩ : Nonempty (r ↪ p) := Function.Embedding.nonempty_of_card_le card_le
  -- By Witt's theorem some `γ` takes the columns `ι` of the isotropic frame `P.k` to `A`.
  let k' : Matrix n r E := P.k.submatrix id ι
  have h_linv : (P.lᴴ * S.J).submatrix ι id * k' = 1 := (show
    (P.lᴴ * S.J * P.k).submatrix ι ι = 1 by simp)
  have h_orth : k'ᴴ * S.J * P.k = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι id = 0 by simp)
  have h_gram : k'ᴴ * S.J * k' = 0 := (show (P.kᴴ * S.J * P.k).submatrix ι ι = 0 by simp)
  obtain ⟨γ, hγ⟩ : ∃ γ : U S.J, γ.val.val * k' = A :=
    S.witt ⟨_, h_linv⟩ hA (h_gram.trans h_isotropic.symm)
  exact ⟨γ, by rw [← hγ, U.gram_invariant, h_orth]⟩

/-- Let `D₁` split `S` over `S₁`, and let `L` be a Lagrangian of `S` that contains the columns of
`D₁.k`. The preimage of `L` under the embedding `D₁.i` is its own orthogonal complement in `S₁`. -/
lemma mem_comap_iff_forall_dot_eq_zero {L : Lagrangian S} (hL : colSpan D₁.k ≤ L) (y : n₁ → E) :
    y ∈ L.val.comap D₁.i.mulVecLin ↔
      ∀ x ∈ L.val.comap D₁.i.mulVecLin, star x ⬝ᵥ S₁.J *ᵥ y = 0 := by
  have h_isometry (a : r → E) (w : n₁ → E) :
      star (D₁.k *ᵥ a + D₁.i *ᵥ w) ⬝ᵥ S.J *ᵥ D₁.i *ᵥ y = star w ⬝ᵥ S₁.J *ᵥ y := by
    simp [star_mulVec_dotProduct, ← Matrix.mul_assoc]
  rw [Submodule.mem_comap, mulVecLin_apply, L.property]
  refine ⟨fun h w hw ↦ by simpa [← h_isometry 0 w] using h (D₁.i *ᵥ w) hw, fun h x hx ↦ ?_⟩
  -- A vector of `L` is orthogonal to `k`, so is `k a + i w`, and `i w` lies in `L`.
  have h_orth : D₁.kᴴ *ᵥ S.J *ᵥ x = 0 :=
    forall_colSpan_dot_eq_zero_iff.1 fun z hz ↦ (L.property x).1 hx z (hL hz)
  obtain ⟨a, w, rfl⟩ := exists_mulVec_add_mulVec_of_orthogonal D₁ x h_orth
  have hw : D₁.i *ᵥ w ∈ L.val := (add_mem_cancel_left (hL ⟨a, rfl⟩)).1 hx
  rw [h_isometry, h w hw]

/-- Let `D₁` be a Witt decomposition `S = (l E^r ⊕ k E^r) ⊥ S₁` with isotropic frame `D₁.k`. The
Lagrangians of `S₁` are in bijection with the Lagrangians of `S` that contain the columns of `D₁.k`.
The zero term of the image is the zero term in `S₁` composed with the zero term
`𝒮(Hom(S,T)) → 𝒮(Hom(S₁,T))` along the induced splitting `D₁.homSource T`. Here the zero term along
`L` sends `f` to the mean of `θ(ϱ z f)` over the maps `z` vanishing on `L`, adelic modulo
rational. -/
lemma exists_lagrangian_equiv_containing :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // colSpan D₁.k ≤ L},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  -- A Lagrangian `L₁` of `S₁` goes to the span of `k` and `i L₁`; a Lagrangian `L` that contains
  -- `k` goes back to its preimage under `i`.
  let up (L : Lagrangian S₁) : Lagrangian S := lagrangian (D₁.comp L.chosenSplitting)
  let down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : Lagrangian S₁ :=
    ⟨L.val.val.comap D₁.i.mulVecLin, mem_comap_iff_forall_dot_eq_zero D₁ L.property⟩
  have mem_up (L : Lagrangian S₁) (y : n → E) :
      y ∈ (up L).val ↔ ∃ a : r → E, ∃ w ∈ L.val, D₁.k *ᵥ a + D₁.i *ᵥ w = y := by
    conv_rhs => rw [← L.lagrangian_chosenSplitting]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ∘ .inl, _, ⟨x ∘ .inr, rfl⟩, by simp [Splitting.comp]⟩
    · rintro ⟨a, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a ⊕ᵥ b, by simp [Splitting.comp]⟩
  have le_up (L : Lagrangian S₁) : colSpan D₁.k ≤ up L :=
    fun _ ⟨a, ha⟩ ↦ (mem_up L _).2 ⟨a, 0, zero_mem _, by simpa using ha⟩
  have down_up (L : Lagrangian S₁) : down ⟨up L, le_up L⟩ = L :=
    (eq_of_le fun w hw ↦ (mem_up L (D₁.i *ᵥ w)).2 ⟨0, w, hw, by simp⟩).symm
  have up_down (L : {L : Lagrangian S // colSpan D₁.k ≤ L}) : up (down L) = L :=
    eq_of_le fun y hy ↦ by
      obtain ⟨a, w, hw, rfl⟩ := (mem_up (down L) y).1 hy
      exact add_mem (L.property ⟨a, rfl⟩) hw
  refine ⟨⟨fun L ↦ ⟨up L, le_up L⟩, down, down_up, fun L ↦ Subtype.ext (up_down L)⟩, fun L f ↦ ?_⟩
  -- The zero term of the composite splitting is taken in two stages.
  change (lagrangian (D₁.comp L.chosenSplitting)).zeroTerm T f = _
  rw [zeroTerm_lagrangian_eq_theta, zeroTerm_homSource_comp]
  simp [Lagrangian.zeroTerm, mixedValue]

/-- Let `P.levi (a, 1)` be the Levi element that acts on the frame `P.k` by `a`, and let `h` be in
the group of `T`. In the Schrödinger model of `P` the pair acts by
`f[x] ↦ χ (det a)⁻¹ √|det a| ^ rank T f[h⁻¹ x a]`, where `χ = AutChar.spaceChar 1 (rank T)` is
a unitary character of the ideles, `|·|` is `ideleAbs` and `h⁻¹.adeleMatrix` is the matrix of
`h⁻¹`. -/
lemma mixedValue_splitWeil_levi (a : GL p (𝔸 E)) (h : G E t) (x : Matrix m p (𝔸 E))
    (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (P.levi (a, 1), h) f) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) *
        mixedValue T P (h⁻¹.adeleMatrix * x * a.val) f := by
  -- The complement of `P` has rank zero, so `h` acts trivially on its function space.
  have h_trivial (φ : 𝒮 ((stdSpace E Empty).hom T)) :
      pairWeil (stdSpace E Empty) T 1 1 (1, h) φ = φ := by
    simp [pairWeil, eq_one (G.onHom _)]
  simp only [mixedValue, splitWeil, ContinuousLinearMap.comp_apply, homSlice_levi, h_trivial,
    show card n / 2 = card p by simp [P.card_eq], map_smul, smul_eq_mul]

/-- The group of `T` acts in the Schrödinger model by substitution:
`(splitWeil S T (1, h) f)[x] = f[h⁻¹ x]`, where `f[x] = mixedValue T P x f`. -/
lemma mixedValue_splitWeil (h : G E t) (x : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (1, h) f) = mixedValue T P (h⁻¹.adeleMatrix * x) f := by
  simpa [Prod.mk_one_one] using mixedValue_splitWeil_levi T P 1 h x f

end New.SiegelWeil

end Lagrangians

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`New.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `New.Core.numInfPlaces E` is the number of infinite places.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Core _root_.Real _root_.ContinuousLinearMap _root_.GRHReadable.New.G _root_.Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

/-- Let `P` be a complete splitting of `S` with isotropic frame `k`. If `g` acts on the frame by
`a`, that is `g k = k a`, then a left factor `g` multiplies the norm of the zero term along the
Lagrangian of `P` by `√|det a| ^ card m`, where `card m` is the rank of `T`. -/
lemma norm_zeroTerm_parabolic_mul {g : G E s} {a : GL p (𝔸 E)} (hk : P.ActsOnFrame g a.val)
    (g' : G E s) (f : 𝒮 (S.hom T)) :
    ‖P.lagrangian.zeroTerm T (splitWeil S T (g * g', 1) f)‖ =
      √(ideleAbs a.det) ^ card m * ‖P.lagrangian.zeroTerm T (splitWeil S T (g', 1) f)‖ := by
  -- The complement of `P` has rank zero, so the block of `g` on it is `1`. Hence `g` multiplies
  -- the zero term by `√|det a| ^ card m` and a character of norm one.
  have h_scale (φ : 𝒮 (S.hom T)) : (P.homSource T).zeroTerm (splitWeil S T (g, 1) φ) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) •
        (P.homSource T).zeroTerm φ := by
    rw [splitWeil, show card n / 2 = card p by simp [P.card_eq],
      P.homSource_zeroTerm_pairWeil T 1 1 g 1 a hk (Subsingleton.elim _ _)]
    simp [Prod.mk_one_one]
  rw [← Prod.mk_one_mul_mk_one, ← rep_apply_apply, zeroTerm_lagrangian_eq_theta,
    zeroTerm_lagrangian_eq_theta, h_scale]
  simp [Circle.norm_coe, abs_of_nonneg]

/-- Let `D` split `V` completely (`V₀` has rank zero). For every `g`, the slice `D.slice x` of
`ω(g) vac` is the vacuum of `V₀` times a nonzero constant `c`, the standard additive character at
`-xᴴ z x / 2` for a hermitian matrix `z`, and `‖vacuumFn (γᴴ x)‖ ^ 2` for an invertible matrix `γ`;
the last factor is a Gaussian times the indicator of a lattice. -/
lemma _root_.GRHReadable.New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty {n₀ : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
    (D : V.Splitting V₀ p) (g : G E s) :
    ∃ (c : ℂ) (z : Matrix p p (𝔸 E)) (γ : GL p (𝔸 E)),
      c ≠ 0 ∧
      zᴴ = z ∧
      ∀ x : p → 𝔸 E, D.slice x (V.ω g V.vacElem) =
        (c * stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x)) *
          ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  -- Write `g` as radical times Levi times adapted; the slices of the adapted vacuum are known, and
  -- the other two factors act on slices by a substitution and by the character.
  obtain ⟨c₀, b, γ, g₀, h, h_adapted : D.IsAdapted h 1,
      hg : g = D.radicalElement c₀ b * D.levi (γ, g₀) * h⟩ :=
    D.exists_eq_radicalElement_mul_levi_mul_isAdapted g
  obtain ⟨c, hc_ne, hc⟩ : ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω h V.vacElem) = (c * ‖vacuumFn x‖ ^ 2) • V₀.vacElem := by
    simpa using h_adapted.slice_omega_vacElem
  let z : Matrix p p (𝔸 E) := toAdele (2⁻¹ : E) • (b + bᴴ)
  have hz : zᴴ = z := by simp [z, add_comm]
  have h_sum : z + zᴴ = b + bᴴ := by
    rw [hz, ← add_smul, ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_smul]
  have h_centre : D.radicalElement c₀ b = D.radicalElement 0 z :=
    G.ext_adeleMatrix (by simp only [radicalElement, G.adeleMatrix_ofMatrix, h_sum,
      Subsingleton.elim c₀ 0])
  obtain rfl : g₀ = 1 := G.ext_adeleMatrix (Subsingleton.elim _ _)
  refine ⟨(chiAdelic γ.det)⁻¹ * c, z, γ,
    mul_ne_zero (inv_ne_zero (chiAdelic.toHomUnits γ.det).ne_zero) hc_ne, hz, fun x ↦ ?_⟩
  let ψx : ℂ := stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x))
  calc D.slice x (V.ω g V.vacElem)
      = D.slice x (V.ω (D.radicalElement 0 z) (V.ω (D.levi (γ, 1)) (V.ω h V.vacElem))) := by
        rw [hg, h_centre, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    _ = ψx • (chiAdelic γ.det)⁻¹ • D.slice (γ.valᴴ *ᵥ x) (V.ω h V.vacElem) := by
        rw [D.slice_omega_radicalElement_zero hz, D.slice_omega_levi, map_one,
          one_apply_eq_self]
    _ = ((chiAdelic γ.det)⁻¹ * c * ψx * ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
        rw [hc, smul_smul, smul_smul]
        ring_nf

end New.SiegelWeil

/-!
## Vanishing of functionals dominated by vacuum zero terms

At a split place `w` and for `φ` fixed by the projection on the vacua at `w`, the Hecke transfer
`New.SiegelWeil.hecke_transfer_of_equivariant` writes `g ↦ λ * ℓ (splitWeil S T (g, 1) φ)`, for a
scalar `λ`, in norm as a weighted sum of translates. The total weight is less than `‖λ‖`, the sum of
the norms of the zero terms of the vacuum is a supersolution, and the maximum principle
`New.SiegelWeil.maximum_principle` applies.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Formula.WeilRange
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel sets and the Siegel–Weil formula in Weil's range

This file develops reduction theory for a hermitian space `S` split into `p` hyperbolic planes
(`P : New.SiegelWeil.CompleteSplitting S p`). It proves the Siegel–Weil formula for a space `T` of
rank greater than `2 p`. Write `a_x` for the Levi element `P.levi (Core.dyadicDiag x, 1)`, where
`New.Core.dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
finite places. Write `n(ν)` for `P.radicalElement 0 ν`. Siegel sets give the bound in the cusp used
in the proof of the formula.

## Main definitions and results

* `New.SiegelWeil.exists_compact_parabolic_normal_form`: a normal form `δ⁻¹ g = n(ν) a_x⁻¹ κ`
  adapted to a given rational Lagrangian.
* `New.SiegelWeil.exists_siegel_set`: every adelic point is `γ a_x κ` with `γ` rational, `x ≥ 0`,
  `κ` in a compact set.
* `New.SiegelWeil.exists_summable_zeroTerm_bound`: in Weil's range the zero terms
  `New.SiegelWeil.Lagrangian.zeroTerm`, composed with the normalised torus action
  `New.SiegelWeil.normalisedTorus` (`splitWeil S T`, the Weil representation on `𝒮 (S.hom T)`, of
  `a_x` scaled by `2 ^ (-d * card m * ∑ i, x i)`, with `d` the number of infinite places), are
  bounded by one summable function of the Lagrangian.
* `New.SiegelWeil.siegel_weil`: the mean of theta over `[U(T)]` is the sum of the zero terms.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.CompleteSplitting`: The splittings S = lE^p ⊕ kE^p into two isotropic frames l and
  k, which pair to p hyperbolic planes; `P.k` is the isotropic frame k and `P.kAdelic` is x⁻¹k, the
  same frame in standard coordinates.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.
* `New.SiegelWeil.Lagrangian.zeroTerm`: The zero term along a Lagrangian L, which is the value at 0
  (`New.SiegelWeil.mixedValue`) in the Schrödinger model of a chosen complete splitting with
  kE^p = L.

## Relation to the literature

Siegel–Weil formula in the convergent range. Here a split space of rank 2p is paired
with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM field `E`
with `WeilData E` (so it contains the 5040th roots of unity and E/E⁺ is unramified at the finite
places), and the Eisenstein series is written as a sum over Lagrangians. Source: A. Weil, Sur la
formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5; the
method of proof follows Andrianov (1979), Harris (1981), and P. Garrett, The Siegel-Weil formula in
the convergent range (notes, 2005).

Reduction theory, namely the existence of Siegel sets. The compactness criterion of Mahler that it
uses is from `Lib.Adelic.Reduction.FiniteVolume`.
-/

/-! ## Siegel sets and uniform summability of the zero terms -/

section SiegelSets

namespace New.SiegelWeil

open _root_.ENNReal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Core _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Int _root_.Finset.Int _root_.GRHReadable.New.G _root_.Subsingleton _root_.Set.Subsingleton _root_.GRHReadable.New.SiegelWeil.Lagrangian
variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s}
  (T : Space E m t) (P : CompleteSplitting S p)

attribute [local simp] _root_.GRHReadable.New.SiegelWeil.radicalElement_eq_conj_levi
/-- Normal form for the complete splitting `P` of `S` into `p` hyperbolic planes, with isotropic
frame `k`. There is a compact set `Ω` such that for every adelic `g` and rational `γ` there
are a rational `δ`, integers `x`, a rational invertible `y` and a matrix `ν` with (a)
`δ⁻¹ g = n(ν) a_x⁻¹ κ` and `(ν, κ) ∈ Ω`, where `n(ν) = P.radicalElement 0 ν` is unipotent and
`a_x = P.levi (Core.dyadicDiag x, 1)` is the Levi element of the diagonal matrix with entries
`2 ^ x i` at the infinite places, and (b) `δ⁻¹ γ` acting on the isotropic frame `k` by
`k ↦ k y` (`P.ActsOnFrame`); so `δ k` and `γ k` span the same Lagrangian. -/
lemma exists_compact_parabolic_normal_form :
    ∃ Ω : Set (Matrix p p (𝔸 E) × G E s),
      IsCompact Ω ∧
      ∀ (g : G E s) (γ : U S.J), ∃ (δ : U S.J) (x : p → ℤ), ∃ y : GL p E, ∃ ν : Matrix p p (𝔸 E),
        -- (a)
        (ν, P.levi (dyadicDiag x, 1) * (P.radicalElement 0 ν)⁻¹ * S.ratEmbed δ⁻¹ * g) ∈ Ω ∧
        -- (b)
        P.ActsOnFrame (S.ratEmbed (δ⁻¹ * γ)) (y.map toAdele).val := by
  -- Write `γ⁻¹ g κ = n(z) m(a)` by Iwasawa. Reduction theory gives a rational basis `y` with
  -- `a⁻¹ y (dyadicDiag x)⁻¹` in a compact set, and a rational `r` moves the conjugate of `z` into a
  -- compact set. With `δ = n(r) m(y⁻¹)`, the rational point that is asked for is `γ δ⁻¹`.
  obtain ⟨N, hN, hN_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  obtain ⟨M, _, hM, h_bases⟩ := exists_isCompact_profileBases E p
  have h_levi : Continuous fun a : GL p (𝔸 E) ↦ P.levi (a, 1) := by
    simp [↓continuous_iff, Splitting.levi, -coe_units_inv]
    fun_prop
  -- The compact set is `N ×ˢ (K * levi '' M)⁻¹` with `K` the maximal compact subgroup.
  open _root_.Pointwise in
    let Ω : Set (Matrix p p (𝔸 E) × G E s) :=
      N ×ˢ ((maxCompact E s : Set (G E s)) * (fun a : GL p (𝔸 E) ↦ P.levi (a, 1)) '' M)⁻¹
    refine ⟨Ω, hN.prod (isCompact_maxCompact.mul (hM.image h_levi)).inv, fun g γ ↦ ?_⟩
  obtain ⟨κ, hκ, a, -, -, c, z, u, h_iwa⟩ := P.iwasawa ((S.ratEmbed γ)⁻¹ * g) (wt := 0)
  -- The complement of the splitting is zero-dimensional.
  obtain rfl : c = 0 := eq_zero c
  obtain rfl : u = 1 := eq_one u
  obtain ⟨x, y, hy, -⟩ := h_bases a
  obtain ⟨r, hr, hr_mem⟩ := hN_cover ((y⁻¹.map toAdele).val * z * (y⁻¹.map toAdele).valᴴ)
  obtain ⟨δ, hδ⟩ := mul_mem (P.radicalElement_mem_Gamma 0 hr) (P.levi_mem_Gamma y⁻¹ (one_mem _))
  let ν : Matrix p p (𝔸 E) := r + (y⁻¹.map toAdele).val * z * (y⁻¹.map toAdele).valᴴ
  refine ⟨γ * δ⁻¹, x, y⁻¹, ν, ⟨hr_mem, κ, hκ, _, mem_image_of_mem _ hy, ?_⟩, ?_⟩
  · -- The unipotent parts cancel, and the Levi parts multiply.
    have h_eq : (S.ratEmbed γ)⁻¹ * g = P.radicalElement 0 z * P.levi (a, 1) * κ⁻¹ :=
      eq_mul_inv_of_mul_eq h_iwa
    simp [ν, hδ, h_eq, ← inl_apply, mul_assoc, ↓ ← radicalElement_zero_mul, -coe_units_inv]
  · -- Here `(γ δ⁻¹)⁻¹ γ = δ = n(r) m(y⁻¹)`, which acts on the frame by `y⁻¹`.
    simp [hδ, ← (adeleMatrix _).mul_assoc, Matrix.mul_assoc, actsOnFrame_levi,
      actsOnFrame_radicalElement]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Siegel sets for a hermitian space `S` with complete splitting `P`: there is a compact `Ω` such
that every adelic point `g` of the unitary group is a rational point (embedded by `S.ratEmbed`)
times the Levi element of `dyadicDiag x`, the diagonal matrix with entries `2 ^ x i` at infinity and
`1` at the finite places, `x i ≥ 0`, times an element of `Ω`. -/
lemma exists_siegel_set :
    ∃ Ω : Set (G E s), IsCompact Ω ∧ ∀ g : G E s, ∃ (γ : U S.J) (x : p → ℕ), ∃ κ ∈ Ω,
      g = S.ratEmbed γ * P.levi (dyadicDiag fun i : p ↦ x i, 1) * κ := by
  -- By Mahler's criterion there are a rational basis `W` and a set `I` of columns such that, for
  -- `D = projectionOff E I`, `(S.x g)⁻¹ W D` lies in a compact set and the Gram matrix of `W D`
  -- in a finite set `F`. An isotropic frame `r` fixed for each `I` and each member of `F` gives a
  -- rational Lagrangian with a basis bounded at `g`; in the normal form
  -- `exists_compact_parabolic_normal_form` this bounds the torus exponents on one side.
  obtain ⟨Ω, hΩ, normal⟩ := exists_compact_parabolic_normal_form P
  obtain ⟨F, C, Cf, hF, hC, -, mahler⟩ :=
    exists_isBoundedDualBasis ((toFinite {stdForm E s}).preimage
      Units.val_injective.injOn).isCompact
  -- For each `I` and `A`, fix once and for all an `R` with `projectionOff E I * R` left invertible
  -- and `Rᴴ A R = 0`, if there is one (`hr` has its existence as a hypothesis).
  choose! r hr using fun (I : Finset n) (A : Matrix n n E)
    (h : ∃ R : Matrix n p E, HasLeftInv (projectionOff E I * R) ∧ Rᴴ * A * R = 0) ↦ h
  let entries (i : p) : Set (𝔸 E) := ⋃ G ∈ F, ⋃ (I : Finset n), ⋃ (j : p),
    (fun q : (Matrix p p (𝔸 E) × _) × Matrix n n (𝔸 E) ↦
      (P.kCoord * q.1.2.adeleMatrix * q.2 * (r I G).map toAdele) i j) '' (Ω ×ˢ C)
  -- A rational `a` with `2 ^ (-e) * a` in the compact set `entries i` and `e < c i` is zero.
  have h_compact (i : p) : IsCompact (entries i) :=
    hF.isCompact_biUnion fun G _ ↦ isCompact_iUnion fun I ↦ isCompact_iUnion fun j ↦
      (hΩ.prod hC).image_of_continuous _
  have h_threshold : ∀ i : p, ∃ c : ℤ, ∀ e < c, ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * a ∈ entries i → a = 0 := fun i ↦
    exists_eq_zero_of_zpow_mul_mem (h_compact i)
  choose c hc using h_threshold
  refine ⟨_, ((isCompact_closedBall_prod_integral (E := E)).matrix.prod hΩ).image_of_continuous
    fun (a, b, κ) ↦ P.radicalElement 0 (a * b * aᴴ) * ((P.levi (dyadicDiag (-c), 1))⁻¹ * κ),
    fun g ↦ ?_⟩
  obtain ⟨Y, I, hY⟩ := mahler S.isUnit_J.unit _ (S.move g).gram_point
  let W : GL n E := formDual S.isUnit_J.unit Y
  let D : Matrix n n E := projectionOff E I
  have mem_F : (W.val * D)ᴴ * S.J * (W.val * D) ∈ F := hY.gram_mem
  have mem_C : (S.move g).x⁻¹.val * (W.val * D).map toAdele ∈ C := hY.frame_mem
  -- The columns `Y i` with `i ∈ I` span an isotropic subspace, so are orthogonal to a Lagrangian
  -- `γ k`, which is then fixed by `W D W⁻¹`.
  let A : Matrix n I E := Y.val.submatrix id ((↑) : I → n)
  have hA_inv : HasLeftInv A :=
    ⟨_, (congrArg (submatrix · _ _) Y.inv_val).trans (submatrix_one _ (by simp))⟩
  have hA_isotropic : Aᴴ * S.J * A = 0 := funext₂ fun i j ↦ hY.isotropic i i.2 j j.2
  obtain ⟨γ, hγ⟩ := exists_isometry_orthogonal P hA_inv hA_isotropic
  let γk : Matrix n p E := γ.val.val * P.k
  have fix : W.val * (D * (⅟W.val * γk)) = γk := by
    suffices h : D * (⅟W.val * γk) = ⅟W.val * γk by rw [h, Matrix.mul_invOf_cancel_left]
    ext i j
    simp only [D, projectionOff, diagonal_mul, ite_mul, zero_mul, one_mul, ite_eq_right_iff]
    exact fun hi ↦ (congrFun₂ hγ ⟨i, hi⟩ j).symm
  -- So `W⁻¹ γ k` has the property asked of `r`; hence so does the value `R` of `r`, and by Witt's
  -- theorem `W D R = a k` for a rational isometry `a`.
  have left_inv : HasLeftInv (D * (⅟W.val * γk)) :=
    ⟨(γ.val.val * P.l)ᴴ * S.J * W.val, by
      rw [Matrix.mul_assoc, fix, U.gram_invariant, P.gram_lk]⟩
  have isotropic : γkᴴ * S.J * γk = 0 := by rw [U.gram_invariant, P.gram_kk]
  rw [← fix, ← W.val.mul_assoc, gram_mul] at isotropic
  obtain ⟨⟨L, hL⟩, R_iso⟩ := hr I _ ⟨_, left_inv, isotropic⟩
  let R : Matrix n p E := r I ((W.val * D)ᴴ * S.J * (W.val * D))
  have frame_left_inv : L * W.val⁻¹ * (W.val * D * R) = 1 := by
    simpa [R, D, Matrix.mul_assoc] using hL
  have frame_gram : P.kᴴ * S.J * P.k = (W.val * D * R)ᴴ * S.J * (W.val * D * R) :=
    P.gram_kk.trans ((gram_mul ..).trans R_iso).symm
  obtain ⟨a, ha⟩ := S.witt ⟨_, P.gram_lk⟩ ⟨L * W.val⁻¹, frame_left_inv⟩ frame_gram
  obtain ⟨δ, x, y, ν, hκ, hy⟩ :
      ∃ (δ : U S.J) (x : p → ℤ) (y : GL p E) (ν : Matrix p p (𝔸 E)),
        (ν, P.levi (dyadicDiag x, 1) * (P.radicalElement 0 ν)⁻¹ * S.ratEmbed δ⁻¹ * g) ∈ Ω ∧
          P.ActsOnFrame (S.ratEmbed (δ⁻¹ * a)) (y.map toAdele).val :=
    normal g a
  -- In standard coordinates `δ⁻¹` carries the frame `W D R = a k` to `k y`.
  have h_act : (S.ratEmbed δ)⁻¹.adeleMatrix * (S.x⁻¹.val * (W.val * D * R).map toAdele) =
      P.kAdelic * y.val.map toAdele := by
    simpa [← ha, kAdelic, adeleMatrix_ratEmbed, Matrix.map_mul, map_inv, Matrix.mul_assoc] using hy
  -- The entries `2 ^ x i * y i j` lie in the compact set that defines `c i`, and row `i` of `y` is
  -- not zero; hence `x i ≤ -c i`.
  have x_le (i : p) : x i ≤ -c i := by
    refine le_neg.1 (not_lt.1 fun hi ↦ y.det_ne_zero (det_eq_zero_of_row_eq_zero i fun j ↦ ?_))
    -- It suffices that `2 ^ x i * y i j` is an entry of a product that defines `entries i`.
    refine hc i (-x i) hi
      (mem_biUnion mem_F (mem_iUnion₂.2 ⟨I, j, (_, _), ⟨hκ, mem_C⟩, ?_⟩))
    simp [R, move, adeleMatrix.eq_1 g, radicalElement_inv, mul_assoc, Matrix.mul_assoc, dyadicDiag,
      ↓ ← Matrix.map_mul, -coe_units_inv] at h_act ⊢
    rw [h_act]
    simp [← Matrix.mul_assoc, actsOnFrame_radicalElement, actsOnFrame_levi]
  -- With `x i + t i = -c i`, the torus part of `g` is `dyadicDiag t` up to the fixed factor
  -- `(dyadicDiag (-c))⁻¹`.
  choose t ht using fun i : p ↦ le.dest (x_le i)
  refine ⟨δ, t, _, ⟨(_, _), ⟨dyadicDiag_inv_mem t, hκ⟩, rfl⟩, ?_⟩
  simp [← inl_apply, ← ht, dyadicDiag, mul_assoc, _root_.zpow_add, ↓ ← Pi.mul_def,
    -coe_units_inv]

end New.SiegelWeil

end SiegelSets

/-!
## The Siegel–Weil formula in Weil's range

`New.SiegelWeil.normalisedTorus T P x`, for `x : p → ℕ`, is the normalised action of the torus
element `diag (2 ^ x i)` (at the infinite places) of the Levi subgroup of `P`. Let `ℓ` be the
difference of the two sides of `New.SiegelWeil.siegel_weil`. Splitting off one isotropic line and
using induction on the rank of `S`, `ℓ ∘ normalisedTorus T P x` tends to `0` as any `x ι → ∞`.
Siegel sets turn this into a bound in the cusp, from which
`New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` gives `ℓ = 0`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.OneVector.SiegelClassSum
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.SiegelWeil.CompleteSplitting end GRHReadable.New.SiegelWeil.CompleteSplitting
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses

This file derives Siegel's formula for representation numbers from the Siegel–Weil formula
`New.SiegelWeil.siegel_weil`. It applies that formula to the hyperbolic plane and to the positive
definite space `stdSpace E κ` with form x*x, of rank at least 3. Laplace's integral for 1/Γ supplies
the archimedean factor.

## Main definitions and results

* `New.SiegelWeil.siegel_weil_one_vector`: the mean of `∑_ξ Ψ(h⁻¹ ξ)` is `Ψ(0)` plus the sum over
  β in E⁺ of the integrals `∫ Ψ(x) ψ(β x* x / 2) dx`.
* `New.SiegelWeil.siegel_weil_fourierCoeff`: the part of this formula that counts the vectors of
  one norm α ≠ 0, detected by a phase.
* `New.normDensity`: the density at α of a function Φ₀ of finite adelic vectors, a Fourier integral
  over the self-adjoint finite adeles.
* `New.classSum_eq_mul_normDensity`: for totally positive α, the class sum (`New.classSum`) of the
  numbers of representations of α by x*x, weighted by Φ₀, is the class sum of 1 times |D_E|^(1/4),
  the factors at the infinite places and the density of Φ₀ at α.
* One step of the mass formula, with an error term: `New.abs_log_mass_ratio_sub_le` estimates the
  ratio of the masses `New.mass E (j + 1)` and `New.mass E j` of the genera of standard lattices. It
  applies Siegel's formula `New.classSum_eq_mul_normDensity` to the vectors of norm `1` in the
  standard lattice, whose class sum is `New.mass E j` by `New.classSum_card_norm_one_eq_mass`, and
  bounds the density by a Gauss sum estimate.

Notions from other files:
* `New.SiegelWeil.mixedValue`: the slice f[x], the value of a test function f at a point x in the
  Schrödinger model. The function x ↦ f[x] is called the Schrödinger function of f.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the functional ev_L attached to a Lagrangian L, the value
  at 0 in a Schrödinger model along L.
* `New.classSum`: the sum of a function over the classes of a level, weighted by 1/#Aut.
* `New.mass`: the mass of the genus of O_E^l, the sum of 1/#Aut over its classes.

## Relation to the literature

Known result: Siegel's formula for representing a number by a hermitian form. Here it is stated for
the representations of a totally positive number by a sum of at least three norms over a CM field
with enough roots of unity, a splitting character and a self-dual lattice, at any level and for any
nonnegative invariant test function. The singular series is left as one adelic Fourier integral, and
the formula is read off from the Siegel–Weil formula. The local densities are not evaluated: for the
standard lattice the integral is estimated by Gauss sums and a zeta value. Source: A. Weil, Acta
Math. 113 (1965), Thm 5 for one vector; classically, C. L. Siegel, Ann. of Math. 36 (1935), and
H. Braun, Zur Theorie der hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

Known result: Mass formula for unimodular hermitian lattices, as the ratio of consecutive masses.
Only this ratio in large rank is obtained, up to an explicit error that depends on the field only
through its degree, for CM fields with enough roots of unity (so unramified over the real subfield),
a splitting character and a self-dual rank-one lattice. It is derived from Siegel's formula for
vectors of norm one and a Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass
formula of Shimura, Duke Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms
with small class number (2016), 4.2.7, 4.2.9.
-/

section OneVector

open _root_.NumberField _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Int _root_.Finset.Int _root_.GRHReadable.AddChar _root_.AddChar _root_.GaussianFourier _root_.FractionalIdeal _root_.GRHReadable.New.SiegelWeil.CompleteSplitting _root_.GRHReadable.New.Space.Splitting _root_.Prod _root_.Fintype _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.FourierTransform

/-! ### The Siegel–Weil formula for the hyperbolic plane -/

/-- The splitting of the hyperbolic plane with basis `l`, `k` in which the first frame is
`l + j⁻¹ a k`, which spans an isotropic line for `a` in `E⁺`, and the second is `k`. The complement
of the two frames is `stdSpace E Empty`, of rank 0, so its embedding `i` is `0`. Here `j` is the
purely imaginary element of the Weil data. -/
noncomputable def New.SiegelWeil.shearSplitting {E : Type} [Field E] [CMType E] [WeilData E]
    (a : maximalRealSubfield E) : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit where
  k := (hyperbolicSplitting E Unit).l + (j⁻¹ * a : E) • (hyperbolicSplitting E Unit).k
  l := (hyperbolicSplitting E Unit).k
  i := 0
  gram_kk := by
    simp [mem_maximalRealSubfield_iff_star_eq.1, hyperbolicSplitting,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.add_mul, fromCols_mul_fromBlocks,
      Matrix.mul_add, fromCols_mul_fromRows]
  gram_ll := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  gram_lk := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, Matrix.mul_add, fromCols_mul_fromRows]
  gram_ii := by simp [← ext_iff]
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp

/-- A Lagrangian of the hyperbolic plane, that is, an isotropic line, that is none of the lines of
the `l + j⁻¹ a k` with `a ∈ E⁺` (the first frames of the `shearSplitting a`) is the line of `k`. -/
lemma New.SiegelWeil.eq_lagrangian_of_notMem_range_shear {E : Type} [Field E] [CMType E]
    [WeilData E] {L : Lagrangian (hyperbolicSpace E Unit)}
    (hL : L ∉ Set.range (lagrangian ∘ shearSplitting)) :
    L = lagrangian (hyperbolicSplitting E Unit) := by
  refine eq_of_le fun y hy ↦ ?_
  suffices hy0 : y (Sum.inl ()) = 0 by
    refine ⟨y ∘ Sum.inr, funext fun i ↦ ?_⟩
    cases i <;> simp [hy0, hyperbolicSplitting]
  -- Otherwise `L` is the line of `y`, and isotropy of `y` says that `j` times its slope is real.
  by_contra hy0
  apply hL
  have h_real : j * y (Sum.inr ()) / y (Sum.inl ()) ∈ maximalRealSubfield E :=
    mem_maximalRealSubfield_iff_star_eq.mpr <| by simpa [mulVec, hy0, dotProduct, field,
      add_eq_zero_iff_neg_eq, j_ne_zero, mul_add, sum_add_distrib] using (L.prop y).mp hy y hy
  refine ⟨⟨_, h_real⟩, eq_of_le fun w hw ↦ ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Unit → E, (shearSplitting ⟨_, h_real⟩).k.mulVecLin t = w := hw
  have h_smul : w = (t () / y (Sum.inl ())) • y := by
    have hj : (j : E) ≠ 0 := j_ne_zero
    simp [← ht, shearSplitting, field, hyperbolicSplitting, funext_iff]
  rw [h_smul]
  exact L.val.smul_mem _ hy

/-! ### The vectors of one norm, detected by a phase -/

/-! ### The factors at the infinite places and the class sum -/

/-- For every Schwartz–Bruhat function `Φ₀` on the finite vectors there is a test function `f` on
`Hom` from the hyperbolic plane to `stdSpace E κ` (the space with form x*x) with the following
property. Its value `mixedValue` at the column `x`, in the Schrödinger model attached to
`hyperbolicSplitting` (the splitting with `l` the first and `k` the second basis vector), is
`exp (-∑ᵥ (x*x)ᵥ) Φ₀(x_f)`. This is a Gaussian at infinity times `Φ₀` at the finite places. -/
lemma New.SiegelWeil.exists_mixedValue_eq_gaussian_mul {E κ : Type} [Field E] [CMType E]
    [WeilData E]
    [Fintype κ] [DecidableEq κ] {Φ₀ : (κ → 𝔸f E) → ℂ} (hΦ₀ : IsSchwartzBruhat Set.univ Φ₀) :
    ∃ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)), ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f =
        cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) * Φ₀ fun i : κ ↦ (x i).2 := by
  classical
  let γ (x : κ → 𝔸 E) : ℂ := cexp (-∑ v, ((star x ⬝ᵥ x).1 v).re)
  -- `S`: the functions `φ` of finite vectors such that `γ φ` is the model of some datum.
  let S : Submodule ℂ ((κ → 𝔸f E) → ℂ) :=
    .comap (.pi fun x ↦ γ (xᵀ ()) • .proj fun i ↦ (x i ()).2)
      (LinearMap.pi fun x ↦
        (mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) x).toLinearMap).range
  -- `Φ₀` is a combination of cosets, so it is enough to treat these.
  suffices coset_mem : ∀ (u : (𝔸f E)ˣ) (z : κ → 𝔸f E), cosetIndicator Set.univ u z ∈ S by
    obtain ⟨f, hf⟩ : Φ₀ ∈ S :=
      hΦ₀.mem_of_cosets S fun _ _ ↦ ⟨⊤, by simp, fun u z _ _ ↦ coset_mem u z⟩
    exact ⟨f, fun x ↦ congrFun hf (replicateCol _ x)⟩
  intro u z
  -- A coset comes from a translate of `ω g vacElem` with `g` adapted to `star t` for a scalar `t`,
  -- which is `u⁻¹` up to `WeilData.α` at the finite places and scales the vacuum to `γ` at
  -- infinity.
  obtain ⟨t, ht⟩ : IsUnit ((fun w ↦ √(2 * π * (Φ w j).im)⁻¹, (WeilData.α * u⁻¹).1) : 𝔸 E) := by
    simp [Prod.isUnit_iff, Pi.isUnit_iff, ne_of_gt, im_pos, pi_pos]
  let D := (hyperbolicSplitting E Unit).homSource (stdSpace E κ)
  obtain ⟨g, hg, -⟩ := D.exists_isAdapted_and_frame_eq (star t • 1)
  let V := (hyperbolicSpace E Unit).hom (stdSpace E κ)
  obtain ⟨c, hc, h_vac⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ x : κ × Unit → 𝔸 E,
    Splitting.slice x (V.ω g V.vacElem) =
      (c * (‖vacuumFn ((star t • 1)ᴴ *ᵥ x)‖ : ℂ) ^ 2) •
        ((stdSpace E Empty).hom (stdSpace E κ)).vacElem :=
    hg.slice_omega_vacElem
  refine ⟨c⁻¹ • ϱ _ (D.lAdelic *ᵥ fun i ↦ (0, -z i.1)) (ω _ g (vacElem _)), funext fun x ↦ ?_⟩
  -- The source term is the mixed term at `x` read as a vector, which `h_vac` evaluates.
  have h_source : (hyperbolicSplitting E Unit).homSlice (stdSpace E κ) x =
      D.slice (matrixToVec x) := by
    simpa using (hyperbolicSplitting E Unit).homSlice_eq_slice (stdSpace E κ) x
  suffices h_norm : (‖vacuumFn (t • (matrixToVec x + fun i ↦ (0, -z i.1)))‖ : ℂ) ^ 2 *
        ((stdSpace E Empty).hom (stdSpace E κ)).vacElem 0 =
      γ (xᵀ ()) * cosetIndicator Set.univ u z fun i ↦ (x i ()).2 by
    simpa [h_source, D, V, h_vac, mixedValue, smul_mulVec, hc, mul_assoc] using h_norm
  -- The vacuum is the indicator of `Ô` at the finite places and a Gaussian at infinity.
  simp [ht, vacElem_apply_eq_prod_lineTheta, γ, vacuumFn, mem_integralBox, matrixToVec,
    apply_ite norm,
    mul_assoc, sub_eq_add_neg, mul_pow, ne_of_gt, ← ofReal_pow, ← Real.exp_nat_mul, dotProduct,
    sum_comm (γ := κ), sum_prod_type, Unique.forall_iff, Units.smul_def, im_pos, le_of_lt, pi_pos,
    Complex.exp_neg, mul_add, mul_sum, norm_exp, Circle.norm_coe, funext_iff, fst_sum,
    conj_mul']
  split_ifs
  · simp [univ_eq_empty]
  · simp

end OneVector

/-! ## Estimate for the ratio of consecutive masses -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FiniteTateIntegral
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-- For a set `S` of finite places of `E`, with residue cardinalities `q_w`, and a character `ν` of
`[U(1)]`, the product `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ z ≤ e} |L^S(z, ν)| ^ 2`, where
`L^S(z, ν) = ν.L S z` is the Euler product of the base change of `ν` outside `S ∪ S̄`. -/
def lValueProd (S : Set (FinPlace E)) (ν : AutChar E) (e : ℕ) : ℝ :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ Finset.Icc 1 e, ‖ν.L S z‖ ^ 2

/-! ### Tate's integral at the finite places -/

/-! ### Unfolding over the idele classes -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.CompactLift.ThetaKernelDefs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.G _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

variable [IsLevel K]

attribute [local simp] _root_.GRHReadable.New.Kernel.omega_omega
/-- The theta lift with datum Φ. An algebraic form φ of weight (κ, e) goes to the algebraic form
h ↦ ∫ jetMap(ω(g,h)Φ)(φ(g)) dg of weight (κ, ea). The integral is over Γ\G_f, Γ the rational
points, for the Haar measure with vol K = 1 (`New.classIntegral`). -/
def Kernel.lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  refine LinearMap.mk₂ ℂ
    (fun Φ φ ↦
      ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦ k.jetMap (k.ω (g, h) Φ) (φ.1 g), ?_,
        fun γ h ↦ ?_⟩)
    (fun Φ Φ' φ ↦ ?_) (fun c Φ φ ↦ ?_) (fun Φ φ φ' ↦ ?_) fun c Φ φ ↦ ?_
  · -- Smoothness: the lift is fixed by the open subgroup of the `a` with `(1, a)` fixing `Φ`.
    refine (comap (.inr _ _) (rightStabilizer fun g ↦ k.ω g Φ)).isOpen_mono (fun a ha h ↦ ?_)
      ((k.isOpen_stabilizer Φ).preimage (.prodMk_right 1))
    simp [← (ha ⟨·, h⟩)]
  · -- Equivariance: the action of `γ` commutes with the integral, and `equivariant` at `(1, γ)`
    -- moves it into `k.ω`.
    exact classIntegral_map_mul_right (weightRep κ ea _ γ).toAddMonoidHom 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp [← k.equivariant 1])
  -- Bilinearity: the integral is additive and commutes with scalars.
  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)
  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)

/-- Equivariance of the theta lift: the lift with datum ω(a,b)Φ of the right translate of φ by a
is the right translate by b of the lift of φ with datum Φ. -/
lemma Kernel.lift_equivariant (a : Gf E n) (b : Gf E n') (Φ : S) (φ : AlgForm n κ e) :
    k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) = algFormRep κ ea b (k.lift Φ φ) := by
  -- The integral over `g` is invariant under the right translation `g ↦ g * a`.
  ext h : 2
  have h_shift (g : Gf E n) : k.jetMap (k.ω (g, h) (k.ω (a, b) Φ))
      ((algFormRep κ e a φ).val g) = k.jetMap (k.ω (g * a, h * b) Φ) (φ.val (g * a)) := by simp
  exact classIntegral_map_mul_right (.id _) a (k.integrand_mem_smoothInvariants Φ φ (h * b)) h_shift

/-- Assume `IsLiftWeight n n' κ eb e`, i.e. the weight `(κ, e)` of rank `n` goes up to rank `n'`
along `eb`. Then applying a ring homomorphism `φ` to an entry of the Schur jet matrix of a power
series `F` gives the same entry of the Schur jet matrix of the power series obtained by applying `φ`
to the coefficients of `F`. -/
lemma map_schurJet (hκ : IsLiftWeight n n' κ eb e) {R S : Type} [CommRing R] [CommRing S]
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) (φ : R →+* S)
    (F : MvPowerSeries (InfinitePlace E × n' × n) R) :
    φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i := by
  simp [schurJet, map_jet, map_schur hκ.1]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.GaloisLaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semilinear maps intertwining the Weil action up to σΔ/Δ

This file gives an abstract form of the Galois law for the Weil representation. A map `L` on the
data `𝒮 V` that is semilinear along `σ : ℂ →+* ℂ` may keep the finite part and turn the finite
Heisenberg translation by `x` into that by `b x`, where `σ` takes `ψ z` to `ψ (b b̄ z)` for the
additive character `ψ = New.stdLattice.selfDualAddChar E` of the finite adeles. Such a map also
intertwines the Weil action, on the finite part and for finite points, up to the factor σ(Δ_f)/Δ_f,
with Δ_f the finite multiplier `New.finMultiplier`. Writing `b = u a` with `u` unitary and `a` a
unit of `Ô`, the laws are first proved for `ω(u)⁻¹ L`, which scales translations by `a`. Finite
vectors are read through `finVec x = (0, α x)`, with `α` the idele of the Weil data.

## Main definitions and results

* `New.Space.ScalesTranslations`: the property of a `σ`-semilinear map to keep the finite part and
  to turn the finite translation by `x` into that by `b x`, while `σ` takes `selfDualAddChar E z` to
  `selfDualAddChar E (b b̄ z)`; `New.Space.ScalesTranslations.map_omega` is its law for `ω`, and
  `New.Space.ScalesTranslations.exists_map_schrodingerOp` its law for the vacuum and for the vectors
  `V.schrodingerOp R Ψ V.vacElem` with `Ψ` Schwartz–Bruhat at a set `R` of finite places.
* `New.multiplierRatio`: The factor `σ (Δ g) / Δ g`, for the multiplier `Δ = New.finMultiplier` of a
  finite unitary point `g`.

Notions from other files:
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.
* `New.scalarFin` (`Lib.Weil.DualPair.FiniteAction`): the scalar matrices, as a homomorphism from
  the finite adeles of norm one to `Gf E n`.

## Relation to the literature

Known result: Galois action on CM theta functions and on the finite Weil representation. Here it is
stated for semilinear maps on the finite part of the data that scale the Heisenberg translations,
with an explicit factor; such a map is built from Taylor series of theta functions in
`New.UpperBound.Kernels.JetConjugatesAndBounds`. Source: G. Shimura, Theta functions with complex
multiplication, Duke Math. J. 43 (1976) 673-696; for the rationality of the Weil representation, J.
Trias, On the rationality of the Weil representation and the local theta correspondence, arXiv
2601.16141.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.Submodule _root_.Unitary _root_.Complex _root_.GRHReadable.New.Space

unseal finitePart

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} (σ : ℂ →+* ℂ) (g : Gf E n)

/-! ### The factor σΔ/Δ -/

/-- Let E be a CM field with Weil data, σ a ring endomorphism of ℂ, and g a point of the finite
adelic unitary group `Gf E n`. Then the square of `multiplierRatio σ g` = σ(Δ g)/Δ g, where
Δ = `New.finMultiplier` is the multiplier of g, equals υ(det g)/σ(υ(det g)). Here `detFin 1 g` is
the determinant of g as a norm-one adele (that of (1, g) in G, all signs being 1), and
υ = `upsilonU1` is the splitting character of the Weil data restricted to norm-one ideles. -/
lemma multiplierRatio_sq :
    multiplierRatio σ g ^ 2 = upsilonU1.val (detFin 1 g) / σ (upsilonU1.val (detFin 1 g)) := by
  -- `conj (Δ g) / Δ g` is `υ (det g)`, and `σ` fixes `Δ g * conj (Δ g)`.
  have h_det : Unitary.toUnits (detFin 1 g) = finIdeleIncl g.val.det := by
    refine Units.ext (Prod.ext ?_ (G.det_snd (1, g)))
    exact (det_fst (1, g)).trans (funext fun w ↦ by simp)
  have h_ratio : conj (finMultiplier g) = upsilonU1.val (detFin 1 g) * finMultiplier g := by
    rw [upsilonU1_apply, h_det, upsilon_mul_finMultiplier]
  have h_norm : σ (finMultiplier g) ^ 2 * σ (upsilonU1.val (detFin 1 g)) =
      upsilonU1.val (detFin 1 g) * finMultiplier g ^ 2 := by
    have h_fixed := map_finMultiplier_mul_conj σ g
    rw [h_ratio, map_mul] at h_fixed
    linear_combination h_fixed
  rwa [multiplierRatio, div_pow, div_eq_div_iff (pow_ne_zero 2 (finMultiplier_ne_zero g)) (by simp)]

/-- As `σ` fixes the natural number `‖Δ g‖ ^ 2`, it takes `Δ g / ‖Δ g‖ ^ 2`, the constant in the
expansion of `ω(g) vacElem` into translates, to `σ (Δ g) / Δ g` (`multiplierRatio`) times itself.
Here `Δ = finMultiplier` is the multiplier of the Weil action at finite points. -/
lemma map_finMultiplier_div_norm_sq :
    σ (finMultiplier g / ‖finMultiplier g‖ ^ 2) =
      multiplierRatio σ g * (finMultiplier g / ‖finMultiplier g‖ ^ 2) := by
  have h_index : σ ((‖finMultiplier g‖ : ℂ) ^ 2) = (‖finMultiplier g‖ : ℂ) ^ 2 := by
    rw [← ofReal_pow, norm_finMultiplier_sq, ofReal_natCast, map_natCast]
  rw [map_div₀, h_index, multiplierRatio, div_mul_div_cancel₀ (finMultiplier_ne_zero g)]

/-! ### The scale is a unitary adele times a unit -/

variable {σ}

/-! ### Maps that scale finite translations -/

omit [WeilData E] in
lemma scalarFin_mulVec (u : unitary (𝔸f E)) (x : n → 𝔸f E) :
    (scalarFin n u).val.val *ᵥ x = u.val • x := by
  simp [scalarFin]

namespace Space.ScalesTranslations

variable {V : Space E n s} {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V} {f : 𝒮 V}

/-- Suppose the `σ`-semilinear map `L` on 𝒮(V) scales finite translations by `b`: it keeps the
finite part (the span of the translates of the vacuum under the finite Heisenberg operators), turns
the translation by `x` into that by `b x` there, and `σ` acts on `selfDualAddChar` as multiplication
by `b b̄` does. Then for `f` in the finite part, `L (finHeisenbergOp x f) = finHeisenbergOp (b x) (L
f)`, because `σ` takes the phase `semichar x` to `semichar (b x)`. Here `finHeisenbergOp x` is
`semichar x • ϱ (finVec x)`, with the phase `semichar x` = ψ(c₀ x*x / 2), c₀ = `traceOneAdele`. -/
lemma map_finHeisenbergOp (hL : V.ScalesTranslations σ b L) (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.finHeisenbergOp x f) = V.finHeisenbergOp (b • x) (L f) := by
  have h_phase : σ (semichar x) = semichar (b • x) := by
    simp only [semichar, hL.map_selfDualAddChar, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  simp only [finHeisenbergOp, _root_.smul_apply, map_smulₛₗ, h_phase, hL.map_rho hf]

/-- Let `L` be a `σ`-semilinear map on `𝒮 V` that scales finite translations by `u a`, where `a` is
a finite adele and `u` a finite adele of norm one. This means L keeps the finite part spanned by the
translates of the vacuum, turns the translation by x there into the translation by `u a x`, and σ
acts on `selfDualAddChar` as multiplication by (ua)(ua)‾ does. Then `ω(1, u⁻¹) ∘ L` scales finite
translations by `a`, where `ω` is the Weil representation and `scalarFin n u` is the scalar matrix u
in `Gf E n`. -/
lemma omega_inv_comp {u : unitary (𝔸f E)} {a : 𝔸f E} (hL : V.ScalesTranslations σ (u * a) L) :
    V.ScalesTranslations σ a ((V.ω (1, (scalarFin n u)⁻¹)).toLinearMap ∘ₛₗ L) where
  map_selfDualAddChar z := by
    rw [hL.map_selfDualAddChar, star_mul', mul_mul_mul_comm, mul_star_self_of_mem u.2, one_mul]
  map_mem hf := omega_mem_finitePart _ (hL.map_mem hf)
  map_rho {f} hf x := by
    have h_scalar : (scalarFin n u)⁻¹.val.val *ᵥ (u.val * a) • x = a • x := by
      simp [mul_smul, ← scalarFin_mulVec u]
    change V.ω (1, (scalarFin n u)⁻¹) (L (V.ϱ (finVec x) f)) =
      V.ϱ (finVec (a • x)) (V.ω (1, (scalarFin n u)⁻¹) (L f))
    rw [hL.map_rho hf, omega_rho, mulVec_finVec, ← h_scalar]
    rfl

/-- If `L` scales finite translations by a unit of the ring `Ô` of integral finite adeles, it sends
the vacuum vector `vacElem` to a multiple of itself. -/
lemma exists_map_vacElem_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) :
    ∃ c : ℂ, L V.vacElem = c • V.vacElem := by
  -- The translations by the lattice fix the vacuum, hence its image.
  have h_fix (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
      V.finHeisenbergOp y (L V.vacElem) = L V.vacElem :=
    calc _ = V.finHeisenbergOp (a.val.val • a⁻¹.val.val • y) (L V.vacElem) := by
          simp [smul_smul, ← Subring.coe_mul]
      _ = L (V.finHeisenbergOp (a⁻¹.val.val • y) V.vacElem) :=
        (hL.map_finHeisenbergOp vacElem_mem_finitePart _).symm
      _ = L V.vacElem := by rw [finHeisenbergOp_vacElem (smul_mem_stdLattice a⁻¹.val.2 hy)]
  simpa [Prod.mk_one_one] using exists_eq_smul_omega_vacElem (g := 1)
    (hL.map_mem vacElem_mem_finitePart) (by simpa using h_fix)

/-- If `L` scales finite translations by a unit of `Ô`, then `L ω(g) = (σ (Δ g) / Δ g) ω(g) L` on
the finite part, the span of the translates of the vacuum. Here `Δ = finMultiplier` is the
multiplier of the Weil representation `ω`, and `multiplierRatio σ g` is this factor. -/
lemma map_omega_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) (g : Gf E n)
    (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by
  obtain ⟨c, hc⟩ := hL.exists_map_vacElem_of_unit
  -- For the vacuum, expand `ω(g) vacElem` into translates over the finitely many cosets of `Λ'`;
  -- `L` multiplies their sum by `c`, as `a` permutes the cosets.
  let Λ : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let Λ' : AddSubgroup Λ := (Λ.comap g.val.val.mulVecLin).addSubgroupOf Λ
  have h_finite : Finite (Λ ⧸ Λ') :=
    Nat.finite_of_card_ne_zero (isCompact_stdLattice.relIndex_ne_zero_add
      (isOpen_stdLattice.preimage (f := g.val.val.mulVec) (by fun_prop)))
  have h_term (y : n → 𝔸f E) :
      L (V.finHeisenbergOp y V.vacElem) = c • V.finHeisenbergOp (a.val.val • y) V.vacElem := by
    rw [hL.map_finHeisenbergOp vacElem_mem_finitePart, hc, map_smul]
  have h_sum : L (∑ᶠ q : Λ ⧸ Λ', V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem) =
      c • ∑ᶠ q : Λ ⧸ Λ', V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem := by
    simp only [map_finsum L (Set.toFinite _), h_term]
    rw [← smul_finsum, finsum_finHeisenbergOp_unit_smul]
  have h_vac : L (V.ω (1, g) V.vacElem) = multiplierRatio σ g • V.ω (1, g) (L V.vacElem) := by
    rw [hc, map_smul, omega_vacElem_sum, map_smulₛₗ, h_sum, map_finMultiplier_div_norm_sq, mul_smul,
      smul_comm c]
  -- Both sides turn the translation by `x` into that by `a g x`, and the translates span.
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, rfl⟩ := h_gen
    rw [omega_finHeisenbergOp, hL.map_finHeisenbergOp
      (omega_mem_finitePart g vacElem_mem_finitePart), h_vac,
      hL.map_finHeisenbergOp vacElem_mem_finitePart, omega_finHeisenbergOp, map_smul, mulVec_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx, smul_comm (σ r)]

/-- Let `L` scale finite translations by an adele `a` that is `1` on a set `R` of places disjoint
from its conjugate, and let `L vacElem = c vacElem`, `vacElem` being the vacuum vector. Then
`L (Ψ ⊗ vacElem) = c ((σ ∘ Ψ) ⊗ vacElem)` for `Ψ` Schwartz–Bruhat at the places of `R`. Here
`Ψ ⊗` is `V.schrodingerOp R Ψ`, the operator on data with component `Ψ` at these places. -/
lemma map_schrodingerOp_of_map_vacElem {a : 𝔸f E} (hL : V.ScalesTranslations σ a L)
    {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) (ha : idem R * a = idem R) {c : ℂ}
    (hc : L V.vacElem = c • V.vacElem) {Ψ : (n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat R Ψ) :
    L (V.schrodingerOp R Ψ V.vacElem) = c • V.schrodingerOp R (σ ∘ Ψ) V.vacElem := by
  -- `Ψ` is a combination of translates of the box function, which name the translates of the
  -- vacuum by `ϱ` (`schrodingerOp_schrodingerAct_boxIndicator`); `L` scales both by `a`.
  obtain ⟨d, rfl : ∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R) = Ψ⟩ :=
    mem_range_schrodingerCombination hR hΨ
  have h_term (y : n → 𝔸f E) :
      L (V.schrodingerOp R (schrodingerAct R y (boxIndicator n R)) V.vacElem) =
        c • V.schrodingerOp R (schrodingerAct R (a • y) (boxIndicator n R)) V.vacElem := by
    rw [schrodingerOp_schrodingerAct_boxIndicator hR, schrodingerOp_schrodingerAct_boxIndicator hR,
      projOn_vacElem, hL.map_rho vacElem_mem_finitePart, hc, map_smul, smul_comm a]
  have h_sum : σ ∘ ∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R) =
      ∑ y ∈ d.support, σ (d y) • schrodingerAct R (a • y) (boxIndicator n R) := by
    simp [funext_iff, ← map_schrodingerAct_boxIndicator hL.map_selfDualAddChar ha]
  simp [h_sum, h_term, Finset.smul_sum, smul_comm c]

end Space.ScalesTranslations

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.TightFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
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

lemma norm_iota_chowlaSelbergUnit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ P.chowlaSelbergUnit‖ = 1 :=
  P.cmCurve.chowla_selberg.choose_spec.1 p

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

namespace Parameters

/-- Let `φ : E →+* ℂ_[p]` be an embedding of the CM field `E = P.E s`, and let `adeleExtension φ` be
its extension to the finite adeles. There is an element `y` of `𝔞₀⁻¹`, the inverse of the
fractional ideal `𝔞₀` of the idele `α = P.α s`, such that the integral adele `α y` is a unit at the
place of `φ`. -/
lemma exists_norm_adeleExtension_alpha_mul_eq_one {P : Parameters} {s p : ℕ} [Fact p.Prime]
    (φ : P.E s →+* ℂ_[p]) :
    ∃ y : P.E s, (P.α s).val * y ∈ Ô (P.E s) ∧ ‖adeleExtension φ ((P.α s).val * y)‖ = 1 := by
  -- `E` is dense in the finite adeles, so some `y` has `α y - 1 ∈ p Ô`.
  let pInv : 𝔸f (P.E s) := ((p : P.E s)⁻¹ : P.E s)
  have h_open : IsOpen {x : 𝔸f (P.E s) | pInv * ((P.α s).val * x - 1) ∈ Ô (P.E s)} :=
    isOpen_Ô.preimage (by fun_prop)
  obtain ⟨y, hy⟩ : ∃ y : P.E s, pInv * ((P.α s).val * y - 1) ∈ Ô (P.E s) :=
    denseRange_algebraMap_finAdele.exists_mem_open h_open ⟨(P.α s)⁻¹.val, by simp⟩
  have h_decomp : (P.α s).val * y = 1 + p * (pInv * ((P.α s).val * y - 1)) := by
    rw [← mul_assoc, ← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))), ← map_mul,
      mul_inv_cancel₀ (NeZero.ne _), map_one, one_mul, add_sub_cancel]
  have h_small : ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖ < 1 :=
    calc ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖
      _ = ‖(p : ℂ_[p])‖ * ‖adeleExtension φ (pInv * ((P.α s).val * y - 1))‖ := by
        rw [map_mul, map_natCast, norm_mul]
      _ ≤ ‖(p : ℂ_[p])‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_adeleExtension_le_one φ hy)
      _ < 1 := norm_p_lt_one
  have h_int : (P.α s).val * y ∈ Ô (P.E s) := by
    rw [h_decomp]
    exact add_mem (one_mem _) (mul_mem (natCast_mem _ p) hy)
  refine ⟨y, h_int, ?_⟩
  -- In an ultrametric field, `‖1 + x‖ = 1` for `‖x‖ < 1`.
  rw [h_decomp, map_add, map_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (norm_one.trans_ne h_small.ne'), norm_one, max_eq_left h_small.le]

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

open scoped _root_.Classical in
omit [PadicPlace p] in
/-- The image of the idele `α` of `𝔞₀` under the extension of an embedding `φ : E →+* ℂ_[p]` to the
finite adeles: it is `φ(P'(ζ))⁻¹`, with `P'(ζ) = relDifferentGen`, if the prime of `E` induced by
`φ` divides `betaKInE = (1 + √-d) / 2`, and `1` otherwise. -/
lemma adeleExtension_alpha (φ : P.E s →+* ℂ_[p]) :
    adeleExtension φ (P.α s).val =
      (if P.betaKInE s ∈ (placeOfEmb φ).asIdeal then (φ (P.relDifferentGen s))⁻¹ else 1) := by
  let e : ℂ_[p] := adeleExtension φ (idem {w | P.betaKInE s ∈ w.asIdeal})
  have h_expand : adeleExtension φ (P.α s).val = e * (φ (P.relDifferentGen s))⁻¹ + (1 - e) := by
    simp [α, e]
  rw [h_expand]
  split_ifs with h_mem <;> simp [e, adeleExtension, h_mem]

/-- At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the
finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for
every `τ` in the CM type. For an embedding `φ : E →+* ℂ_[p]`, the map `adeleExtension φ` takes the
component of an adele at the prime of `E` induced by `φ` and applies the extension of `φ` to the
completion at that prime. -/
lemma norm_iota_vacuumRoot (τ : P.Φ s) :
    ‖ιₚ (P.vacuumRoot s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  -- All conjugates of `P'(ζ)` over `K` have the same absolute value under `ιₚ`.
  have h_norm_gen_eq (u : P.Φ s) : ‖ιₚ (conj (Φ u (P.relDifferentGen s).val))‖ =
      ‖ιₚ (conj (Φ 1 (P.relDifferentGen s).val))‖ := by
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ 1
    have h_norm : ‖φ (galOfPlaceInt u (P.relDifferentGen s)).val‖₊ =
        ‖φ (P.relDifferentGen s).val‖₊ := (isEquiv_placeOfEmb φ).eq_iff.2
      (valuation_map_relDifferentGen (galOfPlaceInt u) (MulAction.injective _) (placeOfEmb φ))
    simpa [φ, NNReal.eq_iff, starRingEnd_apply (R := P.E s), ← phi_mul] using h_norm
  -- So the absolute value of `α` at the place of `y ↦ ιₚ (u ȳ)` does not depend on `u`.
  have h_norm_alpha_eq (u : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ := by
    have h_fixed (v : P.Φ s) : Φ v (P.betaKInE s).val = quadGen P.d := P.phi_algebraMap s v _
    simp [adeleExtension_alpha, apply_ite norm, h_norm_gen_eq, h_fixed,
      starRingEnd_apply (R := P.E s)]
  -- Compare `f`-th powers, `f` the number of infinite places: `‖ιₚ (chiFin α)‖` is the product
  -- of these absolute values over all `u`.
  have h_chi : ‖ιₚ (chiFin (P.α s))‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ ^ Fintype.card (P.Φ s) := by
    simp only [WeilData.norm_map_chiFin, h_norm_alpha_eq, prod_const, card_univ]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) = ‖ιₚ (chiFin (P.α s))‖⁻¹ := by
    rw [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv]
  rw [h_chi, ← inv_pow] at h_pow
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) Fintype.card_ne_zero).1 h_pow

/-- At a `p`-adic place `ιₚ` of `ℂ` with valuation ring `embValRing`, the number `vacuumRoot`
generates the module spanned by `τ(𝔞̄₀)⁻¹`, the set of the `τ ȳ` with `y` in `𝔞₀⁻¹`. -/
lemma span_vacuumRoot_eq (τ : P.Φ s) :
    Submodule.span embValRing {P.vacuumRoot s} =
      Submodule.span embValRing
        {conj (Φ τ y) | (y : P.E s) (_ : (P.α s).val * y ∈ Ô (P.E s))} := by
  -- With `φ` the embedding `y ↦ ιₚ (τ ȳ)`, extended to the finite adeles, we have
  -- `‖φ y‖ = ‖φ (α y)‖ ‖ιₚ vacuumRoot‖`. So each `τ ȳ` is an integral multiple of `vacuumRoot`,
  -- and a unit multiple if `‖φ (α y)‖ = 1`.
  let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
  have h_alpha_ne : adeleExtension φ (P.α s).val ≠ 0 := ((P.α s).isUnit.map _).ne_zero
  have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦
    h_alpha_ne (norm_eq_zero.1 (by simpa [h_zero, φ, eq_comm] using norm_iota_vacuumRoot τ))
  have h_ratio (y : P.E s) : ‖ιₚ (conj (Φ τ y) / P.vacuumRoot s)‖ =
      ‖adeleExtension φ ((P.α s).val * y)‖ := by
    simp [φ, norm_iota_vacuumRoot τ, starRingEnd_apply y, mul_comm]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · obtain ⟨y, h_int, h_one⟩ := exists_norm_adeleExtension_alpha_mul_eq_one φ
    have h_unit : ‖ιₚ (conj (Φ τ y) / P.vacuumRoot s)‖ = 1 := (h_ratio y).trans h_one
    have h_inv_norm_le : ‖ιₚ (P.vacuumRoot s / conj (Φ τ y))‖ ≤ 1 := by
      rw [← inv_div, map_inv₀, norm_inv, h_unit, inv_one]
    have h_ne : conj (Φ τ y) ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_unit
    rw [Submodule.span_singleton_le_iff_mem, ← div_mul_cancel₀ (P.vacuumRoot s) h_ne]
    exact Submodule.smul_mem _ (⟨_, h_inv_norm_le⟩ : embValRing)
      (Submodule.subset_span ⟨y, h_int, rfl⟩)
  · rintro - ⟨y, hy, rfl⟩
    have h_mem : conj (Φ τ y) / P.vacuumRoot s ∈ embValRing :=
      (h_ratio y).trans_le (norm_adeleExtension_le_one φ hy)
    exact Submodule.mem_span_singleton.2 ⟨⟨_, h_mem⟩, div_mul_cancel₀ (conj (Φ τ y)) h_root⟩

end Parameters

end New

end TightFrameExists

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.SquareLaw
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite square law for theta lifts: special data, matched functions and Fourier form

This is linear algebra over a finite ring `R` with a multiplicative character `χ`, behind the
commuting squares of theta lifts. A square law relates a function `L` on `a × n` matrices to a
function `L'` on `n × b` matrices. The rule for a square is the law written out for the weights `p`
and `nextDatum p`, and a second identity follows by applying the rule to a Fourier transform.

## Main definitions and results

* `New.Exchange.SquareLaw`: `L` and `L'` transform by `χ ∘ det`, and `∑ Ψ L' = c ∑ Φ L` for all
  matched functions `Φ`, `Ψ`.
* `New.Exchange.pointDatum`, `New.Exchange.nextDatum`: the point datum, which is the indicator
  function of the matrix `(1; 0)`, and the datum built from a function `p` on `n × a` matrices,
  which has the value `p (-η)`, divided by the number of blocks `s`, at `(η s; 0 1)`.
* `New.Exchange.SquareLaw.sum_eq_nextDatum`: the square law for `p` and `nextDatum p`.
* `New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`: for primitive characters and
  the shapes `n = N`, `a = N ⊕ T`, `b = T`, an identity of the same kind between the Fourier
  transforms of the weights, with a constant of known modulus in place of the group orders.

Notions from other files:
* `New.firstCols e k`, `New.invLastRows e k`: for `k` invertible and indices split by
  `e : b ⊕ a ≃ n`, the columns `b` of `k` and the rows `a` of `k⁻¹`.
* `New.AreMatched ⊤ e χ Φ Ψ`: `Φ` vanishes off the matrices `invLastRows e k`, `Ψ` vanishes off the
  matrices `firstCols e k`, and `Φ (invLastRows e k) = χ (det k) Ψ (firstCols e k)` for all `k`.
* `New.inclMatrix R u`: for a map `u : m → n` of index sets, the `n × m` matrix whose `j`-th column
  is the standard basis vector of index `u j`.
* `New.Exchange.matrixFourier ψ f`: the function `ρ ↦ ∑ v, f v * ψ (tr (ρ v))`.
* `New.Exchange.IsPrimitiveMulChar χ`: for every `a ≠ 0` some `χ (1 + c * a)` is neither `0` nor
  `1`.

## Relation to the literature

See `New.Determinant.Exchange.OneSquare` and `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section SquareLaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.MulChar

namespace New.Exchange

variable {R : Type} [Fintype R]
  {a b N n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype N]
  [DecidableEq N] [Fintype n] [DecidableEq n]

/-! ### The square law and the data -/

variable (R) in
/-- The point datum: the indicator function of the inclusion matrix `(1; 0)` among the
`(a ⊕ b) × a` matrices. -/
abbrev pointDatum [CommRing R] [DecidableEq R] :
    Matrix (a ⊕ b) a R → ℂ := Pi.single (inclMatrix R Sum.inl) 1

/-! ### Consequences of the square law -/

/-! ### The matched function of a function, and blocks of invertible matrices -/

end New.Exchange

end SquareLaw

/-!
## The square law after Fourier transform

`New.Exchange.SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum` is the second of two identities
over a finite ring `R` deduced from the square law `New.Exchange.SquareLaw`. It is the first,
`New.Exchange.SquareLaw.sum_eq_nextDatum`, applied to a Fourier transform
(`New.Exchange.matrixFourier`); the Gauss sum of `χ ∘ det`
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`) gives the constant, through
`New.Exchange.exists_sum_matrixFourier_nextDatum_eq`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.TwistedLattice
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Real _root_.Submodule _root_.InnerProductSpace _root_.ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev integers : ValuationSubring ℂ := (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

end PrimePadicIso

/-- A twisted lattice on `V`, with twists `ξ : T` and trivial twist `1`: linear maps `Θ_ξ` to inner
product spaces, in each of them a module of vectors integral at `ι`, such that, if `ξ` is allowed at
the prime of `ι`, products of vectors integral at `ῑ` with vectors integral at `ι` are integral at
`ι`, and coordinates for the trivial twist in which the inner product has a rational matrix. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- The inner product space for the twist `ξ`. -/
  Space : T → Type
  [normedAddCommGroup (ξ : T) : NormedAddCommGroup (Space ξ)]
  [innerProductSpace (ξ : T) : InnerProductSpace ℂ (Space ξ)]
  /-- The map `Θ_ξ`. -/
  lift (ξ : T) : V →ₗ[ℂ] Space ξ
  /-- The twist `ξ` is allowed at the prime `l`. -/
  IsAllowed : ℕ → T → Prop
  /-- The vectors for the twist `ξ` that are integral at `ι`. -/
  lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.integers (Space ξ)
  /-- For `ξ` allowed at the prime of `ι`, the product of a vector integral at `ῑ` and a vector
  integral at `ι` is integral at `ι`. -/
  norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) :
    ∀ φ ∈ lattice ξ ι.conj, ∀ φ' ∈ lattice ξ ι, ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1
  /-- The set of coordinates on the space for the trivial twist. -/
  Coord : Type
  [fintypeCoord : Fintype Coord]
  /-- The coordinates of a vector. -/
  coord : Space 1 →ₗ[ℂ] Coord → ℂ
  /-- The rational matrix of the inner product in these coordinates. -/
  gramMatrix : Matrix Coord Coord ℚ
  /-- The matrix defines an inner product on all coordinate vectors. -/
  posDef_gramMatrix : (gramMatrix.map (↑) : Matrix Coord Coord ℂ).PosDef
  /-- The inner product is the one induced from coordinate vectors. -/
  inner_eq (φ φ' : Space 1) : ⟪φ, φ'⟫_ℂ = star (coord φ) ⬝ᵥ gramMatrix.map (↑) *ᵥ coord φ'

namespace TwistedLattice

attribute [instance] normedAddCommGroup innerProductSpace fintypeCoord

end TwistedLattice

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.Average
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The group of the Bessel period at a real place

The group `R = U ⋊ H` at one real place, its Haar measure `du dh`, and the integral over `R` that
defines the Bessel function.

Here a shape `𝔰` gives the number of hyperbolic planes and the index set `κ` of the middle block,
`𝔰.G₁` is the unitary group of the hermitian space of that shape, `besselU` (the `U` of
`R = U ⋊ H`) is its block upper unitriangular subgroup, `H` is the image of the unitary group
`U(κ)` under `embedH`, and `besselS` is the Bessel subgroup generated by `besselU` and `H`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

noncomputable section

namespace New

open _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Filling

variable (𝔰 : Shape)

instance instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph : IsClosed (SetLike.coe 𝔰.besselGraph) :=
  (isClosed_of_entries_eq_one mem_besselU).preimage (by fun_prop)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftLawsModuloN
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Direct and mirror data modulo `N`, and the operator `Up`

Let `P` contain one place of each conjugate pair above the split prime `N` of the CM field `E`. A
marked lattice at `P` is a lattice `L` with a vector `ε` of `L / N L` that is non-zero at every
place. Everything here is written in a basis of `L` whose last vector lifts `ε`, at all places of
`P` at once:
* the stabiliser of `(L, ε)` is `mirabolic`, and `diagNInv` takes `L` to `L⁺ = L + 𝒪 ε / N`;
* the direct datum `1[S L ⊆ L', S ε = ε']` is `directDatum`; in bases of `L⁺` and `L'⁺` it is
  `lastRowDatum`;
* the mirror datum `1[S L ⊆ L'⁺] ψ_N (u' (S ε))`, where `u'` is the linear form on `L'⁺` with kernel
  `L'` and `u' (ε' / N) = 1`, is `mirrorDatum` in bases of `L` and `L'⁺`;
* the operator `Up`, which replaces `L` by `L⁺` and sums against `ψ_N` over the primitive vectors
  with unit last entry, is `upOperator`.

A `LiftLaw` records how a lift depends on its datum. On ramified vectors the following hold. A
mirror lift, moved by `diagNInv`, is `Up` after a direct lift, and `Up` moves through a direct lift
up to the factor `γ` of its law. A glued double lift is the number of primitive vectors times a
mirror lift after a direct lift; hence, moved by `diagNInv`, it is a scalar times two direct lifts
after `Up`. So a chain of glued double lifts is a scalar times a chain of direct lifts after a power
of `Up`.

Notions from other files:
* `FinPlace E` is the set of finite places of `E`, `star w` the conjugate place, `LocField w` the
  completion `E_w` with valuation `v` (integral means `v x ≤ 1`) and `ResField w` its residue field.
* `LocProd P` is the product of the `E_w` over `w ∈ P`, and `O` is its ring of integers.
* `stdLattice.selfDualAddChar E` is the additive character of the finite adeles `𝔸f E` fixed by the
  Weil data.
* `liftIntegralFn r f` is `S ↦ f (r S)` on integral matrices `S` and zero elsewhere.
* `compUpTo f j` is the composite `f (j - 1) ∘ ⋯ ∘ f 0` of a chain of linear maps.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.MulAction _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.SemilocalField _root_.Valued _root_.WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

variable [WeilData E]

namespace IsSplitLevel

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

section

omit [WeilData E]

/-- An integer `x` at `P` reduces to `c` modulo `N` exactly if `(x - c) / N` is integral at each
place `w` of `P`, where `c w` is read in `[0, N)`. -/
lemma reduction_eq_iff {x : O (F := LocProd P)} {c : P → ZMod N} :
    Λ.reduction x = c ↔ ∀ w : P, v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
  -- At each place, `x - c` has residue `0` exactly if its valuation is below `1`, that is, at most
  -- the valuation of the uniformiser `N`.
  refine funext_iff.trans (forall_congr' fun w ↦ ?_)
  calc Λ.reduction x w = c w
      ↔ Λ.residueEquiv w (residueAt w (x - (c w).val)) = 0 := by
        simp only [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
        rfl
    _ ↔ v ((x : LocProd P) w - (c w).val) < 1 :=
        (residueEquiv w).map_eq_zero_iff.trans (residueAt_eq_zero w)
    _ ↔ v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
        simp [Λ.v_natCast, div_le_iff₀, ← lt_mul_exp_iff_le, ← exp_add]

end

/-! ## The direct datum in terms of valuations -/

/-! ## The stabilisers fix the direct and the mirror datum -/

/-! ## The operator `Up` -/

/-! ## Cutting a datum into pieces, and consequences of the lift law -/

end IsSplitLevel

end

/-! ## Chains of lifts -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleCombinations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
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

section LatticeAndTorsionDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued

namespace New

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

namespace Seesaw

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) where
  carrier := {x : ι → 𝔸f E | ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v ((d i * x i) w) ≤ 1}
  add_mem' {x y} hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  zero_mem' := by simp
  neg_mem' := by simp

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

end

end Seesaw

end New

end LatticeAndTorsionDefs

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

/-! ## Integrality away from q and above a prime l -/

namespace New

variable {E : Type} [Field E] [CMType E] {q l c d k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact l.Prime]

/-- Let `E` be a CM field with Weil data, of which only the splitting character `υ` (a Hecke
character of `E`) is used. For `g` in the finite adelic unitary group `New.Gf E n` of matrices
indexed by `n`, the multiplier `New.finMultiplier g` is `υ(det u) |det u|^(-1/2)`, where `u` is a
chosen invertible finite adelic matrix with `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. If `g` and `g⁻¹` are integral at
the places above the prime `l`, its image under every ring homomorphism `ι : ℂ → ℂ_l` has norm
`1`. -/
lemma Parameters.norm_finMultiplier_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} [WeilData E]
    (hg : g ∈ integralAbove n l) : ‖ι (finMultiplier g)‖ = 1 := by
  -- The factor is the value of the algebraic character `υ |·|^(-1/2)` at `det u`, with `u` the
  -- saturating matrix chosen by `saturatingElem`, so it is enough that `det u` is a unit above `l`.
  -- At such a place `g` is integral, so `1` is saturating as well, and `det u` has the valuation
  -- of `det 1` (`IsSaturating.v_det_saturatingElem`).
  rw [finMultiplier, glMultiplier, ← WeilData.chiFinAlgebraic_apply]
  refine WeilData.chiFinAlgebraic.norm_padic_eq_one _ ι fun w hw ↦ ?_
  have h_one : IsSaturating (LocInt w).matrix (g.atPlace w) 1 :=
    .of_mem (mem_subring_matrix_iff.2 (mem_intGL.1 (hg w hw)).1)
  simpa using IsSaturating.v_det_saturatingElem (b := g.val) h_one

end New

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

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

namespace New.Seesaw

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype _root_.NumberField _root_.GRHReadable.New.Modulus

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `𝔪` be a modulus of `E` (a nonzero ideal of `𝓞 E` prime to its conjugate) that divides
`g q`, for `g` in `𝓞 E` and a natural number `q`. Then the number of vectors over `𝓞 E / 𝔪` divides
a power of `q` times `N(g) ^ card n`, where `N(g)` is the absolute norm of the ideal `(g)`. -/
lemma card_residueRing_pi_dvd {g : 𝓞 E} {q : ℕ} (𝔪 : Modulus E) (hg : g * q ∈ 𝔪.ideal) :
    card (n → 𝔪.ResidueRing) ∣
      absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n) := by
  have h_norm : absNorm (span {g * q}) = absNorm (span {g}) * q ^ Module.finrank ℤ (𝓞 E) := by
    rw [← span_singleton_mul_span_singleton, map_mul, absNorm_span_natCast]
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp [absNorm_apply, Submodule.cardQuot_apply]
  rw [card_fun, h_card, pow_mul, ← mul_pow, ← h_norm]
  exact pow_dvd_pow_of_dvd (map_dvd absNorm (dvd_span_singleton.2 hg)) (card n)

omit [Fintype n] [DecidableEq n] in
/-- Let `𝔪` be a modulus of the CM field `E`, with `𝔪.places` the primes dividing it,
`𝔪.reduction : Ô → 𝓞 E / 𝔪` the reduction of integral finite adeles and `𝔪.generator` a chosen
finite idele generating its kernel. Divide a vector `z` of integral finite adeles by `𝔪.generator`,
set the components outside `𝔪.places` to `0` (multiplication by the idempotent `idem 𝔪.places`), and
apply complex conjugation `star`. If `d q ≡ 0` modulo `𝔪`, the result times `star d` is integral at
all places not dividing `q`. -/
lemma star_idem_smul_mem_translations {q : ℕ} (𝔪 : Modulus E) {d : Ô E}
    (hd : 𝔪.reduction (d * q) = 0) (z : n → Ô E) :
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z : n → 𝔸f E) ∈
      translations n q (star (d : 𝔸f E)) := by
  intro i w hw
  have h_dq : (↑𝔪.generator⁻¹ : 𝔸f E) * (d * q) ∈ Ô E := by
    simpa using (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (d * q)).1 hd
  -- Let `t` be `star d` times the entry. Then `q t` is the conjugate of an integral adele, and
  -- `q` is a unit at `w`.
  let t : 𝔸f E := star (d : 𝔸f E) * star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (z i : 𝔸f E)))
  have h_eq : q * t = star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (d * q) * (z i : 𝔸f E))) := by
    simp only [t, star_mul', star_natCast]
    ring
  have h_int : q * t ∈ Ô E := by
    simpa only [h_eq] using star_mem_Ô (mul_mem (idem_mem_Ô _) (mul_mem h_dq (z i).2))
  have h_unit : Valued.v ((q : 𝔸f E) w) = 1 := by simpa using v_algebraMap_eq_one hw
  calc Valued.v (t w) = Valued.v ((q : 𝔸f E) w * t w) := by rw [map_mul, h_unit, one_mul]
    _ ≤ 1 := mem_Ô.1 h_int w

end New.Seesaw

end
end GRHReadable
end


