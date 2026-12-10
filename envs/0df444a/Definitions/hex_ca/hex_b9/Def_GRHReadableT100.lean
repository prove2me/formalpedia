-- Prove2me | Definitions.hex_ca.hex_b9.Def_GRHReadableT100
-- name    : GRHReadableT100
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:32:11.201103+00:00
-- url     : https://prove2.me/theorems/cab91325-4d9a-524d-aed6-24d2d393774f
-- title:
--   Definitions bundle GRHReadableT100 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 89 declarations of that development: 21 definitions and 68 theorems. The definitions and types are `GRHReadable.New.IsApproximatingMonoid`, `GRHReadable.New.Variety.DefiniteClass`, `GRHReadable.New.Variety.DefiniteClass.coset`, `GRHReadable.New.Variety.DefiniteClass.frame`, `GRHReadable.New.Variety.IsNeat`, `GRHReadable.New.Variety.IsRegularHecke`, `GRHReadable.New.Variety.IsSafe`, `GRHReadable.New.Variety.SafePlace`, `GRHReadable.New.Variety.centralScalar`, `GRHReadable.New.Variety.countTerm`, `GRHReadable.New.Variety.definiteForms`, `GRHReadable.New.Variety.definiteForms.rep`, `GRHReadable.New.Variety.heckeAlgebra`, `GRHReadable.New.Variety.heckeCosetFn`, `GRHReadable.New.Variety.heckeSum`, `GRHReadable.New.Variety.invHeckeIsogeny`, `GRHReadable.New.Variety.uniformizerNorm`, `GRHReadable.New.linearExtension`, `GRHReadable.New.newtonPoly`, `GRHReadable.New.pairingKernel`, `GRHReadable.New.uniformClosure`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.GaloisRep.BaseChange.CommutingHeckeFamilies`, `Lib.GaloisRep.KillingPolynomials`, `Lib.GaloisRep.Main.CuspidalTypes`, `Lib.GaloisRep.Main.Defs`, `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations`, `Lib.PadicHodge.Kisin.Modules`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.TraceFormula.DefiniteTrace`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT084` and `GRHReadableT089` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT118`, `GRHReadableT119`, `GRHReadableT121`, `GRHReadableT123` and `GRHReadableT124`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_9f.hex_cc.Def_GRHReadableT081
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

namespace New.Variety

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  [HasQuadSubfield d₀ E] (t : E →+* ℂ) {ν : ℕ} (α : Fin ν → 𝓞 E) (P : E[X]) (μ : ℂ) (k : Type*)
  [CommRing k] (𝔑 : 𝓞 E)

/-! ### Split places and the Hecke elements of the congruence relation -/

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
  (v : SplitFinPlace E)

/-- The norm from E to K₀ of the finite idele that is the chosen uniformiser at v and 1
elsewhere. -/
abbrev uniformizerNorm : (𝔸f (QuadField d₀))ˣ :=
  (locIdele v.val (uniformizer v.val)).map (adeleNorm (QuadField d₀) E)

/-- The homomorphism sending a finite idele x of K₀ to the scalar matrix x̄·1 in GL_n of the
finite adeles of E. -/
abbrev centralScalar : (𝔸f (QuadField d₀))ˣ →* GL n (𝔸f E) :=
  (scalar n).comp
    (Units.map ((starRingEnd (𝔸f E)).comp (finAdeleIncl (QuadField d₀) E)).toMonoidHom)

end

/-- Safe places w of E: the place u of ℚ(√−d₀) below w satisfies `New.GaloisRep.IsSplitPrimeToDisc`,
and 𝔑 lies neither in w nor in any place above ū. -/
def IsSafe (w : FinPlace E) : Prop :=
  GaloisRep.IsSplitPrimeToDisc (w.below (QuadField d₀)) ∧
  𝔑 ∉ w.asIdeal ∧
  ∀ v : FinPlace E, v.below (QuadField d₀) = star (w.below (QuadField d₀)) → 𝔑 ∉ v.asIdeal

/-- The split places of E that are safe for K₀ and the level 𝔑, in the sense of
`New.Variety.IsSafe`. -/
abbrev SafePlace {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (𝔑 : 𝓞 E) : Type := {w : SplitFinPlace E // IsSafe 𝔑 w}

/-- For a subspace U of k_vⁿ (k_v the residue field) of dimension r, the scalar matrix of the
conjugate of the (-r)-th power of `New.Variety.uniformizerNorm` at v, times
`New.Variety.conjAtSplit` of the transpose of `New.basicCosetRep` U. -/
def invHeckeIsogeny {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] [HasQuadSubfield d₀ E]
    (v : SplitFinPlace E)
    (U : Submodule (ResField (v : FinPlace E)) (n → ResField (v : FinPlace E))) :
    GL n (𝔸f E) :=
  centralScalar (n := n) (uniformizerNorm v ^ finrank (ResField v.val) ↥U)⁻¹ *
    conjAtSplit v (transposeGL (basicCosetRep U))

variable (n)

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n]
  [DecidableEq n] [HasQuadSubfield d₀ E] (k : Type*) [CommRing k] (v : SplitFinPlace E) (𝔑 : 𝓞 E)

/-- The element τ_{v,j} of the group ring over k: the sum of the elements
`New.Variety.invHeckeIsogeny` over all j-dimensional subspaces U of k_vⁿ. -/
def heckeSum (j : ℕ) : MonoidAlgebra k (GL n (𝔸f E)) :=
  ∑ U ∈ {U : Submodule (ResField v.val) (n → ResField v.val) | finrank (ResField v.val) U = j},
    MonoidAlgebra.of k (GL n (𝔸f E)) (invHeckeIsogeny v U)

/-- The Hecke algebra of level K = `New.Variety.levelGU` for 𝔑. It is the subalgebra of elements
∑ a_g [g] of k[GL_n(𝔸_f)] that are supported on `GUPlus E n` and whose function ∑ a_g 1_{gK} is
left K-invariant. -/
def heckeAlgebra : Subalgebra k (MonoidAlgebra k (GL n (𝔸f E))) :=
  (spanOn k (GUPlus E n) ⊓
    fixedToEigen (levelGU n 𝔑) (MonoidHom.id (GL n (𝔸f E))) (levelGU n 𝔑)).toSubalgebra
    ⟨Submodule.subset_span ⟨1, by simp, rfl⟩, by simp [fixedToEigen]⟩ fun a b ha hb ↦
      -- `GUPlus E n` is closed under products, and `a * b` acts as `b` followed by `a`
      ⟨spanOn.mul ha.1 hb.1 fun _ hg _ ↦ mul_mem hg, by simp_all [fixedToEigen, -mem_levelSpace]⟩

end

variable {n 𝔑}

/-- For an element f = ∑ a_g [g] of the Hecke algebra of level 𝔑, the function ∑ a_g 1_{gK} on
cosets of the principal level subgroup K. -/
abbrev heckeCosetFn {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : GL n (𝔸f E) ⧸ levelGU n 𝔑 →₀ ℂ := cosetFn (levelGU n 𝔑) f.val

open scoped _root_.Classical in
/-- The term of a `GL n E`-orbit of triples, read at a chosen representative `(q, y, μ)` of the
orbit and a chosen representative `x` of the coset `q`. It is `f(x⁻¹ y⁻¹ x K) * ω(charpoly y, μ)`
if `x` is a signed frame for `eigenReflection ε y μ`, and `0` otherwise. So `ε = True` gives
the marked count and `ε = False` the definite count. The value does not depend on the two choices;
see `New.Variety.countTerm_mk` in `Lib.Shimura.Transfer.MarkedPairs`. -/
def countTerm (ε : Prop) {𝔑 : 𝓞 E} (f : heckeAlgebra n ℂ 𝔑) (ω : E[X] → n → ℂ)
    (c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)) : ℂ :=
  let (q, y, μ) := c.out
  if IsSignedFrame q.out (eigenReflection ε y μ) then
    heckeCosetFn f (invAutInFrame y q.out) * ω y.val.charpoly μ
  else 0

/-- Regularity of f: whenever f(x⁻¹y⁻¹x) ≠ 0 with y in GL_n(E) and x adelic, the characteristic
polynomial of y is separable. -/
def IsRegularHecke {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] {𝔑 : 𝓞 E}
    (f : heckeAlgebra n ℂ 𝔑) : Prop :=
  ∀ ⦃y : GL n E⦄ ⦃x : GL n (𝔸f E)⦄,
    heckeCosetFn f (invAutInFrame y x) ≠ 0 → y.val.charpoly.Separable

/-! ### The local term -/

end New.Variety

end HeckeData

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

section NeatLevel

open _root_.NumberField _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Rat _root_.GRHReadable.RingHom _root_.RingHom _root_.Module _root_.Matrix.Module _root_.Algebra _root_.Ideal.Algebra

namespace New.Variety

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {x : GL n (𝔸f E)} {β : Matrix n n E} {𝔑 : 𝓞 E}

/-! ### Frames and their multipliers -/

/-- An element of the principal level is a similitude whose inverse has integral entries. -/
lemma mem_GUPlus_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) : x ∈ GUPlus E n := by
  obtain ⟨h_sim, h_int, -⟩ := Subgroup.mem_inf.1 hx
  exact ⟨h_sim, h_int.isIntMatrix_inv⟩

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

/-- If `x` lies in the principal level `levelGU n 𝔑` and `x⁻¹` is a frame for the positive scalar
form `c • 1`, then `c = 1`. -/
lemma IsScalarFrame.eq_one_of_mem_levelGU (hx : x ∈ levelGU n 𝔑) (hframe : IsScalarFrame x⁻¹ c) :
    c = 1 := by
  -- Both `x` and `x⁻¹` lie in `GUPlus E n`, so `c` and `c⁻¹` are integers; and `c` is positive.
  obtain ⟨hc_pos, h_frame⟩ := hframe
  -- `x⁻¹ * x = 1` is a frame for `c⁻¹ • c • 1 = 1`, so `x` is one for `c⁻¹ • 1`.
  have h_inv_frame : IsFrameFor (((c⁻¹ : ℚ) : E) • 1) x :=
    h_frame.mul_iff.1 ⟨1, by simp [hc_pos.ne']⟩
  -- `c⁻¹ = k` and `c = z` for integers `k` and `z`
  obtain ⟨k, hk⟩ := h_inv_frame.exists_intCast_eq (mem_GUPlus_of_mem_levelGU hx)
  obtain ⟨z, rfl⟩ := h_frame.exists_intCast_eq (mem_GUPlus_of_mem_levelGU (inv_mem hx))
  have hzk : z * k = 1 := by
    qify
    rw [hk, mul_inv_cancel₀ hc_pos.ne']
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (by exact_mod_cast hc_pos.le) hzk

/-- The inverse of an element of the principal level is a frame for the identity form. -/
lemma levelGU.isScalarFrame_inv_one (h : x ∈ levelGU n 𝔑) : IsScalarFrame x⁻¹ 1 := by
  obtain ⟨⟨c, hc⟩, -⟩ := Subgroup.mem_inf.1 (inv_mem h)
  rwa [hc.eq_one_of_mem_levelGU h] at hc

/-! ### Uniqueness of the form, and automorphisms -/

/-- A frame determines its form: let `x` in GL_n of the finite adeles of the CM field `E` be a frame
for both `β` and `β'` (`IsFrameFor`: xᴴβx = ε • 1 and xᴴβ'x = δ • 1 for units ε and δ of Ẑ). If
both forms are positive definite at the infinite place `w` (mapped to `ℂ` by the chosen embedding
`Φ w`), then `β' = β`. -/
lemma IsFrameFor.unique (w : InfinitePlace E) (h : IsFrameFor β x) (h' : IsFrameFor β' x)
    (hpos : (β.map (Φ w)).PosDef) (hpos' : (β'.map (Φ w)).PosDef) :
    β' = β := by
  -- The multipliers differ by a unit `u` of `Ô ℚ`, so `β' = u • β` over the adeles. Taking traces
  -- shows that `u` is a rational `s`; it is positive and a unit everywhere, hence `1`.
  obtain ⟨ε, hβ⟩ := h
  obtain ⟨δ, hβ'⟩ := h'
  obtain ⟨u, rfl⟩ : ∃ u : (Ô ℚ)ˣ, u * ε = δ := mul_right_surjective ε δ
  have h_adelic :
      finAdeleIncl ℚ E u • β.map (algebraMap E (𝔸f E)) = β'.map (algebraMap E (𝔸f E)) := by
    simp [← gram_inv_of_gram_eq hβ, ← gram_inv_of_gram_eq hβ', mul_smul]
  -- The trace of `β` is not zero, so one of its coordinates in a basis of `E / ℚ` is not zero;
  -- comparing that coordinate of the traces gives `u` as a quotient of two rationals.
  obtain ⟨s, hs⟩ : ∃ s : ℚ, ((u : Ô ℚ) : 𝔸f ℚ) = algebraMap ℚ (𝔸f ℚ) s := by
    let b : Basis (Free.ChooseBasisIndex ℤ (𝓞 E)) ℚ E := integralBasis E
    obtain ⟨k, hk⟩ : ∃ k : Free.ChooseBasisIndex ℤ (𝓞 E), b.repr β.trace k ≠ 0 := by
      simpa [← map_trace, b.ext_elem_iff] using hpos.trace_pos.ne'
    have h_coord :
        (adeleBasis b).repr (trace (finAdeleIncl ℚ E u • β.map (algebraMap E (𝔸f E)))) k =
          (adeleBasis b).repr (trace (β'.map (algebraMap E (𝔸f E)))) k := by
      rw [h_adelic]
    -- In coordinates over `ℚ` this says `u * b.repr β.trace k = b.repr β'.trace k`.
    use (b.repr β.trace k)⁻¹ • b.repr β'.trace k
    simpa [← adeleCombination_repr b, adeleBasis, algebraMap_eq_smul_one, ← map_trace,
      ← smul_toAlgebra, ← eq_inv_smul_iff₀ hk, mul_smul] using h_coord
  -- So multiplying by `u` over the adeles is multiplying by `s` over `E`, and `β' = s • β`.
  have h_smul (A : Matrix n n E) :
      ((s : E) • A).map (algebraMap E (𝔸f E)) =
        finAdeleIncl ℚ E u • A.map (algebraMap E (𝔸f E)) := by
    simp [hs, map_smul']
  obtain rfl : (s : E) • β = β' :=
    map_injective (algebraMap E (𝔸f E)).injective ((h_smul β).trans h_adelic)
  -- The trace of `s • β` at `w` is `s` times the positive trace of `β`.
  have hs_pos : 0 < s := by
    simpa [← Complex.ofReal_ratCast, hpos.trace_pos, map_smul'] using hpos'.trace_pos
  -- The identity matrix, of level `0`, is a frame for `s • 1` with multiplier `u`.
  have h_one_frame : IsScalarFrame (1 : GL n (𝔸f E))⁻¹ s :=
    ⟨hs_pos, u, by simpa using h_smul 1⟩
  have hs_one : s = 1 :=
    IsScalarFrame.eq_one_of_mem_levelGU (levelGU n (0 : 𝓞 E)).one_mem h_one_frame
  rw [hs_one, Rat.cast_one, one_smul]

/-- Let `E` have a base place `v₀` (`CMBase`, so at least two infinite places), let `(x, ℓ, β)` and
`(x', ℓ', β')` be signed frames (`IsSignedFrameFor`), and let `y ∈ GL_n(E)`. If `(x'⁻¹ y x)⁻¹` is a
frame for the scalar form `c • 1` with `c > 0` rational, then `yᴴ β' y = c β`. -/
lemma IsSignedFrameFor.conjTranspose_mul_mul_eq_smul (h : IsSignedFrameFor x ℓ β)
    (h' : IsSignedFrameFor x' ℓ' β') (h_frame : IsScalarFrame (x'⁻¹ * toFinGL y * x)⁻¹ c) :
    yᴴ * β' * y.val = (c : E) • β := by
  -- Both forms have the frame `(toFinGL y)⁻¹ * x'` and are positive at a place `w ≠ v₀`, so they
  -- agree.
  obtain ⟨h_frame_x, h_pos_x⟩ := h
  obtain ⟨h_frame_x', h_pos_x'⟩ := h'
  obtain ⟨hc_pos, h_frame_c⟩ := h_frame
  obtain ⟨w, hw⟩ := exists_ne (v₀ : InfinitePlace E)
  have h_prod : toFinGL y * (x * (x'⁻¹ * toFinGL y * x)⁻¹) = x' := by group
  -- the common frame of the two forms
  set x₁ : GL n (𝔸f E) := x * (x'⁻¹ * toFinGL y * x)⁻¹
  have h_frame_conj : IsFrameFor (y.valᴴ * β' * y.val) x₁ := by
    rwa [IsFrameFor.conj_iff, h_prod]
  have hβ_pos : (β.map (Φ w)).PosDef := by simpa [hw] using h_pos_x w
  have hβ'_pos : (β'.map (Φ w)).PosDef := by simpa [hw] using h_pos_x' w
  have h_frame_smul : IsFrameFor ((c : E) • β) x₁ := h_frame_x.mul_iff.2 h_frame_c
  refine h_frame_smul.unique w h_frame_conj ?_ ?_
  · -- At `w` the form `c • β` is `c` times the positive definite `β`.
    have h_map_smul : ((c : E) • β).map (Φ w) = c • β.map (Φ w) := by
      simp [← Matrix.ext_iff, Rat.smul_def]
    simpa only [h_map_smul] using hβ_pos.smul hc_pos
  · -- At `w` the form `yᴴ β' y` is the positive definite `β'` transported by `y`.
    rw [map_conjTranspose_mul_mul (Φ w) (map_star_complex (Φ w))]
    simpa [star_eq_conjTranspose] using
      (y.map (Φ w)).isUnit.posDef_star_left_conjugate_iff.2 hβ'_pos

/-- Let `(x, ℓ, β)` be a signed frame (`IsSignedFrameFor`) and let `y ∈ GL_n(E)` fix `ℓ` under
`ratConj`, with `(x⁻¹ y x)⁻¹` a frame for the scalar form `c • 1`; so `y` is an automorphism of the
object given by `x`. Then `y` is a similitude of `β` with multiplier `c` (`yᴴ β y = c β`), and each
root `r` of the characteristic polynomial of `y` mapped by `Φ w`, at each infinite place `w`, has
`r * star r = c`. -/
lemma IsSignedFrameFor.similitude_and_root_norm (h : IsSignedFrameFor x ℓ β)
    (h_frame : IsScalarFrame (x⁻¹ * toFinGL y * x)⁻¹ c) (hℓ : ratConj y ℓ = ℓ) :
    yᴴ * β * y.val = (c : E) • β ∧
    ∀ w : InfinitePlace E, ∀ r ∈ (y.val.charpoly.map (Φ w)).roots, r * star r = c := by
  -- Uniqueness of the form of a frame gives `yᴴ β y = c β`. So `Φ w y` scales the positive
  -- form `Φ w β * J` by `c`, and evaluating this on an eigenvector gives `r * star r = c`.
  have h_form : y.valᴴ * β * y.val = (c : E) • β := h.conjTranspose_mul_mul_eq_smul h h_frame
  refine ⟨h_form, fun w r hr ↦ ?_⟩
  obtain ⟨-, h_pos_all⟩ := h
  let J : Matrix n n ℂ := if w = v₀ then ℓ else 1
  have h_pos : (β.map (Φ w) * J).PosDef := h_pos_all w
  -- `J` is `ℓ` at `v₀`, which `y` fixes by `hℓ`, and `1` at the other places.
  have hJ_fixed : ConjAct.toConjAct (y.map (Φ w)) • J = J := by
    rcases eq_or_ne w v₀ with rfl | hw
    · simpa [J, ratConj] using hℓ
    · simp [J, hw]
  have h_comm : y.val.map (Φ w) * J = J * y.val.map (Φ w) :=
    (y.map (Φ w)).mul_inv_eq_iff_eq_mul.1 hJ_fixed
  obtain ⟨u, hu_ne, hu⟩ : ∃ u : n → ℂ, u ≠ 0 ∧ r • u = y.val.map (Φ w) *ᵥ u := by
    simpa [← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, sub_mulVec,
      sub_eq_zero] using
      Polynomial.isRoot_of_mem_roots hr
  -- Pair `h_form` with `u` and `J u`: the left side is `r * star r` times the positive number
  -- `q = uᴴ (Φ w β * J) u` by `h_comm` and `hu`, and the right side is `c * q`.
  have hq_ne : star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u ≠ 0 := (h_pos.dotProduct_mulVec_pos hu_ne).ne'
  refine mul_right_cancel₀ hq_ne ?_
  calc r * star r * (star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u)
      = star u ᵥ* (y.valᴴ * β * y.val).map (Φ w) ⬝ᵥ J *ᵥ u := by
        rw [mul_assoc]
        symm
        simp [map_conjTranspose_mul_mul (Φ w) (map_star_complex (Φ w)), ← vecMul_vecMul,
          ← star_mulVec, ← dotProduct_mulVec, ← J.mulVec_mulVec, ← hu, h_comm, mulVec_smul]
    _ = star u ᵥ* ((c : E) • β).map (Φ w) ⬝ᵥ J *ᵥ u := by rw [h_form]
    _ = c * (star u ⬝ᵥ (β.map (Φ w) * J) *ᵥ u) := by
        simp [map_smul', ← dotProduct_mulVec, smul_mulVec]

/-! ### Neat levels and freeness -/

variable (n 𝔑) in
/-- The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for some form
(`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes ℓ under
`New.Variety.ratConj` equals 1. -/
def IsNeat : Prop :=
  𝔑 ≠ 0 ∧
  ∀ {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E}, IsSignedFrame x ℓ →
    x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑 → ratConj y ℓ = ℓ → y = 1

omit [Nonempty n] in
lemma IsNeat.ne_zero (h_neat : IsNeat n 𝔑) : 𝔑 ≠ 0 :=
  h_neat.1

omit [Nonempty n] in
/-- On a neat level automorphisms are trivial: if `x` is a signed frame with `ℓ`, and `y ∈ GL_n(E)`
has `x⁻¹ y x` in `levelGU n 𝔑` and fixes `ℓ` under `ratConj`, then `y = 1`. -/
lemma IsNeat.eq_one_of_mem_levelGU (h_neat : IsNeat n 𝔑) {x : GL n (𝔸f E)}
    {ℓ : Matrix n n ℂ} {y : GL n E} (hx : IsSignedFrame x ℓ)
    (h_level : x⁻¹ * toFinGL y * x ∈ levelGU n 𝔑) (hℓ : ratConj y ℓ = ℓ) : y = 1 :=
  h_neat.2 hx h_level hℓ

end New.Variety

end NeatLevel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steps E'/E of base change and commuting families of Hecke operators

This file sets up base change along an extension `E'/E` of prime degree. It records
place-by-place properties of base change `New.baseChangeGf` and of the Galois action
`New.galoisGf` on the finite adelic unitary group. It defines matching pairs of test functions at
the places above a set `S` of places. It relates operators on fixed vectors to functions on the
group through a common element of the group ring, and builds commuting families of local and
spherical Hecke operators.

## Main definitions and results

* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms: `μ (z z̄) = 1` exactly when `z` is a principal idele times a norm from `E'`.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.placesAbove E' S`: the places of `E'` above `S ∪ S̄`; `New.IsMatchingPairAbove`: matching
  pairs of functions (`New.IsMatchingPair`) at these places.
* `New.IsLocalRetraction`, `New.isLocalRetraction_ofSplitPlace`: a group `A` that is a retract of
  the finite adelic unitary group at a set `S` of places; GL_n of the completion at a split place is
  one.
* `New.exists_isHeckeFunctionRelation`: the Hecke operators of `A` and spherical operators away from
  `S` commute on the vectors fixed by the level, and their products are operators of functions.

Notions from other files:
* `New.adeleNorm`: for an extension `L/K` of number fields, the norm from the finite adeles of `L`
  to the finite adeles of `K`, as a multiplicative map.
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

/-!
## Steps, compatible CM types and matched places

* `New.CMTypeOver`: a CM type of the larger field that restricts to the given one.
* `New.kerCompNorm`: the ideles of `E'` whose norm is killed by `μ`.
-/

namespace New

/-!
## Base change and Galois action place by place

* `New.atPlace_galoisGf`, `New.atPlace_baseChangeGf`: local components;
  `New.baseChangeGf_mem_stdLevel`, `New.baseChangeGf_mem_supportedOn`: base change respects
  integrality and supports.

`g.atPlace w` is the component at `w`; `New.Gf.supportedOn n S` consists of the elements trivial
outside `S ∪ S̄`, `New.Gf.trivialOn n S` of those trivial on `S`; `New.idem S` is the indicator
adele of `S`.
-/

section BaseChangePlaces

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Gf _root_.IsGalois

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'}
  (S : Set (FinPlace E)) (g : Gf E n)

/-! ### Places above `S` and local components -/

variable {σ μ S g}

/-! ### Integrality and supports -/

/-- `g` agrees with the identity matrix after multiplication by the idempotent of `S` exactly when
its components at the places of `S` are `1`. -/
lemma idem_smul_eq_iff_mem_trivialOn : idem S • g.val.val = idem S • 1 ↔ g ∈ trivialOn n S := by
  -- Both sides say that the entries of `g` are those of the identity at every place of `S`.
  simp +contextual [Units.ext_iff, Gf.atPlace, ← ext_iff, DFunLike.ext_iff, idem_apply, apply_ite,
    ite_prop_iff_and, Matrix.one_apply]
  grind

lemma adeleMap_idem_placesAbove :
    adeleMap σ (idem (placesAbove E' S)) = idem (placesAbove E' S) := by
  -- A place `u` and its pullback under `σ` lie above the same place of `E`.
  ext1 u
  aesop (add simp [adeleMap_apply, idem_apply, placesAbove])

end BaseChangePlaces

/-!
## Operators on fixed vectors coming from one group ring element

Bookkeeping for the trace formula. For a representation `π` of `G` and a subgroup `K`,
`New.IsOperatorOf π K T f` says that the operator `T` on the `K`-fixed vectors and the function `f`
on `G` come from one element `a` of the group ring: `T` is the action of `a`, and `f` is read from
its image `New.Variety.cosetFn K a` in `ℂ[G ⧸ K]`.
-/

/-!
## Local retracts and commuting families of Hecke operators

* `New.exists_isHeckeFunctionRelation`: commuting local and spherical Hecke operators on the vectors
  fixed by the level, with the functions of their products.
* `New.exists_remaining_places`: the places not above `S ∪ S̄` are cut into those above `T ∪ T̄`,
  where the level is maximal, and the rest.
-/

section BaseChangeHeckeFamily

open _root_.LinearMap _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety

variable {E E' n W A : Type*} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W}
  {S T : Set (FinPlace E)} (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S) [Group A] (a : A →* Gf E n)
  (r : Gf E n →* A)

/-- Let `T` avoid `S ∪ S̄`, and let the level `K` be maximal at the places above `T ∪ T̄`. Then
there is a set `Y` of places of `E` with these properties. (a) The places of `E'` above `T ∪ T̄`
and those above `Y ∪ Ȳ` are disjoint. (b) Elements supported above `T ∪ T̄` lie in the
level `K` above `Y`. (c), (d) Together the places above `T` and above `Y` are the places not above
`S ∪ S̄`, as sets and as idempotents. (e) The level `K` off `S` is the maximal level above `T`
intersected with `K` above `Y`. -/
lemma exists_remaining_places (H : ∀ w ∈ T, w ∉ S ∧ star w ∉ S)
    {K : (w : FinPlace E') → Subgroup (GL n (LocField w))}
    (h_max : ∀ x : T, ∀ u ∈ placesAbove E' {x.val}, K u = localIntGL n u) :
    ∃ Y : Set (FinPlace E),
      -- (a)
      idem (placesAbove E' T) * idem (placesAbove E' Y) = 0 ∧
      -- (b)
      supportedOn n (placesAbove E' T) ≤ localLevel n (placesAbove E' Y) K ∧
      -- (c), (d) together they are the places not above `S`, as sets and as idempotents
      placesAbove E' (T ∪ Y) = (placesAbove E' S)ᶜ ∧
      idem (placesAbove E' T) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' S) ∧
      -- (e)
      localLevel n (placesAbove E' S)ᶜ K =
        localLevel n (placesAbove E' T) ⊓ localLevel n (placesAbove E' Y) K := by
  classical
  -- `Y` is the set of places outside `S`, `T` and their conjugates, so the places not above `S`
  -- are the disjoint union of those above `T` and those above `Y`.
  let Y : Set (FinPlace E) := (S ∪ T).conjClosureᶜ
  have h_mem_Y (u : FinPlace E') :
      u ∈ placesAbove E' Y ↔ u ∉ placesAbove E' S ∧ u ∉ placesAbove E' T := by
    simp only [placesAbove, Y, mem_preimage, mem_union, mem_compl_iff, star_star]
    tauto
  have h_notMem_S (u : FinPlace E') (hu : u ∈ placesAbove E' T) : u ∉ placesAbove E' S := by
    rcases hu with hu | hu
    · obtain ⟨h_not_S, h_star_not_S⟩ : u.below E ∉ S ∧ star (u.below E) ∉ S := H _ hu
      exact not_or.2 ⟨h_not_S, h_star_not_S⟩
    · obtain ⟨h_star_not_S, h_not_S⟩ :
          star (u.below E) ∉ S ∧ star (star (u.below E)) ∉ S := H _ hu
      rw [star_star] at h_not_S
      exact not_or.2 ⟨h_not_S, h_star_not_S⟩
  have h_compl : (placesAbove E' S)ᶜ = placesAbove E' T ∪ placesAbove E' Y := by
    ext u
    rw [mem_compl_iff, mem_union, h_mem_Y]
    constructor
    · intro hS
      by_cases hT : u ∈ placesAbove E' T
      · exact .inl hT
      · exact .inr ⟨hS, hT⟩
    · rintro (hT | ⟨hS, -⟩)
      · exact h_notMem_S u hT
      · exact hS
  refine ⟨Y, ?_, ?_, ?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun u ↦ ?_
    by_cases hu : u ∈ placesAbove E' T
    · simp [h_mem_Y, hu]
    · simp [hu]
  · intro g hg u hu
    obtain ⟨-, hu_T⟩ : u ∉ placesAbove E' S ∧ u ∉ placesAbove E' T := (h_mem_Y u).1 hu
    have hu_star : star u ∉ placesAbove E' T := by
      simpa [below_star, and_comm] using hu_T
    rw [mem_supportedOn.1 hg u hu_T hu_star]
    exact one_mem _
  · rw [h_compl]
    ext u
    simp only [placesAbove, mem_preimage, mem_union]
    tauto
  · rw [← idem_compl, h_compl]
    refine DFunLike.ext _ _ fun u ↦ ?_
    by_cases hu : u ∈ placesAbove E' T
    · simp [h_mem_Y, hu]
    · simp [idem_apply, hu]
  · have h_level : localLevel n (placesAbove E' T) K = localLevel n (placesAbove E' T) := by
      have hK (u : FinPlace E') (hu : u ∈ placesAbove E' T) : K u = localIntGL n u := by
        rcases hu with hu | hu
        · exact h_max ⟨u.below E, hu⟩ u (.inl rfl)
        · exact h_max ⟨star (u.below E), hu⟩ u (.inr rfl)
      ext g
      refine forall₂_congr fun u hu ↦ ?_
      rw [hK u hu]
    rw [← h_level, h_compl]
    ext g
    simp only [Subgroup.mem_inf, mem_localLevel, mem_union, or_imp, forall_and]

end BaseChangeHeckeFamily

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights, Hecke polynomials, eigenforms and the filter of most Frobenii

The automorphic side concerns functions `f` on the finite adelic points `New.Gf E n` of the definite
unitary group, with values in a complex vector space, under right translation `New.rightRegular`. At
a split place `w` (one with `star w ≠ w`), `GL n (E_w)` acts through `New.ofSplitPlace`, and
`q = New.FinPlace.q w` is the order of the residue field. We define weights and their jumps, Hecke
polynomials built from the eigenvalues of the Hecke operators `New.heckeSplit`, and eigenforms.

## Main definitions and results

* `New.Weight`, `New.jumps`: weights, and the multiset of integers attached to an embedding.
* `New.heckePoly`, `New.HasHeckePolyAt`: the polynomial made from the eigenvalues of the Hecke
  operators `New.heckeSplit`, and the statement that `f` is spherical at `w` with this polynomial.
* `New.IsEigenform`, `New.IsSphericalOff`: eigenforms at almost all places of prime norm, and at all
  split places outside a finite set and its conjugate.
* `New.HasHeckePolyAt.isMonicOfDegree`: the Hecke polynomial of a nonzero spherical eigenvector
  (`New.HasHeckePolyAt`) of rank `n` is monic of degree `n`.
* `New.mostFrobenii`: the filter. `New.mostFrobeniiAt` adds that the Frobenius element `frob` tends
  to `g`.
* `New.dense_of_mostFrobenii`: a property of most Frobenius elements holds on a dense set; hence the
  filters `New.mostFrobeniiAt` are not trivial.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.stdLevel`: The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the
  stabiliser of the standard lattice Ô^n.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility` and
`Lib.ClassField.Global.Chebotarev` for sources.
-/

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

/-!
## Coefficients and monicity of Hecke polynomials; distinct jumps

* `New.coeff_heckePoly`: the coefficients of
  `New.heckePoly q N t = ∑ j, (-1) ^ j q ^ (j choose 2) t j X ^ (N - j)`.
-/

section HeckePolyMonic

open _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset

variable {E n : Type} {M : Type} [Field E] [New.CMType E] [Fintype n]

/-- Let `f ≠ 0` be a function on the finite adelic unitary group `Gf E n`, and let `P` be its Hecke
polynomial at the split place `w` (`New.HasHeckePolyAt`). Then `P` is monic of degree
`Fintype.card n`. -/
lemma New.HasHeckePolyAt.isMonicOfDegree [DecidableEq n] {f : Gf E n → M → ℂ} (hf : f ≠ 0)
    {w : FinPlace E} {hw : star w ≠ w} {P : ℂ[X]} (hP : HasHeckePolyAt f w hw P) :
    P.IsMonicOfDegree (Fintype.card n) := by
  obtain ⟨hf_fix, t, rfl, ht⟩ := hP
  -- The zeroth Hecke operator is the identity on spherical vectors, so `t 0 = 1`.
  have ht_zero : t 0 = 1 := by
    rw [← smul_left_inj hf, ← ht 0, heckeSplit, heckeGL_zero ((mem_sphericalAt_iff hw).mp hf_fix),
      one_smul]
  simp +contextual [isMonicOfDegree_iff, natDegree_le_iff_coeff_eq_zero, not_le.mpr, ht_zero]

/-- The jumps of a weight at an embedding are distinct: the multiset `jumps κ N σ` has no
repetition. -/
lemma New.Weight.nodup_jumps {E : Type} [Field E] [CMType E] (κ : Weight E) (N : ℕ) (σ : E →+* ℂ) :
    (jumps κ N σ).Nodup := by
  -- `jumps κ N σ` is the image of `range N`; the map is injective since, for `i < j`, the jumps of
  -- index `i` and `j` differ.
  rw [jumps]
  refine (Multiset.nodup_range N).map (Function.Injective.of_lt_imp_ne fun i j hij ↦ ?_)
  -- For `i < j` the sum over `Ioo j N` is at most the sum over `Ioo i N`, while `N - 1 - j` is
  -- smaller than `N - 1 - i` in `ℤ`.
  have h_sum : ∑ h ∈ Ioo j N, κ.1 (.mk σ) h ≤ ∑ h ∈ Ioo i N, κ.1 (.mk σ) h :=
    sum_le_sum_of_subset (Ioo_subset_Ioo hij.le le_rfl)
  grind

end HeckePolyMonic

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.KillingPolynomials
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Free cocharacter weights force rank n and identify killing polynomials

A Galois representation that is only known to be killed, for most Frobenius elements (the filter
`New.mostFrobenii`), by monic polynomials of degree `n` is shown to have rank `n`, given that the
span of its image contains the diagonal matrices and that a one-parameter torus with `n` free
weights (`New.HasNoSmallRelations`) lies in the Zariski closure of a conjugate of the image of every
neighbourhood of `1`.

* `New.powMinor y m a`: a minor of order `m` of the matrix whose column `j < m` lists the entries of
  `y ^ j`. Over a field all of them vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
  dependent.
* `New.exists_factor_charpoly`: over an integrally closed domain, if these minors all vanish, a
  factor of degree less than `m` of the characteristic polynomial of `y` kills `y`.
* `New.HasNoSmallRelations.inv_scalar_on_blocks`: if these minors vanish, with `m ≤ n + 1` and `c`
  surjective, for `diagonal (T ∘ e ∘ c) * x` over the Laurent polynomials, then `n < m` and on each
  fibre of `c` the block of `x⁻¹` is a scalar matrix.
* `New.card_eq_and_charpoly_eq`: the rank is `n` and the polynomials are the characteristic
  polynomials.

Notions from other files:
* `New.Ω`: the field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is
  algebraically closed and is algebraic over `ℚ`.
* `New.HasNoSmallRelations e`: for `e : Fin n → ℤ`, distinct exponent vectors `α` of the same total
  degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`.
* `New.FrobeniusDatum E`: a place of degree one of `E` with a Frobenius element `frob` above it.
* `New.mostFrobenii E`: the filter of sets of such data that, inside every nonempty open set of
  `Gal(Ω/E)`, contain all data at almost all places whose Frobenius lies in a smaller nonempty open
  set.
* `T i`: the monomial of degree `i` in the Laurent polynomials `k[T;T⁻¹]`.

## Relation to the literature

Known result: Rank n and characteristic polynomials from Frobenius polynomial relations. Let a
continuous representation have image spanning the diagonal matrices, and let monic degree-n
polynomials kill it at most Frobenius elements. If a cocharacter with free (very different)
exponents constrains it, then its rank is n and the polynomials are its characteristic polynomials
at most Frobenius elements. This is one step inside the known construction of Galois representations
for definite unitary groups. In the literature, Frobenius polynomial relations on a dense set
determine a representation when the n-dimensional one is known and large. Related work:
Boston–Lenstra–Ribet 1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018;
Fayad–Nekovář 2019; Harris–Taylor 2001, VII.1.8.

See also `Lib.GaloisRep.Main.OddRank`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Algebra _root_.Fintype _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.ConjAct _root_.LaurentPolynomial _root_.Fin _root_.Matrix.Fin _root_.Filter

variable {k K N R S A : Type} [NormedField k] [Fintype N] [DecidableEq N] [CommRing R] [CommRing S]
  {m n : ℕ} {e : Fin n → ℤ}
  (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R] [Algebra A S]

/-- Let `y` be a square matrix over an integrally closed domain `R`. If all minors `powMinor y m a`
of its first `m` powers vanish, then `y.charpoly = p * q` with `p` of degree less than `m` and
`p(y) = 0`. -/
lemma exists_factor_charpoly [IsDomain R] [IsIntegrallyClosed R]
    (h_minor : ∀ a : Fin m → N × N, powMinor y m a = 0) :
    ∃ p q : R[X], y.charpoly = p * q ∧ p.natDegree < m ∧ p.aeval y = 0 := by
  -- Over the fraction field the first `m` powers of `y` are dependent.
  let F : Type := FractionRing R
  let z : Matrix N N F := (ofId R F).mapMatrix y
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra! h_le
    have hz_minor (a : Fin m → N × N) : powMinor z m a = 0 := by
      rw [← map_powMinor y a (ofId R F), h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ (j : ℕ) :=
      (linearIndependent_pow z).comp (castLE h_le) (castLE_injective h_le)
    exact det_eval_eq_zero_iff_not_linearIndependent.mp hz_minor
      (h_pow.of_comp (LinearEquiv.curry (R := F) (M := F) (V := N) (V₂ := N)).toLinearMap)
  -- By Gauss's lemma the minimal polynomial comes from a monic factor `p` of `y.charpoly`.
  have h_monic : (minpoly F z).Monic := minpoly.monic z.isIntegral
  have h_dvd : minpoly F z ∣ y.charpoly.map (algebraMap R F) :=
    z.minpoly_dvd_charpoly.trans (charpoly_map y (algebraMap R F)).dvd
  have h_lifts : minpoly F z ∈ lifts (algebraMap R F) := by
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F y.charpoly_monic h_dvd
    exact (mem_lifts _).mpr ⟨g, by simpa [h_monic.leadingCoeff] using hg⟩
  obtain ⟨p, hp, hp_deg, hp_monic⟩ := lifts_and_natDegree_eq_and_monic h_lifts h_monic
  obtain ⟨q, hq⟩ : p ∣ y.charpoly :=
    (map_dvd_map (algebraMap R F) (IsFractionRing.injective R F) hp_monic).mp (by rwa [hp])
  -- The image of `p(y)` over `F` is `p(z)`, a value of the minimal polynomial of `z`.
  have hz_root : (ofId R F).mapMatrix (p.aeval y) = 0 := by
    rw [← aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap F, hp, minpoly.aeval]
  exact ⟨p, q, hq, by lia, Matrix.map_injective (IsFractionRing.injective R F)
    (by simpa [ofId] using hz_root)⟩

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`,
let `x` be an invertible matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m`
of the product of the diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish,
then so do those of the product of the diagonal matrix with entries `X (c a)` and `x` over the
polynomials in the variables `X i`. -/
lemma powMinor_diagonal_X_mul_eq_zero {c : N → Fin n} (he : HasNoSmallRelations e)
    {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    (a : Fin m → N × N) :
    powMinor (diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C) m a = 0 := by
  set y : Matrix N N (MvPolynomial (Fin n) k) :=
    diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C
  -- Each entry of `y ^ j` is homogeneous of degree `j`.
  have hy (j : ℕ) : ∀ a b : N, ((y ^ j) a b).IsHomogeneous j := by
    induction j with
    | zero => simp [← totalDegree_zero_iff_isHomogeneous, Matrix.one_apply, apply_ite]
    | succ j ih =>
      simp_all [y, pow_add, mul_apply, diagonal, mul_comm (X _), isHomogeneous_C_mul_X,
        IsHomogeneous.mul, IsHomogeneous.sum]
  -- The substitution `X i ↦ T (e i)` sends the minor to zero.
  let ψ : MvPolynomial (Fin n) k →ₐ[k] k[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainAlgHom k k (Finsupp.weight e)
  have hψ_X (i : Fin n) : ψ (X i) = T (e i) := by
    simp [ψ, MvPolynomial.X, ← single_eq_monomial, Finsupp.weight_single]
  have h_subst : ψ.mapMatrix y =
      diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C := by
    ext i j
    simp [y, mul_apply, diagonal_apply, hψ_X, LaurentPolynomial.algebraMap_apply]
  have h_zero : ψ (powMinor y m a) = 0 := by rw [map_powMinor, h_subst, h_vanish a]
  -- The monomials of the minor have one degree `≤ (n + 1) ^ 2`, so by freeness the substitution
  -- keeps them apart.
  have h_hom : (powMinor y m a).IsHomogeneous (∑ i : Fin m, (i : ℕ)) := by
    -- In the Leibniz formula each product `∏ i, (y ^ i) (a (σ i))` has degree `∑ i, i`.
    rw [powMinor, det_apply']
    refine IsHomogeneous.sum (h := fun σ _ ↦ ?_)
    rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)]
    exact (IsHomogeneous.prod (h := fun (i : Fin m) _ ↦ hy i (a (σ i)).fst (a (σ i)).snd)).C_mul _
  have h_deg : ∑ i : Fin m, (i : ℕ) ≤ (n + 1) ^ 2 := by
    grw [isLt, ← hm_le]
    simp [sq]
  have h_inj : Set.InjOn (Finsupp.weight e) (powMinor y m a).support :=
    (he (∑ i : Fin m, (i : ℕ)) h_deg).mono
      ((homogeneousSubmodule_eq_finsupp_supported (Fin n) k (∑ i : Fin m, (i : ℕ))).le h_hom)
  -- As `ψ` is injective on the monomials of the minor, the minor is zero.
  have h_support : (ψ (powMinor y m a)).coeff.support =
      (powMinor y m a).support.image (Finsupp.weight e) :=
    Finsupp.mapDomain_support_of_injOn _ h_inj
  rw [h_zero] at h_support
  simpa using h_support.symm

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`
be onto, let `x` be an invertible matrix over `k`, let `m ≤ n + 1`, and let `y` be the product, over
the Laurent polynomials `k[T;T⁻¹]`, of the diagonal matrix with entries `T (e (c a))` and `x`.
Suppose every `powMinor y m a` vanishes, where `powMinor y m a` is the `m × m` minor at rows
`a 0, …, a (m - 1)` of the matrix with rows indexed by `N × N` whose column `j < m` lists the
entries of `y ^ j`. Then `n < m`, and for `a ≠ b` with `c a = c b` the inverse `x⁻¹` has entry `0`
at `(a, b)` and equal entries at `(a, a)` and `(b, b)`. -/
lemma HasNoSmallRelations.inv_scalar_on_blocks {c : N → Fin n} (he : HasNoSmallRelations e)
    (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m ∧
      ∀ {a b : N}, c a = c b → a ≠ b → x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b := by
  -- Replace `T (e i)` by variables `X i`. The minors still vanish, so a factor `p` of the
  -- characteristic polynomial of the resulting matrix `y` has degree `< m` and kills `y`.
  -- Its constant term is divisible by every `X i`, which forces the degree `n` and the monomial
  -- `∏ i, X i`; the coefficient of this monomial in `p(y) x⁻¹ = 0` gives the entries of `x⁻¹`.
  let y : Matrix N N (MvPolynomial (Fin n) k) :=
    diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C
  obtain ⟨p, q, hq, hp_deg, hp_root⟩ :=
    exists_factor_charpoly y (powMinor_diagonal_X_mul_eq_zero he hm_le h_vanish)
  -- As `det y ≠ 0`, the constant term of `p` contains a monomial `α`.
  have h_det : y.det ≠ 0 := by simpa [y, prod_eq_zero_iff] using (x.map _).det_ne_zero
  obtain ⟨hp_const, hq_const⟩ : p.coeff 0 ≠ 0 ∧ q.coeff 0 ≠ 0 := by
    simpa [det_eq_sign_charpoly_coeff, hq] using h_det
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hp_const
  -- In its own variable and the `X i` together, `y.charpoly` has total degree at most `card N`,
  -- its degree in its own variable.
  have h_total : ((optionEquivLeft k (Fin n)).symm y.charpoly).totalDegree ≤ card N := by
    simp [charpoly, det_apply, y, charmatrix, diagonal_apply, apply_ite]
    -- In the Leibniz formula each of the `card N` factors has total degree at most one.
    show MvPolynomial.totalDegree (∑ σ : Equiv.Perm N, Equiv.Perm.sign σ • ∏ i : N,
        ((if σ i = i then MvPolynomial.X none else 0) -
          MvPolynomial.X (some (c (σ i))) * MvPolynomial.C ((x : Matrix N N k) (σ i) i))) ≤ card N
    grw (transparency := .default) [totalDegree_finsetSum, totalDegree_smul_le,
      totalDegree_finsetProd, totalDegree_sub, totalDegree_mul]
    simp [ite_apply, apply_ite]
  set Φ : (MvPolynomial (Fin n) k)[X] ≃ₐ[k] MvPolynomial (Option (Fin n)) k :=
    (optionEquivLeft k (Fin n)).symm with hΦ
  have hp_ne : Φ p ≠ 0 := by aesop
  have hq_ne : Φ q ≠ 0 := by aesop
  -- Total degrees add, that of `α` is at most that of `p`, and that of `q` is at least
  -- `q.natDegree`; so `α` has degree at most `p.natDegree`.
  have hα_p : ∑ i, α i ≤ (Φ p).totalDegree := calc
    ∑ i, α i ≤ (p.coeff 0).totalDegree := by
      simpa [α.sum_fintype] using le_totalDegree (mem_support_iff.mpr hα)
    _ ≤ (Φ p).totalDegree := by
      simpa [hΦ] using totalDegree_coeff_optionEquivLeft_le (p := Φ p) (i := 0)
  have hq_le : q.natDegree ≤ (Φ q).totalDegree := by
    simpa [hΦ, ← natDegree_optionEquivLeft] using degreeOf_le_totalDegree (Φ q) none
  have hα_le : ∑ i, α i ≤ p.natDegree := by
    have h_add : (Φ p).totalDegree + (Φ q).totalDegree ≤ p.natDegree + q.natDegree := by
      rw [← totalDegree_mul_of_isDomain hp_ne hq_ne, ← map_mul, ← hq]
      grw [h_total, ← y.charpoly_natDegree_eq_dim, hq, natDegree_mul_le]
    lia
  -- Write `0 = p(y) = y * (r(y) * y + p₁) + p₀` with `r = p.divX.divX`. Row `a` of `y` is
  -- divisible by `X (c a)`, so `p₀` is, and every variable occurs in `α`.
  have hp_split : p = Polynomial.X * (p.divX.divX * Polynomial.X + Polynomial.C (p.divX.coeff 0)) +
      Polynomial.C (p.coeff 0) := by rw [p.divX.divX_mul_X_add, p.X_mul_divX_add]
  have hα_pos : 1 ≤ ⇑α := by
    refine hc.forall.mpr fun a ↦ Nat.pos_of_ne_zero fun hα_zero ↦ hα ?_
    -- If `α` missed the variable `X (c a)`, only `p₀` would contribute to the coefficient of `α`.
    have h_coeff : ((p.aeval y) a a).coeff α = 0 := by simp [hp_root]
    rw [hp_split] at h_coeff
    simpa [y, algebraMap, comp_def, mul_assoc, coeff_X_mul', hα_zero] using h_coeff
  -- Now `n ≤ ∑ i, α i ≤ p.natDegree < m ≤ n + 1`, so each variable occurs once.
  have h_card : n ≤ ∑ i, α i := by simpa using sum_mono hα_pos
  have hα_one : ⇑α = 1 := by
    by_contra h_ne
    have : n < ∑ i, α i := by simpa using sum_strictMono (hα_pos.lt_of_ne' h_ne)
    lia
  refine ⟨by lia, fun {a b} hab hne ↦ ?_⟩
  -- The entry `(a, b)` of `y * r(y) * y * x⁻¹` is divisible by `X (c a) * X (c b)`, so it does not
  -- contain `α` if `c a = c b`; the term `y * p₁ * x⁻¹` is diagonal and depends only on `c a`;
  -- the last term is `p₀ * x⁻¹`, and `α` occurs in `p₀`.
  have h_entry (a b : N) : ((p.aeval y * (x : Matrix N N k)⁻¹.map MvPolynomial.C :
      Matrix N N (MvPolynomial (Fin n) k)) a b).coeff α = 0 := by simp [hp_root]
  rw [hp_split] at h_entry
  -- Two passes normalize the coefficient equation (they use `mul_assoc` in opposite directions);
  -- its normal form is unreadable, so the three entries used are stated just below.
  simp [y, add_mul, mul_add, algebraMap, map_add, comp_def, mul_assoc, coeff_X_mul'] at h_entry
  simp [← mul_assoc, coeff_mul_X', mul_comm (p.coeff _), hα_one] at h_entry
  have h_ab : (x : Matrix N N k)⁻¹ a b = 0 ∨ (p.coeff 0).coeff α = 0 := by
    simpa [hab, hne] using h_entry a b
  have h_diag (a' : N) (ha' : c a' = c b) : (MvPolynomial.X (c b) * p.coeff 1).coeff α +
      (x : Matrix N N k)⁻¹ a' a' * (p.coeff 0).coeff α = 0 := by
    simpa [ha'] using h_entry a' a'
  rw [Matrix.coe_units_inv]
  exact ⟨h_ab.resolve_right hα,
    mul_right_cancel₀ hα (by linear_combination h_diag a hab - h_diag b rfl)⟩

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then `n < m`. -/
lemma HasNoSmallRelations.lt_of_powMinor_eq_zero {c : N → Fin n}
    (he : HasNoSmallRelations e) (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m :=
  (he.inv_scalar_on_blocks hc hm_le h_vanish).left

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then for `a ≠ b` with
`c a = c b` the inverse `x⁻¹` has entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`.
-/
lemma HasNoSmallRelations.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero {c : N → Fin n}
    (he : HasNoSmallRelations e) (hc : Surjective c) {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    {a b : N} (hab : c a = c b) (hne : a ≠ b) : x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b :=
  (he.inv_scalar_on_blocks hc hm_le h_vanish).2 hab hne

/-- If a nonzero polynomial `p` of degree less than `m` kills the matrix `M` over `K`, then all
minors `powMinor (φ M) m a` vanish, for any `K`-algebra map `φ` into the matrices over `k`. -/
lemma powMinor_eq_zero_of_aeval_eq_zero (φ : Matrix N N K →ₐ[K] Matrix N N k)
    {M : Matrix N N K} {p : K[X]} (hp : p ≠ 0) (h_root : p.aeval M = 0)
    (h_deg : p.natDegree < m) : powMinor (φ M) m = 0 := by
  -- The coefficients of `p` give a relation among the first `m` powers of `φ M`.
  have h_sum : ∑ i : Fin m, p.coeff i • φ M ^ (i : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i • φ M ^ i), ← aeval_eq_sum_range' h_deg,
      aeval_algHom_apply, h_root, map_zero]
  have h_dep : ¬LinearIndependent K fun i : Fin m ↦ uncurry (φ M ^ (i : ℕ)) := by
    refine not_linearIndependent_iff.mpr
      ⟨fun i ↦ p.coeff i, funext fun ⟨a, b⟩ ↦ ?_, ⟨p.natDegree, h_deg⟩, by simpa using hp⟩
    simpa [uncurry, Matrix.sum_apply] using congrFun₂ h_sum a b
  exact funext (det_eval_eq_zero_iff_not_linearIndependent.mpr fun h_ind ↦
    h_dep (h_ind.restrict_scalars' K))

/-- Let `N` have `n ≥ 1` elements and let a monic polynomial `P` of degree `n` kill the matrix `M`
over `K`. If some minor `powMinor (φ M) n a` is nonzero, for a `K`-algebra map `φ` into the
matrices over `k`, then `P` is the characteristic polynomial of `M`: otherwise `M.charpoly - P`
would be a nonzero polynomial of degree less than `n` that kills `M`. -/
lemma charpoly_eq_of_powMinor_ne_zero [NeZero n] (φ : Matrix N N K →ₐ[K] Matrix N N k)
    (hN : card N = n) {M : Matrix N N K} {P : K[X]} (h_root : P.aeval M = 0)
    (h_monic : P.IsMonicOfDegree n) (h_minor : powMinor (φ M) n ≠ 0) : M.charpoly = P := by
  have h_char : M.charpoly.IsMonicOfDegree n :=
    ⟨by rw [charpoly_natDegree_eq_dim, hN], charpoly_monic M⟩
  by_contra hne
  have h_sub_root : (M.charpoly - P).aeval M = 0 := by simp [h_root, aeval_self_charpoly]
  exact h_minor (powMinor_eq_zero_of_aeval_eq_zero φ (sub_ne_zero.mpr hne) h_sub_root
    (h_char.natDegree_sub_lt NeZero.out h_monic))

/-- Free weights `e : Fin n → ℤ` are pairwise distinct: apply freeness to the exponent vectors of
degree one. -/
lemma HasNoSmallRelations.injective (he : HasNoSmallRelations e) : e.Injective := by
  intro i j h_eq
  have h_deg (i : Fin n) : Finsupp.single i 1 ∈ {α : Fin n →₀ ℕ | Finsupp.degree α = 1} := by simp
  exact Finsupp.single_left_injective one_ne_zero
    (he 1 (Nat.one_le_pow 2 (n + 1) n.succ_pos) (h_deg i) (h_deg j)
      (by simpa [Finsupp.weight_single] using h_eq))

/-- Let `e : Fin n → ℤ` be injective, `κ : N → ℤ` and `l : Fin n → N` with `κ (l i) = e i`. If all
minors of order `n + 1` of the first `n + 1` powers of the diagonal matrix with entries `T (κ j)`
vanish, then every `κ j` is one of the `e i`: otherwise the minor at the diagonal places
`j, l 0, …, l (n - 1)` would be a Vandermonde determinant of distinct monomials. -/
lemma exists_eq_of_powMinor_diagonal_eq_zero (he_inj : e.Injective) {κ : N → ℤ}
    {l : Fin n → N} (hl : ∀ i : Fin n, κ (l i) = e i)
    (h_minor : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) : Matrix N N k[T;T⁻¹]) (n + 1) a = 0)
    (j : N) : ∃ i : Fin n, e i = κ j := by
  let a : Fin (n + 1) → N := cons j l
  obtain ⟨i, i', h_T_eq, h_ne⟩ : ∃ i i', (T (κ (a i)) : k[T;T⁻¹]) = T (κ (a i')) ∧ i ≠ i' := by
    apply det_vandermonde_eq_zero_iff.mp
    simpa [powMinor, diagonal_pow, flip_def, uncurry, vandermonde, comp_def] using
      h_minor (Function.diag ∘ a)
  -- `T` is unfolded to compare monomials; `single_eq_C_mul_T` would fold it back, a loop.
  have hκ_eq : κ (a i) = κ (a i') := by
    simpa [T, AddMonoidAlgebra.single_inj, -single_eq_C_mul_T] using h_T_eq
  -- The equal weights are at `j` and some `l i`, or at two `l i`, which `e` injective rules out.
  cases i using Fin.cases <;> cases i' using Fin.cases
  case zero.zero => exact absurd rfl h_ne
  case zero.succ i' => exact ⟨i', by simpa [a, hl] using hκ_eq.symm⟩
  case succ.zero i => exact ⟨i, by simpa [a, hl] using hκ_eq⟩
  case succ.succ i i' =>
    have h_e_eq : e i = e i' := by simpa [a, hl] using hκ_eq
    exact absurd (congrArg Fin.succ (he_inj h_e_eq)) h_ne

/-- Let `Q` be an invertible matrix over `k`, let `φ` send a matrix `M` over `K` to `Q * M * Q⁻¹`
over `k`, and let the `K`-subspace `V` contain every diagonal matrix. Then the matrices `φ x`,
`x ∈ V`, do not all have entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`: for the
diagonal units `Eₜₜ` this would make each `Q a t * Q⁻¹ t a` zero, while their sum over `t` is
`1`. -/
lemma not_forall_conj_entries_of_diagonal_mem (Q : GL N k)
    {φ : Matrix N N K →ₐ[K] Matrix N N k}
    (hφ : ∀ M : Matrix N N K,
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹))
    {V : Submodule K (Matrix N N K)} (h_diag : ∀ v : N → K, diagonal v ∈ V) (a b : N) :
    ¬∀ x ∈ V, φ x a b = 0 ∧ φ x a a = φ x b b := by
  intro h_block
  have h_unit (t : N) : Q a t * (Q : Matrix N N k)⁻¹ t a = 0 := by
    obtain ⟨h_off, h_diag_eq⟩ := h_block (diagonal (Pi.single t 1)) (h_diag (Pi.single t 1))
    have h_off' : (Q : Matrix N N k) a t = 0 ∨ (Q : Matrix N N k)⁻¹ t b = 0 := by
      simpa [hφ, mul_apply, diagonal, apply_ite, Pi.single_apply] using h_off
    have h_diag' : (Q : Matrix N N k) a t * (Q : Matrix N N k)⁻¹ t a =
        (Q : Matrix N N k) b t * (Q : Matrix N N k)⁻¹ t b := by
      simpa [hφ, mul_apply, diagonal, apply_ite, Pi.single_apply] using h_diag_eq
    rcases h_off' with h_Q | h_Qinv
    · rw [h_Q, zero_mul]
    · rw [h_diag', h_Qinv, mul_zero]
  simpa [mul_apply, h_unit] using congrFun₂ Q.val_inv a a

/-- Let `E` be a number field inside `Ω` (`EmbeddedNumberField E`), and let `p` be a property of the
elements of `Gal(Ω/E)`. If every nonempty open set `V` contains a nonempty open set on which `p`
holds, then `p` holds at the Frobenius elements of most Frobenius data. -/
lemma eventually_mostFrobenii_of_open {E : Type} [Field E] [EmbeddedNumberField E]
    {p : Gal(Ω/E) → Prop}
    (h : ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty →
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧ ∀ g ∈ O, p g) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, p y.frob := by
  intro V hV hV_ne
  obtain ⟨O, hOV, hO, hO_ne, h_O⟩ := h V hV hV_ne
  refine ⟨O, hOV, hO, hO_ne, .of_forall ?_⟩
  rintro - - s - - - hs_O
  exact h_O s hs_O

/-- Let `e : Fin n → ℤ` be injective and let every `e i` be a value of `κ : N → ℤ`. If all minors
of order `n + 1` of the powers of `diagonal (T ∘ κ)` vanish, then `κ = e ∘ c` for an onto `c`. -/
lemma exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero (he_inj : e.Injective)
    {κ : N → ℤ} (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_minor : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) : Matrix N N k[T;T⁻¹]) (n + 1) a = 0) :
    ∃ c : N → Fin n, Surjective c ∧ e ∘ c = κ := by
  choose l hl using hκ
  choose c hc using exists_eq_of_powMinor_diagonal_eq_zero he_inj hl h_minor
  exact ⟨c, fun i ↦ ⟨l i, he_inj ((hc (l i)).trans (hl i))⟩, funext hc⟩

omit [Fintype N] [DecidableEq N] in
/-- The matrix of variables `X (i, j)`, evaluated at the entries of a matrix `M` over `k`, is
`M`. -/
lemma mvPolynomialX_map_eval_uncurry (M : Matrix N N k) :
    (mvPolynomialX N N k).map (MvPolynomial.eval (uncurry M)) = M :=
  mvPolynomialX_map_eval₂ (RingHom.id k) M

omit [Fintype N] [DecidableEq N] in
/-- The matrix of variables `X (i, j)`, evaluated at the entries of a matrix `M` over a
`k`-algebra `S`, is `M`. -/
lemma mvPolynomialX_map_aeval_uncurry {S : Type} [CommRing S] [Algebra k S]
    (M : Matrix N N S) : (mvPolynomialX N N k).map (MvPolynomial.aeval (uncurry M)) = M :=
  mvPolynomialX_map_eval₂ (algebraMap k S) M

/-- Let `E` be a number field inside `Ω`, a fixed algebraic closure of `ℚ`, let `r` be a continuous
representation of `Gal(Ω/E)` on `K ^ N`, and let `k` be a normed field over `K`. Suppose:
* the span of the image of `r` contains every diagonal matrix;
* for most Frobenius data `v` (the filter `mostFrobenii E`) the polynomial `P v` is monic of degree
  `n ≥ 1` and kills `r v.frob`;
* the free integers `e i` (`HasNoSmallRelations e`: distinct exponent vectors of one total degree at
  most `(n + 1) ^ 2` have distinct weights) all occur among the integers `κ j`;
* for an invertible matrix `Q` over `k`, every polynomial in the entries that vanishes at `Q * r g`
  for all `g` near `1` also vanishes at `diagonal (T ∘ κ) * Q` over `k[T;T⁻¹]`.

Then `N` has `n` elements and `P v` is the characteristic polynomial of `r v.frob` for most
Frobenius data `v`. -/
lemma card_eq_and_charpoly_eq [NeZero n] {E : Type} [Field E] [NumberField E] [Algebra E Ω]
    (r : Gal(Ω/E) →* GL N K) (hr : Continuous r)
    (h_span : ∀ v : N → K, diagonal v ∈ span K (Set.range fun g : Gal(Ω/E) ↦ (r g : Matrix N N K)))
    {P : FrobeniusDatum E → K[X]}
    (hP : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E,
      (P v).aeval (r v.frob : Matrix N N K) = 0 ∧ (P v).IsMonicOfDegree n)
    (Q : GL N k) (κ : N → ℤ) (he : HasNoSmallRelations e) (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g : Gal(Ω/E) in nhds 1,
        h.aeval ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k)).uncurry = 0) →
      h.aeval (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0) :
    Fintype.card N = n ∧
      ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, (r v.frob : Matrix N N K).charpoly = P v := by
  -- Work with the conjugate `φ (r g) = Q * r g * Q⁻¹` over `k` and the minors of its powers.
  let φ : Matrix N N K →ₐ[K] Matrix N N k :=
    (MulSemiringAction.toAlgHom K (Matrix N N k) (toConjAct Q)).comp (ofId K k).mapMatrix
  have h_φ (M : Matrix N N K) :
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹) := by
    simp [φ, units_smul_def, mul_assoc, ofId]
  let ρ (g : Gal(Ω/E)) : GL N k := Units.map φ (r g)
  have h_closed (m : ℕ) : IsClosed {g : Gal(Ω/E) | powMinor (φ (r g)) m = 0} := by
    refine isClosed_eq ?_ continuous_zero
    simp only [h_φ]
    fun_prop [flip]
  -- Minors that vanish near `x` vanish on the translate of the torus: apply `h_torus` to the
  -- polynomial `Y ↦ powMinor (Y * Q⁻¹ * ρ x) m a`.
  have h_near {m : ℕ} (x : Gal(Ω/E)) (h : ∀ᶠ g : Gal(Ω/E) in nhds x, powMinor (φ (r g)) m = 0)
      (a : Fin m → N × N) :
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) m a = 0 := by
    set M : Matrix N N (MvPolynomial (N × N) k) :=
      mvPolynomialX N N k * ((Q⁻¹ * ρ x : GL N k) : Matrix N N k).map MvPolynomial.C
    rw [← map_mul_right_nhds_one x, eventually_map] at h
    have h_poly : (powMinor M m a).aeval
        (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0 :=
      h_torus (powMinor M m a) <| h.mono fun g hg ↦ by
        simpa [M, φ, ρ, mvPolynomialX_map_eval_uncurry, units_smul_def, mul_assoc, ofId,
          comp_def] using congrFun hg a
    simp only [M, map_powMinor, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map, comp_def,
      mvPolynomialX_map_aeval_uncurry, MvPolynomial.aeval_C] at h_poly
    simpa [mul_assoc, ← Matrix.map_mul, LaurentPolynomial.algebraMap_apply, comp_def] using h_poly
  -- The minors of order `n + 1` vanish at most Frobenius elements, hence everywhere.
  have h_all (g : Gal(Ω/E)) : powMinor (φ (r g)) (n + 1) = 0 := by
    refine (h_closed (n + 1)).closure_subset (dense_of_mostFrobenii (hP.mono ?_) g)
    intro v ⟨h_root, h_monic⟩
    have h_deg : (P v).natDegree < n + 1 := by simp [h_monic.natDegree_eq]
    exact powMinor_eq_zero_of_aeval_eq_zero φ h_monic.ne_zero h_root h_deg
  have h_top (x : Gal(Ω/E)) : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) (n + 1) a = 0 :=
    h_near x (.of_forall h_all)
  -- The weights `κ` are exactly the `e i`: write `κ = e ∘ c` with `c` onto.
  obtain ⟨c, hc_surj, rfl⟩ := exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero
    (HasNoSmallRelations.injective he) hκ fun a ↦ by simpa [ρ] using h_top 1 a
  -- If `c a = c b` with `a ≠ b`, then by
  -- `HasNoSmallRelations.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero` all `φ (r g)`, and so all
  -- elements of their span, have entry `0` at `(a, b)` and equal entries at `(a, a)`, `(b, b)`.
  have hc_inj : Injective c := by
    intro a b hab
    by_contra hne
    refine not_forall_conj_entries_of_diagonal_mem Q h_φ h_span a b fun x hx ↦ ?_
    refine span_induction (p := fun x _ ↦ φ x a b = 0 ∧ φ x a a = φ x b b) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      simpa [ρ] using
        he.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero hc_surj le_rfl (h_top g⁻¹) hab hne
    all_goals simp +contextual
  have hN : card N = n := by simpa using card_of_bijective ⟨hc_inj, hc_surj⟩
  -- The minors of order `n` do not all vanish on a nonempty open set `V`, since
  -- `HasNoSmallRelations.lt_of_powMinor_eq_zero` would give `n < n`; so `V` meets the open set
  -- where they do not.
  have h_most : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, powMinor (φ (r v.frob)) n ≠ 0 := by
    refine eventually_mostFrobenii_of_open (p := fun g ↦ powMinor (φ (r g)) n ≠ 0) ?_
    rintro V hV ⟨x, hx⟩
    set Z : Set Gal(Ω/E) := {g | powMinor (φ (r g)) n = 0}
    have hV_not_sub : ¬V ⊆ Z := fun h_sub ↦ lt_irrefl n <| he.lt_of_powMinor_eq_zero hc_surj
      n.le_succ (h_near x (mem_nhds_iff.mpr ⟨V, h_sub, hV, hx⟩))
    exact ⟨V \ Z, Set.sdiff_subset, hV.sdiff (h_closed n), Set.sdiff_nonempty.mpr hV_not_sub,
      fun _ ⟨_, hg_Z⟩ ↦ hg_Z⟩
  refine ⟨hN, ?_⟩
  filter_upwards [hP, h_most] with v ⟨h_root, h_monic⟩ hv
  exact charpoly_eq_of_powMinor_ne_zero φ hN h_root h_monic hv

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spanning criteria, limits of traces and pseudorepresentations

This file gives a criterion for the image of a lattice to span the matrix algebra over the
coefficient ring `O`, using a tame pair with incongruent eigenvalues. It studies uniform
approximation of eigensystems through `New.IsApproximatingMonoid`, and Newton's identities through
`New.newtonPoly`. It proves that over an algebraically closed field of characteristic `0`, a
function obeying every polynomial identity among traces is the trace of a representation. It also
proves that a limit of traces of continuous representations is such a trace.

## Main definitions and results

* `New.exists_rep_of_trace_identities`: over an algebraically closed field of characteristic `0`, a
  function on `G` that obeys every polynomial identity among traces of homomorphisms `G → GL n k` is
  the trace of such a homomorphism with non-degenerate trace form (`New.IsTraceNondeg`).
* `New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace`: a limit, in the sense of
  `IsApproximatingMonoid` (uniform approximation by linear combinations), of traces of continuous
  representations is the trace of a continuous representation.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.
* `New.Selmer.IsLatticeIn`: an `O`-valued representation `u` is conjugate in `GL n ℚ̄_ℓ` to a given
  ℓ-adic representation `r`.

## Relation to the literature

Known result: a function obeying the trace identities is the trace of a representation
(pseudocharacters), and the lattice stable under a family spanning the matrix algebra is unique up
to scalars. Here all polynomial identities among traces are assumed, not only the Frobenius
identity, so no invariant theory is needed.
Semisimple means a non-degenerate trace form on the span of the image, in characteristic 0. The file
also proves that a limit of traces of continuous representations is the trace of a continuous
representation. Source: R. Taylor, Galois representations associated to Siegel modular forms of low
weight, Duke Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et
pseudo-caractères, J. Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

See also `Lib.GaloisRep.WeightCongruence`.
-/

noncomputable section

/-!
## A spanning criterion from a tame pair with incongruent eigenvalues

A criterion for residual absolute irreducibility, in the strong form that the image of the group
spans the matrix algebra over the coefficient ring
(`New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj`). In the application `γ` and `φ`
come from tame inertia and Frobenius at an auxiliary place. A spanning family has an absolutely
irreducible reduction (`New.Selmer.eq_bot_or_eq_top_of_span_eq_top`), and its stable lattice is
unique up to scalars (`New.Selmer.exists_eq_smul_of_conj_eq`).
-/

/-!
## Uniform approximation of eigensystems and pseudorepresentations

* `New.IsApproximatingMonoid`: a closed submonoid of pairs of a value and a family of values, in
  which each value is a uniform limit of linear combinations of the family.
* `New.exists_isApproximatingMonoid_of_mem_uniformClosure`: an eigenfunction in the closure of the
  span of eigenfunctions of operators that do not increase the sup norm gives such an approximation
  of its eigenvalues.
-/

section Pseudorepresentation

open _root_.Filter _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.Metric _root_.GRHReadable.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Ideal.Quotient _root_.LinearMap _root_.Module _root_.Matrix.Module _root_.IsAlgClosed _root_.IsUniformAddGroup

namespace New

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] [DecidableEq n]

/-- For a set `S` of functions `ι → K`, `K` a normed field, the closure of the `K`-span of `S` in
the topology of uniform convergence. -/
def uniformClosure (S : Set (ι → K)) : Submodule K (ι → K) :=
  (topologicalClosure (M := UniformFun ι K) (span K S) :)

variable {S : Set (ι → K)} {f : ι → K}

/-- A function lies in the uniform closure of the span of `S` exactly when, for every `ε > 0`, some
element of the span is within `ε` of it at all points. -/
lemma mem_uniformClosure :
    f ∈ uniformClosure S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ span K S, ∀ x : ι, ‖f x - g x‖ ≤ ε := by
  -- The closure in `UniformFun ι K`, read through the basis of entourages `‖a - b‖ ≤ ε`.
  simpa [dist_eq_norm] using!
    mem_closure_iff_nhds_basis (UniformFun.hasBasis_nhds_of_basis _ _ f uniformity_basis_dist_le)

/-- Approximation of a submonoid `N` of pairs `(t, φ)`, with `t` in `K` and `φ` a family indexed by
pairs `(η, i)` with `i < s η`. The set `N` is closed. As `η > 0` tends to `0`, the sum over `i` of
`c η i * φ (η, i)` tends to `t`, uniformly over `(t, φ) ∈ N`. -/
def IsApproximatingMonoid (s : Set.Ioi (0 : ℝ) → ℕ) (c : ∀ η : Set.Ioi (0 : ℝ), Fin (s η) → K)
    (N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K))) :
    Prop :=
  IsClosed N.carrier ∧
  TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
    (fun p : N ↦ p.val.fst) atBot

/-- The monoid `N` of an approximation `New.IsApproximatingMonoid s c N` is closed. -/
lemma IsApproximatingMonoid.isClosed_carrier {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) : IsClosed N.carrier :=
  And.left h_apx

/-- In an approximation `New.IsApproximatingMonoid s c N`, the sum over `i` of
`c η i * p.val.snd (η, i)` tends to `p.val.fst` as `η > 0` tends to `0`, uniformly over `p ∈ N`. -/
lemma IsApproximatingMonoid.tendstoUniformly {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) :
    TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
      (fun p : N ↦ p.val.fst) atBot :=
  And.right h_apx

/-- Let `S` be a set of functions `ι → K`, with `K` a normed field, and let `f ≠ 0` lie in the
closure of the `K`-span of `S` for uniform convergence. Then there exist `s : (η > 0) → ℕ`,
coefficients `c η i ∈ K`, a closed submonoid `N` of pairs `(t, φ)` (with `t ∈ K` and `φ` a family
indexed by pairs `(η, i)`, `i < s η`) such that `∑_i c η i * φ (η, i) → t` as `η → 0` uniformly on
`N`, and functions `y (η, i)` in `S`, with the following property. If a linear operator that does
not increase the sup norm has `f` as eigenfunction with eigenvalue `t` and each `y (η, i)` as
eigenfunction with eigenvalue `φ (η, i)`, then `(t, φ) ∈ N`. -/
lemma exists_isApproximatingMonoid_of_mem_uniformClosure (hf : f ≠ 0)
    (hf_mem : f ∈ uniformClosure S) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K)
        (N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))),
      IsApproximatingMonoid s c N ∧
      ∃ y : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → S,
        ∀ p : K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K),
        (∃ T : End K (ι → K),
          -- (a) `T` is a contraction for the supremum norm
          (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
          -- (b) `f` and the `y i` are eigenvectors, with eigenvalues `p.fst` and `p.snd i`
          T f = p.fst • f ∧
          ∀ i : (η : Set.Ioi (0 : ℝ)) × Fin (s η), T (y i) = p.snd i • y i) →
        p ∈ N := by
  -- Normalise `f z = 1` and approximate `f` within `η` by a combination of vectors of `S`. A
  -- contraction `T` keeps the error `≤ η`; evaluating at `z` puts the eigenvalue at `f` within
  -- `η` of a combination of the other eigenvalues. The bound passes to the closure of the monoid
  -- `N` of such eigenvalue systems.
  obtain ⟨z, hz : f z ≠ 0⟩ := Function.ne_iff.mp hf
  have h_approx (η : Set.Ioi (0 : ℝ)) : ∃ (m : ℕ) (a : Fin m → K) (y : Fin m → S),
      ∀ w : ι, ‖((f z)⁻¹ • f - ∑ j, a j • (y j).val) w‖ ≤ η := by
    simpa [mem_span_set'] using mem_uniformClosure.1 (smul_mem _ (f z)⁻¹ hf_mem) η η.prop
  choose s a y hy using h_approx
  -- `N`: the eigenvalue systems of contractions with eigenvectors `f` and all `y η j`.
  let N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K)) :=
    { carrier := {p | ∃ T : End K (ι → K),
        (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
        T f = p.fst • f ∧ ∀ i, T (y i.fst i.snd) = p.snd i • y i.fst i.snd}
      mul_mem' := by
        rintro p p' ⟨T, hT_le, hT_f, hT_y⟩ ⟨T', hT'_le, hT'_f, hT'_y⟩
        exact ⟨T' * T, fun g r hg x ↦ hT'_le _ _ (hT_le g r hg) x,
          by simp [hT_f, hT'_f, mul_smul], fun i ↦ by simp [hT_y, hT'_y, mul_smul]⟩
      one_mem' := ⟨1, by simp⟩ }
  -- Evaluating at `z` the image under `T` of the approximation of `f / f z`.
  have h_dist (η : Set.Ioi (0 : ℝ)) :
      ∀ p ∈ N, dist p.fst (∑ j, a η j * (y η j).val z * p.snd ⟨η, j⟩) ≤ η := by
    rintro p ⟨T, hT, hTf, hTy⟩
    have h_bound : ‖T ((f z)⁻¹ • f - ∑ j, a η j • (y η j).val) z‖ ≤ η := hT _ _ (hy η) z
    simpa [hTy ⟨η, _⟩, hTf, hz, ← dist_eq_norm, mul_comm, ← mul_assoc] using h_bound
  refine ⟨s, fun η j ↦ a η j * (y η j).val z, N.topologicalClosure,
    ⟨isClosed_closure, tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩, fun i ↦ y i.fst i.snd,
    subset_closure⟩
  filter_upwards [eventually_lt_atBot (⟨ε, hε⟩ : Set.Ioi (0 : ℝ))] with η hη p
  exact (le_on_closure (h_dist η) (by fun_prop) (by fun_prop) p.prop).trans_lt hη

/-- Given `New.IsApproximatingMonoid s c N`, let `B` be a polynomial in the variables `ι`, and let
`f p x` be elements of `N`. Then the sum over `i` of `c η i` times the value of `B` at the `(η, i)`
components of the `f p x` tends to the value of `B` at their first components, uniformly in `p`. -/
lemma IsApproximatingMonoid.tendstoUniformly_eval {P : Type*} {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (B : MvPolynomial ι K) (f : P → ι → N) :
    TendstoUniformly
      (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
        ∑ i : Fin (s η), c η i * B.eval fun x : ι ↦ (f p x).val.snd ⟨η, i⟩)
      (fun p : P ↦ B.eval fun x : ι ↦ (f p x).val.fst) atBot := by
  induction B using MvPolynomial.induction_on' with
  | monomial m a =>
    -- the monomial `m` is evaluated at a product of points of the monoid `N`; scale by `a`
    have h_prod : TendstoUniformly
        (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
          ∑ i : Fin (s η), c η i * (m.prod fun x e ↦ f p x ^ e).val.snd ⟨η, i⟩)
        (fun p : P ↦ (m.prod fun x e ↦ f p x ^ e).val.fst) atBot :=
      h_apx.tendstoUniformly.comp fun p ↦ m.prod fun x e ↦ f p x ^ e
    simpa [mul_left_comm, eval_monomial, Finsupp.prod, Function.comp_def, Prod.snd_prod, mul_sum,
      Prod.fst_prod] using (uniformContinuous_mul_left' a).comp_tendstoUniformly h_prod
  | add B B' hB hB' => simpa [mul_add, sum_add_distrib, Pi.add_def] using hB.add hB'

/-- The polynomials `newtonPoly j m` over k in X_0, X_1, … are defined by `newtonPoly 0 m = 1` and
`newtonPoly (j + 1) m = X m * newtonPoly j 1 - j • newtonPoly j (m + 1)`. At the power sums,
`newtonPoly j 1` equals j! times the j-th elementary symmetric function. -/
noncomputable def newtonPoly : ℕ → ℕ → MvPolynomial ℕ k :=
  Nat.rec 1 fun j b m ↦ X m * b 1 - j • b (m + 1)

lemma newtonPoly_zero (m : ℕ) : newtonPoly 0 m = (1 : MvPolynomial ℕ k) := rfl

/-- The recursion that defines `newtonPoly`. -/
lemma newtonPoly_succ (j m : ℕ) :
    newtonPoly (j + 1) m = (X m * newtonPoly j 1 - j • newtonPoly j (m + 1) : MvPolynomial ℕ k) :=
  rfl

/-- The polynomials `newtonPoly j m` over `k` in variables X_0, X_1, … are defined by
`newtonPoly 0 m = 1` and `newtonPoly (j + 1) m = X m * newtonPoly j 1 - j • newtonPoly j (m + 1)`.
Newton's identities: for a multiset `s` in `k`, evaluating `newtonPoly j 1` at X_m ↦ ∑_{a ∈ s} a ^ m
(the power sums of `s`) gives `j!` times the `j`-th elementary symmetric function of `s`. -/
lemma eval_newtonPoly (s : Multiset k) :
    ∀ j : ℕ, eval (fun m : ℕ ↦ (s.map fun a : k ↦ a ^ m).sum) (newtonPoly j 1) =
      j.factorial * s.esymm j := by
  -- Newton's identities, by induction on `s`: `add_pow_eval` says how `newtonPoly` changes when a
  -- new element `a` adds `a ^ m` to each power sum `p m`.
  have add_pow_eval (a : k) (p : ℕ → k) (j m : ℕ) :
      eval (fun m ↦ a ^ m + p m) (newtonPoly (j + 1) m) =
        eval p (newtonPoly (j + 1) m) + j * a * eval p (newtonPoly j m) +
          a ^ m * eval p (newtonPoly j 1) := by
    induction j generalizing m with
    | zero => simp [newtonPoly_succ, newtonPoly_zero, add_comm]
    | succ j ih =>
      -- unfold `newtonPoly (j + 2) m` and apply `ih` at `1` and at `m + 1`
      simp only [newtonPoly_succ (j + 1), map_sub, map_mul, map_nsmul, eval_X, ih]
      -- unfold `newtonPoly (j + 1) m` from the right-hand side
      simp only [newtonPoly_succ j, map_sub, map_mul, eval_X, nsmul_eq_mul, map_natCast]
      push_cast
      ring
  have const_coeff (j m : ℕ) : (newtonPoly (j + 1) m).constantCoeff = (0 : k) := by
    induction j generalizing m <;> simp_all [newtonPoly_succ]
  intro j
  induction s using Multiset.induction generalizing j with
  | empty =>
    -- all power sums are zero, so only the constant coefficient is left
    cases j <;>
      simp [newtonPoly_zero, const_coeff, Multiset.powersetCard_zero_right, Multiset.esymm]
  | cons a s ih =>
    rcases j with _ | j
    · simp [newtonPoly_zero, Multiset.esymm]
    -- The power sums of `a ::ₘ s` are `a ^ m` plus those of `s`; `add_pow_eval` and `ih` expand
    -- the left side, and `esymm (j + 1)` of `a ::ₘ s` is `esymm (j + 1) + a * esymm j` of `s`.
    simp only [Multiset.map_cons, Multiset.sum_cons, add_pow_eval, ih]
    simp [Nat.factorial_succ, Multiset.sum_map_mul_left, Multiset.esymm, mul_assoc]
    ring

/-- Let `τ` be a linear form on a `k`-algebra `A` and `y : A` with `y ^ (m + 1) = l ^ m • y` for all
`m`. At the values `τ (y ^ i)`, the Newton polynomial `newtonPoly (j + 1) (m + 1)` takes the value
`l ^ m` times the product of `τ y - i * l` over `i ≤ j`. -/
lemma eval_newtonPoly_eq_pow_mul_prod_of_pow_succ_eq_smul {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) (j : ℕ) :
    ∀ m : ℕ, eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (j + 1) (m + 1)) =
      l ^ m * ∏ i ∈ range (j + 1), (τ y - i * l) := by
  induction j with
  | zero => simp [newtonPoly_succ, newtonPoly_zero, hy]
  | succ j ih =>
    intro m
    -- unfold one step: `X (m + 1) * newtonPoly (j + 1) 1 - (j + 1) • newtonPoly (j + 1) (m + 2)`;
    -- `ih` at `0` and at `m + 1` turns both into products
    rw [newtonPoly_succ (j + 1), map_sub, map_mul, map_nsmul, eval_X, ih 0, ih (m + 1), hy,
      map_smul, prod_range_succ _ (j + 1), smul_eq_mul, nsmul_eq_mul]
    ring

/-- Let `τ` be a linear form on a `k`-algebra `A` and `y : A` with `y ^ (m + 1) = l ^ m • y` for all
`m`. If the Newton polynomial `newtonPoly (d + 1) 1` vanishes at the values `τ (y ^ i)`, then
`τ y = j * l` for some natural number `j`. -/
lemma exists_eq_nat_mul_of_eval_newtonPoly_eq_zero {A : Type*} [Ring A] [Algebra k A]
    (τ : A →ₗ[k] k) {l : k} {y : A} (hy : ∀ m : ℕ, y ^ (m + 1) = l ^ m • y) {d : ℕ}
    (h_zero : eval (fun i : ℕ ↦ τ (y ^ i)) (newtonPoly (d + 1) 1) = 0) :
    ∃ j : ℕ, τ y = j * l := by
  -- at `m = 0` the Newton polynomial is the product of the `τ y - i * l`, `i ≤ d`, so one vanishes
  have h_prod : ∏ i ∈ range (d + 1), (τ y - i * l) = 0 := by
    simpa using (eval_newtonPoly_eq_pow_mul_prod_of_pow_succ_eq_smul τ hy d 0).symm.trans h_zero
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp h_prod
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- More than `card n ^ 2` linear forms `A ↦ trace (M i * A)` on the `n × n` matrices over a
field are linearly dependent. -/
lemma _root_.GRHReadable.Matrix.not_linearIndependent_trace_mul_of_card_lt {k n N : Type*} [Field k]
    [Fintype n] [DecidableEq n] [Fintype N] (M : N → Matrix n n k)
    (h_card : Fintype.card n * Fintype.card n < Fintype.card N) :
    ¬LinearIndependent k fun (i : N) (A : Matrix n n k) ↦ (M i * A).trace := by
  intro h_ind
  -- the `M i` would be independent in a space of dimension `card n * card n`
  have h_le : Fintype.card N ≤ Module.finrank k (Matrix n n k) :=
    (LinearIndependent.of_comp (v := M) (pi fun A ↦ traceLinearMap n k k ∘ₗ mulRight k A)
      h_ind).fintype_card_le_finrank
  simp only [finrank_matrix, Module.finrank_self, mul_one] at h_le
  lia

/-- The linear form on `k[G]` that extends `T : G → k`. -/
noncomputable def linearExtension (T : G → k) : k[G] →ₗ[k] k :=
  (aeval T).toLinearMap ∘ₗ Finsupp.lift _ k G X ∘ₗ (coeffLinearEquiv k).toLinearMap

/-- If `T : G → k` obeys every polynomial identity among traces of homomorphisms `G →* GL n k`, then
its linear extension to `k[G]` obeys every polynomial identity among traces of algebra maps
`k[G] →ₐ[k] Matrix n n k`. -/
lemma eval_linearExtension_eq_zero {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0)
    (B : MvPolynomial k[G] k)
    (hB : ∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) :
    eval (linearExtension T) B = 0 := by
  -- Apply `h_identities` to `B` with each variable `X (∑ c g • g)` replaced by `∑ c g • X g`.
  refine (B.aeval_bind₁ T _).symm.trans (h_identities _ fun ρ ↦ (aeval_bind₁ ..).trans ?_)
  simpa [Finsupp.sum, lift_apply] using
    hB (MonoidAlgebra.lift k (Matrix n n k) G ((Units.coeHom (Matrix n n k)).comp ρ))

/-- The kernel of the pairing `(x, y) ↦ t (x * y)` on `k[G]`, for a linear form `t` with
`t (x * y) = t (y * x)`; this symmetry makes the kernel a left ideal. -/
def pairingKernel (t : k[G] →ₗ[k] k) (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) :
    Ideal k[G] :=
  { toAddSubmonoid := ((mul k k[G]).compr₂ t).ker.toAddSubmonoid
    smul_mem' := fun a x hx ↦ by simp_all [t_comm a, DFunLike.ext_iff, mul_assoc] }

/-- Let `t` be a linear form on `k[G]` that obeys every polynomial identity among traces of algebra
maps `k[G] → Matrix n n k`. Then the quotient of `k[G]` by the kernel of the pairing `t (x * y)` is
finite-dimensional: for `card n ^ 2 + 1` elements `s i`, independent modulo the kernel, the forms
`y ↦ t (s i * y)` would be independent, but their minors `det (t (s i * b j))` are polynomial
identities among traces, and these vanish since the `ρ (s i)` are dependent in every `ρ`. -/
lemma finite_quotient_pairingKernel (t : k[G] →ₗ[k] k)
    (t_comm : ∀ x y : k[G], t (x * y) = t (y * x)) [hI : (pairingKernel t t_comm).IsTwoSided]
    (h_alg : ∀ B : MvPolynomial k[G] k,
      (∀ ρ : k[G] →ₐ[k] Matrix n n k, eval (fun x : k[G] ↦ (ρ x).trace) B = 0) → eval t B = 0) :
    Module.Finite k (k[G] ⧸ pairingKernel t t_comm) := by
  let N : ℕ := Fintype.card n * Fintype.card n + 1
  refine rank_lt_aleph0_iff.mp (not_le.mp fun h_inf ↦ ?_)
  obtain ⟨s, hs⟩ : ∃ s : Fin N → k[G], LinearIndependent k (mk (pairingKernel t t_comm) ∘ s) :=
    mk_surjective.comp_left.exists.mp (le_rank_iff.mp (Cardinal.aleph0_le.mp h_inf N))
  have h_ltoFun : LinearMap.ker (ltoFun k k[G] k k) = ⊥ := by aesop
  have h_indep : LinearIndependent k fun (i : Fin N) (y : k[G]) ↦ t (s i * y) :=
    (hs.map' _ (ker_liftQ_eq_bot' _ _ rfl)).map' (ltoFun k k[G] k k) h_ltoFun
  have h_dep (ρ : k[G] →ₐ[k] Matrix n n k) :
      ¬LinearIndependent k fun (i : Fin N) (A : Matrix n n k) ↦ (ρ (s i) * A).trace :=
    Matrix.not_linearIndependent_trace_mul_of_card_lt _ (by simp [N])
  refine det_eval_eq_zero_iff_not_linearIndependent.mp (fun b ↦ ?_) h_indep
  -- the minor `det (t (s i * b j))` is `t` at a polynomial that vanishes on traces
  have h_det_zero : eval t (of fun i j ↦ X (s i * b j) : Matrix (Fin N) (Fin N) _)ᵀ.det = 0 := by
    refine h_alg _ fun ρ ↦ ?_
    simpa [det_apply, Function.flip_def] using det_eval_eq_zero_iff_not_linearIndependent.mpr
      (h_dep ρ) (ρ ∘ b)
  simpa [det_apply, Function.flip_def] using h_det_zero

end New

end Pseudorepresentation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.CuspidalTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter

The file proves four results on unitary groups and Galois representations. Here `O_w` is the ring of
integers at a place `w` of `E` with uniformiser `ϖ`, and `χ` is the cyclotomic character.

## Main definitions and results

* `New.Variety.exists_isCuspidalType`: a character of `1 + ϖ M_N(O_w)`, trivial on
  `1 + ϖ² M_N(O_w)`, that is nontrivial on every unipotent radical. It is
  `k ↦ exp (2πi u (tr (b (k - 1))))` for an integral matrix `b` with irreducible characteristic
  polynomial modulo `w` and an additive character `u : E_w / ϖ² → ℚ/ℤ` with `u ϖ ≠ 0`.
* `New.Variety.exists_levelGU_invTransposeGL_le`: an open subgroup that contains the integral points
  trivial at a finite set `S` of places contains a principal level `𝔑` (up to inverse transpose).
  The primes of `𝔑` are those of a given `N` and of a set `B` meeting each pair `w, w̄` of `S`.
* `New.GaloisRep.exists_rep_span_diagonal`: Galois representations `ρ τ`, one for each embedding `τ`
  of `E` in `ℂ`, combine into one representation `r`. This `r` is multiplicity free (the span of its
  image contains the diagonal matrices) and has the prescribed integers among its Hodge–Tate jumps
  at every `τ`. It is built from the semisimplification of the sum of the `ρ τ`, keeping each
  irreducible constituent once.
* `New.Period.aeval_cocharacter_eq_zero`: let `x i ∈ ℂ_p` and integers `κ i` be given. A polynomial
  over `ℂ_p` that vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all `g ∈ G_p` near `1` also vanishes at
  `(T ^ (κ i) x i)_i`, with `T` the variable of the Laurent polynomials over `ℂ_p`.

Notions from other files:
* `New.localCongruence n w m`: the subgroup of `GL_n(E_w)` of integral matrices congruent to `1`
  modulo `ϖ ^ (m + 1)`; so `m = 0` gives `1 + ϖ M_n(O_w)` and `m = 1` gives `1 + ϖ² M_n(O_w)`.
* `New.stdLevel E n`: the integral points of the finite adelic unitary group, the stabiliser of
  `Ô ^ n`.
* `New.Variety.IsCuspidalType`: for every idempotent matrix ε ≠ 0, 1, the character is nontrivial on
  the elements of its group that lie in 1 + εM_n(1 − ε).
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.Gf.trivialOn n S` is the subgroup of elements with component 1 at every place of `S`.
* `New.Period.hodgeTateMaps`: The γ-semilinear maps f : T → ℂ_ℓ with f(gx) = χ(g)^(−u)·g f(x) for g
  near 1; their dimension is the multiplicity `New.Period.jump` of the jump u at γ.

## Relation to the literature

Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. It is stated on
coordinates in C_p as the fact that a polynomial that vanishes at the cyclotomically twisted Galois
translates of a point, near the identity, vanishes along the one-parameter torus. No algebraic
groups or Tannakian categories are used. Source: Serre, Groupes algébriques associés aux modules de
Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

See also `Lib.GaloisRep.WeightCongruence`, `Lib.Adelic.Unitary.CongruenceLevels` and
`Lib.GaloisRep.Main.OddRank`.
-/

/-! ## Existence of a cuspidal type and of a principal level -/

namespace New.Variety

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Valued _root_.GRHReadable.New.Gf _root_.FiniteField _root_.IsDedekindDomain.HeightOneSpectrum _root_.QuotientAddGroup _root_.GRHReadable.New.QZ _root_.Polynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype _root_.IsPrime _root_.Ideal.IsPrime _root_.NumberField

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E)

/-- Some `N × N` matrix over `LocInt w` (the integers `O_w` of the completion `LocField w = E_w`)
has irreducible characteristic polynomial modulo `w`: lift the matrix of multiplication by a
generator of the extension of degree `N` of the residue field. -/
lemma exists_irreducible_charpoly_residue (N : ℕ) [NeZero N] :
    ∃ b : Matrix (Fin N) (Fin N) (LocInt w), Irreducible (b.map (residue (LocInt w))).charpoly := by
  have h_char_prime : Fact (ringChar (ResField w)).Prime := ⟨CharP.prime_ringChar (ResField w)⟩
  let basis : PowerBasis (ResField w) (Extension (ResField w) (ringChar (ResField w)) N) :=
    Field.powerBasisOfFiniteOfSeparable (ResField w)
      (Extension (ResField w) (ringChar (ResField w)) N)
  rw [← show basis.dim = N from basis.finrank.symm.trans (finrank_extension ..)]
  -- Lift the matrix of multiplication by the generator entry by entry.
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin basis.dim) (Fin basis.dim) (LocInt w),
      b.map (residue (LocInt w)) = Algebra.leftMulMatrix basis.basis basis.gen :=
    residue_surjective.comp_left.comp_left _
  refine ⟨b, ?_⟩
  rw [hb, charpoly_leftMulMatrix basis]
  exact minpoly.irreducible basis.isIntegral_gen

/-- A matrix with irreducible characteristic polynomial is not block triangular: if `p` holds for
some indices but not for all, some entry in a row with `p` and a column without `p` is nonzero. -/
lemma exists_ne_zero_of_irreducible_charpoly {F : Type*} [Field F] {A : Matrix n n F}
    (hA : Irreducible A.charpoly) {p : n → Prop} (h₁ : ∃ j : n, p j) (h₂ : ∃ i : n, ¬p i) :
    ∃ j i : n, p j ∧ ¬p i ∧ A j i ≠ 0 := by
  classical
  let := Prop.linearOrder
  by_contra! h_zero
  have h_block : A.BlockTriangular p := by
    -- On `Prop`, `p i' < p j'` says that `p j'` holds and `p i'` does not.
    intro j' i' (h_lt : p i' < p j')
    obtain ⟨hj', hi'⟩ : p j' ∧ ¬p i' := Classical.not_imp.mp h_lt.not_ge
    exact h_zero j' i' hj' hi'
  -- The characteristic polynomial factors along the two blocks, and neither block is empty.
  -- `h_factor`: `det (charmatrix A)` is the product of the determinants of its blocks on and off
  -- `p`. Untyped: a written type gets other decidability instances than `det_fintype`.
  have h_factor := h_block.charmatrix.det_fintype.trans (Fintype.prod_Prop _)
  -- A block with at least one row has a characteristic polynomial of positive degree, not a unit.
  rcases hA.isUnit_or_isUnit h_factor with h_unit | h_unit <;>
    simp_all [← charmatrix_toSquareBlock, ← charpoly.eq_1, card_subtype, isUnit_iff_degree_eq_zero]

/-- Let `b` be an integral `N × N` matrix whose characteristic polynomial modulo `w` is
irreducible, and let `u` be an additive map from `E_w / ϖ² O_w` to `QZ = ℚ/ℤ` with `u a ≠ 0` for
some `a` whose valuation `v a` is `exp (-1)`. Then for every idempotent matrix `ε ≠ 0, 1` over
`E_w`, some `k` in `1 + ϖ M_N(O_w)` has the form `1 + ε Y (1 - ε)` and satisfies
`u (tr (b (k - 1))) ≠ 0`. -/
lemma exists_eq_one_add_mul_mul_and_map_trace_ne_zero (N : ℕ) {a : LocField w}
    (ha : v a = .exp (-1)) {b : Matrix (Fin N) (Fin N) (LocInt w)}
    (hb : Irreducible (b.map (residue (LocInt w))).charpoly)
    {u : LocField w ⧸ v.leAddSubgroup (.exp (-2)) →+ QZ} (hu : u a ≠ 0)
    {ε : Matrix (Fin N) (Fin N) (LocField w)} (h_idem : IsIdempotentElem ε) (hε₀ : ε ≠ 0)
    (hε₁ : ε ≠ 1) :
    ∃ (k : localCongruence (Fin N) w 0) (Y : Matrix (Fin N) (Fin N) (LocField w)),
      1 + ε * Y * (1 - ε) = (k : GL (Fin N) (LocField w)).val ∧
      u (b.map Subtype.val * ((k : GL (Fin N) (LocField w)).val - 1)).trace ≠ 0 := by
  -- Smith normal form `ε = K * diagonal d * q`, with `K` the image of an integral `k`.
  obtain ⟨K, ⟨k, hk⟩, q, -, d, rfl⟩ : ∃ K ∈ intGL (Fin N) (LocInt w).toSubring,
      ∃ q ∈ intGL (Fin N) (LocInt w).toSubring, ∃ d : Fin N → LocField w,
        ε = K.val * diagonal d * q.val :=
    (isValuationPair_valuationSubring (LocInt w)).smith_normal_form ε
  rw [charpoly_map, ← charpoly_units_conj' k, ← charpoly_map] at hb
  -- As `ε ≠ 0, 1`, some but not all `d i` vanish (an idempotent unit is `1`), so `k⁻¹ b k` has a
  -- unit entry across the blocks.
  have h_some : ∃ j : Fin N, d j = 0 := by
    by_contra! h_ne
    simp_all [Pi.isUnit_iff, IsIdempotentElem.iff_eq_one_of_isUnit]
  obtain ⟨j, i, hj, hi, h_entry_ne⟩ := exists_ne_zero_of_irreducible_charpoly hb h_some <| by
    by_contra! h_eq
    simp_all [funext h_eq]
  have h_unit_val : v ((k⁻¹ * b * k) j i : LocField w) = 1 := by
    simpa [adicCompletionIntegers.isUnit_iff_valued_eq_one] using h_entry_ne
  -- Write `a = (k⁻¹ b k) j i * d i * t` in the field `LocField w`; then `d i * t` has the
  -- valuation of `a`. The test element is `K (1 + single i j (d i * t)) K⁻¹`, where the
  -- trace is `a`.
  have h_entry_val_ne : ((k⁻¹ * b * k) j i : LocField w) ≠ 0 :=
    v.ne_zero_iff.mp (ne_of_eq_of_ne h_unit_val one_ne_zero)
  obtain ⟨t, rfl⟩ : ∃ t : LocField w, a = (k⁻¹ * b * k) j i * d i * t :=
    ⟨_, (mul_inv_cancel_left₀ (mul_ne_zero h_entry_val_ne hi) a).symm⟩
  have h_ne : i ≠ j := ne_of_apply_ne d fun h ↦ hi (h.trans hj)
  have h_dt_val : v (d i * t) = .exp (-1) := by
    rwa [mul_assoc, map_mul, h_unit_val, one_mul] at ha
  have h_dt_int : d i * t ∈ v.integer := by simp +decide [v.mem_integer_iff, h_dt_val]
  have h_transv_mem : transvectionGL h_ne (d i * t) ∈ localCongruence (Fin N) w 0 := by
    refine ⟨transvectionGL_mem_intGL h_ne h_dt_int, fun i' j' ↦ ?_⟩
    aesop (add simp [transvection, single_apply])
  obtain ⟨h_int', h_red⟩ := mem_localCongruence_zero.mp h_transv_mem
  have h_conj : K * transvectionGL h_ne (d i * t) * K⁻¹ ∈ localCongruence (Fin N) w 0 :=
    mem_localCongruence_zero.mpr ⟨_, reduceGL.normal_ker.conj_mem _ h_red ⟨K, k, hk⟩⟩
  let s : Matrix (Fin N) (Fin N) (LocField w) := Matrix.single i j t
  have hs_mul_diag : s * diagonal d = 0 := by aesop (add simp single_apply)
  have hs_single : Matrix.single i j (d i * t) = diagonal d * s := by aesop (add simp single_apply)
  -- With `Y = q⁻¹ * s * K⁻¹` one has `ε * Y * (1 - ε) = K * (diagonal d * s) * K⁻¹`, as
  -- `s * diagonal d = 0`.
  refine ⟨⟨_, h_conj⟩, q⁻¹ * s * K⁻¹, ?_, ?_⟩
  · simp [mul_add, add_mul, mul_sub, mul_assoc, ← s.mul_assoc, -coe_units_inv, hs_mul_diag,
      hs_single, transvection]
  · -- At the test element `k - 1 = K * (diagonal d * s) * K⁻¹`, and the trace against `b` is `a`.
    suffices h_ne_zero : u (b.map Subtype.val * (K.val * (diagonal d * (s * K⁻¹.val)))).trace ≠ 0 by
      simpa [mul_add, add_mul, mul_assoc, -coe_units_inv, hs_mul_diag, hs_single, transvection]
        using h_ne_zero
    have h_trace : (b.map Subtype.val * (K.val * (diagonal d * (s * K⁻¹.val)))).trace =
        (k⁻¹ * b * k) j i * d i * t := by
      simp [s, ← hk, ← mul_assoc, trace_mul_cycle _ s, trace_mul_single, mul_apply, ← map_inv,
        diagonal]
    rwa [h_trace]

/-- For N ≥ 1 and a finite place w, some character of 1 + ϖM_N(O_w) is nontrivial on every
unipotent radical (`New.Variety.IsCuspidalType`) and trivial on 1 + ϖ²M_N(O_w). -/
lemma exists_isCuspidalType (N : ℕ) [NeZero N] :
    ∃ θ : localCongruence (Fin N) w 0 →* ℂ,
      IsCuspidalType (localCongruence (Fin N) w 0) θ ∧
      ∀ k : localCongruence (Fin N) w 0, k.val ∈ localCongruence (Fin N) w 1 → θ k = 1 := by
  -- Put `θ k = expUnit (u (tr (b (k - 1))))`, where `b` is integral with irreducible characteristic
  -- polynomial modulo `w`, and `u` is an additive character of `E_w / ϖ²` nontrivial at `a = ϖ`.
  obtain ⟨a, ha⟩ : ∃ a : LocField w, v a = .exp (-1) := ⟨_, v_uniformizer w⟩
  obtain ⟨b, hb⟩ := exists_irreducible_charpoly_residue w N
  -- `a` is not in `ϖ² O_w`, so some additive character of `E_w / ϖ²` does not vanish at `a`.
  obtain ⟨u, hu⟩ : ∃ u : LocField w ⧸ v.leAddSubgroup (.exp (-2)) →+ QZ, u a ≠ 0 := by
    have h_a_ne : (a : LocField w ⧸ v.leAddSubgroup (.exp (-2))) ≠ 0 := by simp -dsimp +decide [ha]
    by_contra! h_zero
    exact h_a_ne (eq_zero_of_forall_hom_eq_zero h_zero)
  -- `u` kills the trace of `b * Z` when every entry of `Z` lies in `ϖ² O_w`.
  have h_small {Z : Matrix (Fin N) (Fin N) (LocField w)}
      (hZ : ∀ i j : Fin N, v (Z i j) ≤ .exp (-2)) : u (b.map Subtype.val * Z).trace = 0 := by
    have h_mem : (b.map Subtype.val * Z).trace ∈ v.leAddSubgroup (.exp (-2)) :=
      sum_mem fun i _ ↦ (v_matrix_mul_le (fun i j ↦ (b i j).prop) hZ i i).trans_eq (one_mul _)
    rw [(eq_zero_iff _).2 h_mem, map_zero]
  -- `mat k` is the matrix of `k`.
  let mat (k : localCongruence (Fin N) w 0) : Matrix (Fin N) (Fin N) (LocField w) :=
    (k : GL (Fin N) (LocField w))
  refine ⟨(Units.coeHom ℂ).comp (expUnit.comp
      (.mk' (fun k ↦ .ofAdd (u (b.map Subtype.val * (mat k - 1)).trace)) fun x y ↦ ?_)),
    fun ε h_idem hε₀ hε₁ ↦ ?_, fun k hk ↦ ?_⟩
  · -- Multiplicativity: `xy - 1 = (x - 1) + (y - 1) + (x - 1)(y - 1)`, the last term being `O(ϖ²)`.
    have hx : ∀ i j : Fin N, v ((mat x - 1) i j) ≤ .exp (-1) := x.prop.right
    have hy : ∀ i j : Fin N, v ((mat y - 1) i j) ≤ .exp (-1) := y.prop.right
    have h_xy : mat (x * y) - 1 = (mat x - 1) + (mat y - 1) + (mat x - 1) * (mat y - 1) := by
      simp only [mat, Subgroup.coe_mul, Units.val_mul]
      noncomm_ring
    have h_cross : u (b.map Subtype.val * ((mat x - 1) * (mat y - 1))).trace = 0 :=
      h_small (v_matrix_mul_le hx hy)
    simp only [h_xy, mul_add, trace_add, mk_add, map_add, h_cross, add_zero, ofAdd_add]
  · -- Cuspidality: the test element for `ε` has `θ ≠ 1`.
    obtain ⟨k, Y, hY, h_trace_ne⟩ :=
      exists_eq_one_add_mul_mul_and_map_trace_ne_zero w N ha hb hu h_idem hε₀ hε₁
    exact ⟨k, Y, hY, by simpa [expUnit_eq_one_iff] using h_trace_ne⟩
  · -- On `1 + ϖ² M_N(O_w)` the entries of `k - 1` lie in `ϖ² O_w`, so the trace term vanishes.
    have hk_entries : ∀ i j : Fin N, v ((mat k - 1) i j) ≤ .exp (-2) := hk.right
    simpa [expUnit_eq_one_iff] using h_small hk_entries

end New.Variety

/-!
## Multiplicity-free sums of irreducible constituents with all jumps

`New.GaloisRep.IsSphericalAbove r R J w P` says three things at every place over `w`. The
representation `r` is unramified (crystalline above `ℓ`). `R` relates the multiplicity of each
integer in `J τ` to its multiplicity as a jump at `τ`. `P` kills geometric Frobenius. With
`R = OccursIn` the middle condition reads: every element of `J τ` occurs as a jump.
-/

section MultiplicityFreeSum

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.Metric _root_.Filter _root_.Submodule _root_.Polynomial

/-- If the image of `s` spans the product of matrix algebras `∏ M_{d i}(k)`, then every diagonal
matrix lies in the span of the image of `s` under the block diagonal embedding, whose rows
`Σ i, Fin (d i)` are renumbered as `Fin (∑ i, d i)`. -/
lemma New.diagonal_mem_span_range_blockDiagonal {k G : Type} [Field k] [Monoid G] {b : ℕ}
    {d : Fin b → ℕ} (s : G →* PiMatrix k d) (s_span : span k (Set.range s) = ⊤)
    (v : Fin (∑ i, d i) → k) :
    diagonal v ∈ span k (Set.range fun g : G ↦
      (reindexAlgEquiv k k (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
        (s g)) := by
  let f' : PiMatrix k d →ₐ[k] Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) k :=
    (reindexAlgEquiv k k (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
  -- A diagonal matrix is block diagonal, so it is the image under `f'` of an element of the span.
  have h_block : f' (fun i ↦ diagonal fun x ↦ v (finSigmaFinEquiv ⟨i, x⟩)) = diagonal v := by
    simp [f']
  rw [show (Set.range fun g : G ↦ f' (s g)) = f'.toLinearMap '' Set.range s from
    Set.range_comp f'.toLinearMap s, span_image, s_span, ← h_block]
  exact mem_map_of_mem mem_top

end MultiplicityFreeSum

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/

section HodgeTateCocharacter

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.LaurentPolynomial

/-- Let `p` be a prime, `x i ∈ ℂ_p` and `κ i` integers. The absolute Galois group `G_p = Gp p` of
`ℚ_p` (that is, Gal(Q̄_p/Q_p)) acts on `ℂ_p` by `g • ·`, and `χ = cyclotomicGp` is its p-adic
cyclotomic character. If a polynomial `F` over `ℂ_p` vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all
`g ∈ G_p` near `1`, then `F` vanishes at `(T ^ (κ i) x i)_i` in the Laurent polynomials over
`ℂ_p`. -/
lemma New.Period.aeval_cocharacter_eq_zero {p : ℕ} [ThePrime p] {n : Type _} [Fintype n] (κ : n → ℤ)
    (x : n → ℂ_[p]) (F : MvPolynomial n ℂ_[p])
    (h : ∀ᶠ g : Gp p in nhds 1, F.aeval (fun i : n ↦ (cyclotomicGp g ^ (-κ i)).val • g • x i) = 0) :
    F.aeval (fun i : n ↦ T (κ i) * C (x i)) = 0 := by
  -- View `F` as the vector of its coefficients, indexed by its monomials `ν`. The vectors that
  -- vanish at the twisted translates form a space `W` stable under the twisted Galois action, so
  -- by `le_of_hodgeTate_stable` it suffices to treat vectors of pure weight.
  suffices h_sum : ∑ ν : F.support, F.coeff ν • ∏ i, (T (κ i) * C (x i)) ^ ν.1 i = 0 by
    simpa only [F.aeval_def, F.eval₂_eq', ← F.support.sum_coe_sort, ← Algebra.smul_def] using h_sum
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup (Gp p), (V : Set (Gp p)) ⊆ {g : Gp p | ∑ ν : F.support,
      F.coeff ν • ∏ i, ((cyclotomicGp g ^ (-κ i)).val • g • x i) ^ ν.1 i = 0} :=
    NonarchimedeanGroup.is_nonarchimedean _ <| show ∀ᶠ g in nhds 1, _ by
      simpa only [F.aeval_def, F.eval₂_eq', ← F.support.sum_coe_sort, ← Algebra.smul_def] using h
  -- `u ν` is the weight of the monomial `ν`; `W` consists of the vectors that vanish at the
  -- translates by all `g` in the open subgroup `V`, and `W'` of those that vanish at `T ^ κ * x`.
  let u (ν : F.support) : ℤ := ∑ i, ν.1 i * κ i
  let W : Submodule ℂ_[p] (F.support → ℂ_[p]) := (of fun (ν : F.support) (g : V) ↦
    ∏ i, ((cyclotomicGp g ^ (-κ i)).val • (g : Gp p) • x i) ^ ν.1 i).vecMulLinear.ker
  let W' : Submodule ℂ_[p] (F.support → ℂ_[p]) := (Fintype.linearCombination ℂ_[p]
    fun ν : F.support ↦ ∏ i, (T (κ i) * C (x i)) ^ ν.1 i).ker
  have hF : (fun ν : F.support ↦ F.coeff ν) ∈ W := funext fun g ↦ hV g.prop
  refine le_of_hodgeTate_stable le_rfl u W W'
    (fun a ha ↦ ?_) (fun v ν hv _hv_int h_supp _hv_one _hv_fix ↦ ?_) hF
  · -- Stability: for `k ∈ V`, apply `k` to the equation of `W` at `k⁻¹ * g`.
    filter_upwards [V.mem_nhds_one] with k hk
    refine LinearMap.mem_ker.mpr (funext fun g ↦ ?_)
    have zpow_sum (f : n → ℤ) : cyclotomicGp k ^ ∑ i, f i = ∏ i, cyclotomicGp k ^ f i := by
      simpa [-map_prod] using map_prod (zpowersHom _ (cyclotomicGp k)) (.ofAdd ∘ f) univ
    -- `h_at`: the equation of `W` for `a` at `k⁻¹ * g`, with `k` applied to both sides.
    have h_at := congrArg (k • ·) (congrFun (LinearMap.mem_ker.mp ha) (⟨k, hk⟩⁻¹ * g))
    simpa [u, mul_pow, smul_smul, smul_prod', dotProduct, _root_.zpow_mul', vecMul, smul_sum,
      zpow_sum, mul_zpow, smul_pow, prod_smul, smul_comm k, prod_mul_distrib] using h_at
  · -- For `v` of pure weight `u ν`, the equation of `W'` is that of `W` at `1`, times `T (u ν)`.
    have h_one : ∑ l, (v l : ℂ_[p]) * ∏ i, x i ^ (l : n →₀ ℕ) i = 0 := by
      simpa [vecMul, dotProduct] using congrFun (LinearMap.mem_ker.mp hv) 1
    calc ∑ l, (v l : ℂ_[p]) • ∏ i, (T (κ i) * C (x i)) ^ (l : n →₀ ℕ) i
        = ∑ l, ((v l : ℂ_[p]) * ∏ i, x i ^ (l : n →₀ ℕ) i) • T (u ν) := by
          refine sum_congr rfl fun l _ ↦ ?_
          rcases h_supp l with hl | hl
          · simp [← hl, u, T, C, -single_eq_C_mul_T]
          · simp [hl]
      _ = 0 := by rw [← sum_smul, h_one, zero_smul]

end HodgeTateCocharacter
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

/-! ### Saturation of a submodule -/

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-! ### The projectors to the letters -/

/-! ### Small facts on the Kisin module and the constants -/

lemma zTauUnit_smul : k.zTauUnit • x = k.zTau • x := (rfl)

/-! ### Invariant functionals and their conjugates -/

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Properties of a Kuga–Sato tower, Hecke operators at split places, torsion counts and levels

The structure `New.Variety.Model` collects the geometry of a tower of Kuga–Sato varieties that the
point count uses. K(𝔑) denotes the principal level `New.Variety.levelGU n 𝔑`. τ_{w,j} denotes the
Hecke element `New.Variety.heckeSum` at a safe split place w of E. The file shows that these
elements lie in the Hecke algebra of K(𝔑). It counts the `I`-torsion of the adelic module
`New.AdelicTorsion E n`: it has N(I) ^ card n elements, where N(I) is the norm of the ideal I. It
proves finiteness statements for multiplication by integers on the abelian schemes of a family
`X : New.ThetaFamily D Z τ`.

## Main definitions and results

* `New.Variety.Model`: the tower of varieties with its properties.
* `New.Variety.asAlgebraHom_heckeSum`: τ_{w,j} acts on K(𝔑)-fixed vectors as a central element times
  the j-th Hecke operator of GL_n(E_w); `New.Variety.tauHecke` is τ_{w,j} in the Hecke algebra.
* `New.Variety.Model.exists_isHeckeAction`: the commuting operators on F(Z), for the base Z of a
  model and a functor F with descent.
* `New.card_torsionBySet_adelicTorsion`: for `I ≠ 0` the `I`-torsion of `New.AdelicTorsion E n` has
  `N(I) ^ card n` elements.
* `New.Variety.exists_level_conj_mem`: a principal level deep enough for finitely many isogenies.

Notions from other files:
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.conjAtSplit w g`: for a split place w, the adelic matrix that is g⁻ᵀ at w, the
  conjugate of g at w̄, and 1 elsewhere.
* `New.Variety.heckeSum n k w j`: the Hecke element τ_{w,j}, the sum of
  `New.Variety.invHeckeIsogeny w U` over the subspaces U of dimension j.
* `New.Variety.IsSafe`: Safe places w of E: the place u of ℚ(√−d₀) below w satisfies
  `New.GaloisRep.IsSplitPrimeToDisc`, and 𝔑 lies neither in w nor in any place above ū.

## Relation to the literature

Known result: Hecke algebra of a pair acting by correspondences on the base of a tower. Here only a
semigroup acts, and only far enough up the tower, and the algebra is a subalgebra of the group ring.
The cohomology theory may be any functor to modules for which the base is the invariants of each
cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971, ch. 3
and 7–8.

See also `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert` and
`Lib.Shimura.AbelianScheme.IsogenyFlatness`.
-/

noncomputable section

/-!
## The tower of varieties and its required properties

Conventions: `New.Variety.levelGU n 𝔑` is the principal level K(𝔑) in the similitude group
`New.Variety.GU`; `New.Variety.GUPlus` is the monoid of similitudes with integral inverse;
`New.Variety.ModuliPoint E n ν` is the type of analytic points a = (frame, reflection, ν marked
vectors), with isomorphisms `New.Variety.ModuliPoint.IsLevelIso` and the action a·(g, α)
`New.Variety.ModuliPoint.act`.
-/

/-!
## Hecke elements τ_{w,j} at safe split places and their operators

* `New.Variety.conj_conjAtSplit`, `New.Variety.conjAtSplit_dualComponent` (with its two parts
  `New.Variety.conjAtSplit_dualComponent_mem_levelGU` and
  `New.Variety.commute_inv_conjAtSplit_dualComponent_mul`): the embedding `New.Variety.conjAtSplit`
  of GL_n(E_w) into the similitudes `New.Variety.GU` and its retraction `New.Variety.dualComponent`.
-/

section LocalHecke

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued

namespace New.Variety

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n]
  {𝔑 : 𝓞 E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {k W : Type} [CommRing k] [AddCommGroup W] [Module k W]
  {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E} (g : GL n (LocField w.1))
  (s s' : SafePlace 𝔑 × ℕ) {x : W}

/-- At a place `u` other than `w` and its conjugate, the component of `conjAtSplit w g` is `1`. -/
lemma evalAt_conjAtSplit_of_ne {u : FinPlace E} (hu : u ≠ w.val) (hu' : star u ≠ w) :
    (conjAtSplit w g).map (evalAt u) = 1 :=
  invTransposeGL.map_eq_one_iff.mpr (atPlace_ofSplitPlace_of_ne w.2 _ hu hu')

/-- Let w be a split place and g a unitary similitude. Then conjugating `conjAtSplit w m` by g gives
`conjAtSplit w` of the conjugate of m by the component `dualComponent w g`. -/
lemma conj_conjAtSplit {g : GL n (𝔸f E)} (hg : g ∈ GU E n) (m : GL n (LocField (w : FinPlace E))) :
    g * conjAtSplit w m * g⁻¹ = conjAtSplit w (dualComponent w g * m * (dualComponent w g)⁻¹) := by
  obtain ⟨c, hc, ε, hframe⟩ := hg
  -- `gᴴ * g` is a scalar matrix, so every unitary matrix preserves this form too.
  have h_scalar : g.1ᴴ * g.1 = (c⁻¹ : E) • finAdeleIncl ℚ E ε • 1 := by
    simpa [hc.ne', map_smul'] using congrArg (fun M : Matrix n n (𝔸f E) ↦ (c⁻¹ : E) • M) hframe
  have h_mem : conjAtSplit w m ∈ U (g.1ᴴ * 1 * g.1) := by simp [U, h_scalar]
  -- Hence both sides are unitary. They are trivial off `w` and its conjugate, and they have the
  -- same component at `w`.
  have h_conj_eq : U.conj g rfl ⟨conjAtSplit w m, h_mem⟩ =
      ⟨conjAtSplit w (dualComponent w g * m * (dualComponent w g)⁻¹), (entryConj _).property⟩ := by
    refine Gf.eq_of_supportedOn (S := {w.1}) ?_ ?_ ?_ <;>
      simp_all [Gf.atPlace, dualComponent, evalAt_conjAtSplit_of_ne]
  exact congrArg Subtype.val h_conj_eq

/-- A unitary similitude whose component `dualComponent w g` is `1` commutes with the image of
`conjAtSplit w`. -/
lemma commute_conjAtSplit {g : GL n (𝔸f E)} (hg : g ∈ GU E n ⊓ (dualComponent w).ker)
    (m : GL n (LocField w.1)) : Commute g (conjAtSplit w m) := by
  obtain ⟨hg_GU, hg_ker⟩ := hg
  have h_one : dualComponent w g = 1 := MonoidHom.mem_ker.mp hg_ker
  have h_conj : g * conjAtSplit w m * g⁻¹ = conjAtSplit w m := by
    simp [conj_conjAtSplit hg_GU, h_one]
  exact eq_mul_of_mul_inv_eq h_conj

/-- `conjAtSplit w g` is an integral matrix exactly when `g` lies in the maximal compact subgroup
`localIntGL n w` of `GL_n(E_w)`. -/
lemma conjAtSplit_mem_intGL_iff {g : GL n (LocField (w : FinPlace E))} :
    conjAtSplit w g ∈ intGL n (Ô E) ↔ g ∈ localIntGL n w.1 := by
  show invTransposeGL (ofSplitPlace w.2 g).val ∈ intGL n (Ô E) ↔ g ∈ localIntGL n w.1
  rw [invTransposeGL_mem_intGL]
  exact ofSplitPlace_mem_stdLevel w.2 g

/-! ### The level, place by place -/

/-- Let κ be a unitary similitude and c = `conjAtSplit w (dualComponent w κ)`. Then c⁻¹κ commutes
with every element `conjAtSplit w m` of the image of `conjAtSplit w`. -/
lemma commute_inv_conjAtSplit_dualComponent_mul {κ : GL n (𝔸f E)} (hκ_GU : κ ∈ GU E n)
    (m : GL n (LocField w.1)) :
    Commute ((conjAtSplit w (dualComponent w κ))⁻¹ * κ) (conjAtSplit w m) := by
  -- The element `(conjAtSplit w (dualComponent w κ))⁻¹ * κ` is trivial at `w`.
  have h_GU : (conjAtSplit w (dualComponent w κ))⁻¹ * κ ∈ GU E n :=
    mul_mem (inv_mem (conjAtSplit_mem_GU _)) hκ_GU
  have h_ker : (conjAtSplit w (dualComponent w κ))⁻¹ * κ ∈ (dualComponent w).ker := by simp
  exact commute_conjAtSplit ⟨h_GU, h_ker⟩ m

/-! ### The Hecke elements -/

omit [IsCMField E] in
lemma commute_scalar_GL (z : (𝔸f E)ˣ) (g : GL n (𝔸f E)) : Commute g (.scalar n z) :=
  (g.scalar_commute z).symm

/-- For a finite idele x of K₀ and z = `centralScalar x`, the scalar matrix of the conjugate of x,
the matrix zᴴz is the scalar matrix of the norm of x to ℚ. -/
lemma conjTranspose_centralScalar_mul_centralScalar (x : (𝔸f (QuadField d₀))ˣ) :
    ((centralScalar (n := n) x : GL n (𝔸f E)) : Matrix n n (𝔸f E))ᴴ *
        (centralScalar (n := n) x : GL n (𝔸f E)) =
      finAdeleIncl ℚ E ((x.map (adeleNorm ℚ (QuadField d₀)) : (𝔸f ℚ)ˣ) : 𝔸f ℚ) • 1 := by
  -- The norm from the quadratic field to `ℚ` is `y * star y`: this holds for field elements
  -- (`norm_maximalRealSubfield_eq_mul_star`, the maximal real subfield being `ℚ`), hence for adeles
  -- by density.
  have h_norm (y : 𝔸f (QuadField d₀)) :
      finAdeleIncl _ E y * star (finAdeleIncl _ E y) = finAdeleIncl ℚ E (adeleNorm ℚ _ y) := by
    revert y
    refine denseRange_algebraMap_finAdele.eq fun i ↦ ?_
    simp [← map_mul, ← map_star_CM, ← norm_maximalRealSubfield_eq_mul_star, RingHom.ext_iff,
      ← Algebra.norm_eq_of_ringEquiv (CMExtension.equivMaximalRealSubfield ℚ _)]
  simp [smul_one_eq_diagonal, h_norm, starRingEnd_apply]

/-- The scalar matrix `centralScalar x` of a finite idele x of K₀ is a unitary similitude. -/
lemma mem_GU_centralScalar (x : (𝔸f (QuadField d₀))ˣ) : centralScalar x ∈ GU E n :=
  mem_GU_of_gram_eq _ (conjTranspose_centralScalar_mul_centralScalar x)

/-- For a finite idele x of K₀ and a rational c equal to the idelic absolute value of the norm of x
to ℚ, the scalar matrix `centralScalar x` is a frame for the scalar form c·1. -/
lemma isScalarFrame_centralScalar (x : (𝔸f (QuadField d₀))ˣ) {c : ℚ}
    (hc : c = finIdeleAbs (x.map (adeleNorm ℚ (QuadField d₀)))) :
    IsScalarFrame (centralScalar x : GL n (𝔸f E)) c :=
  isScalarFrame_of_gram_eq _ (conjTranspose_centralScalar_mul_centralScalar x) hc

/-- For a finite idele x of K₀, both `mem_GU_centralScalar` and `isScalarFrame_centralScalar`:
`centralScalar x` is a unitary similitude, and a frame for c·1 whenever the rational c is the
idelic absolute value of the norm of x to ℚ. -/
lemma centralScalar_mem_GU (x : (𝔸f (QuadField d₀))ˣ) :
    centralScalar x ∈ GU E n ∧
    ∀ c : ℚ,
      c = finIdeleAbs (x.map (adeleNorm ℚ (QuadField d₀))) →
      IsScalarFrame (centralScalar x : GL n (𝔸f E)) c :=
  ⟨mem_GU_centralScalar x, fun _ hc ↦ isScalarFrame_centralScalar x hc⟩

/-- The Hecke element `τ_{w,j} = heckeSum n k w j` is a combination of the elements
`invHeckeIsogeny w U`. -/
lemma heckeSum_mem_spanOn {j : ℕ} : heckeSum n k w j ∈ spanOn k (range (invHeckeIsogeny w)) :=
  sum_mem fun U _ ↦ Submodule.subset_span ⟨invHeckeIsogeny w U, ⟨U, rfl⟩, rfl⟩

/-- Let `x` be a unit of the completion at `w`, and let `u` be a place whose restriction to `K₀` is
not the conjugate of that of `w`. Then the `u`-component of the scalar matrix `centralScalar` of
the norm of the local idele of `x` is `1`. -/
lemma evalAt_centralScalar_of_ne {w u : FinPlace E}
    (h_below : u.below (QuadField d₀) ≠ star (w.below (QuadField d₀))) (x : (LocField w)ˣ) :
    (centralScalar (n := n) ((locIdele w x).map (adeleNorm (QuadField d₀) E))).map
      (evalAt u) = 1 := by
  -- The norm of a local idele is local at `w.below _`. Since `centralScalar` conjugates, the value
  -- is read at `star u`, which does not lie above that place.
  ext1
  simp (disch :=
    grind [below_star, star_star]) [adeleNorm_locIdele, adeleMap_apply _ rfl, starRingEnd_apply]

/-- The matrix of the inverse of `centralScalar x` is the scalar matrix of the conjugate of
`x⁻¹`. -/
lemma val_inv_centralScalar (x : (𝔸f (QuadField d₀))ˣ) :
    (((centralScalar (n := n) x)⁻¹ : GL n (𝔸f E)) : Matrix n n (𝔸f E)) =
      diagonal fun _ : n ↦
        starRingEnd (𝔸f E) (finAdeleIncl (QuadField d₀) E ((x⁻¹ : (𝔸f (QuadField d₀))ˣ) : 𝔸f _)) :=
  rfl

lemma val_inv_conjAtSplit (g : GL n (LocField (w : FinPlace E))) :
    (((conjAtSplit w g)⁻¹ : GL n (𝔸f E)) : Matrix n n (𝔸f E)) =
      ((singleGL (w : FinPlace E) g : Matrix n n (𝔸f E)) *
        star (singleGL (w : FinPlace E) g⁻¹ : Matrix n n (𝔸f E)))ᵀ :=
  rfl

/-- For a split finite place w of E and a subspace U of k_wⁿ of dimension r, where k_w is the
residue field at w, the matrix `invHeckeIsogeny w U` lies in `GUPlus E n`: it is a similitude whose
inverse has integral entries. This matrix is the scalar matrix of the conjugate of the (−r)-th power
of `uniformizerNorm w`, the norm to K₀ of the idele that is a uniformiser at w and 1 elsewhere,
times `conjAtSplit w` of the transpose of `basicCosetRep U`, an integral matrix at w whose
determinant has order r. -/
lemma invHeckeIsogeny_mem_GUPlus (w : SplitFinPlace E)
    (U : Submodule (ResField (w : FinPlace E)) (n → ResField (w : FinPlace E))) :
    invHeckeIsogeny w U ∈ GUPlus E n := by
  -- Put `D = (basicCosetRep U)ᵀ` and `q = uniformizerNorm w`. The inverse of `invHeckeIsogeny w U`
  -- is the transpose of the product of `singleGL w D` and the conjugate transpose of
  -- `q ^ dim U • singleGL w D⁻¹`; both are integral.
  obtain ⟨h_int, -, h_det⟩ := (basicCosetRep_mem_and_residueKer_eq U).left
  have h_mul_locGL_mem (g : GL n (LocField w.1)) (a : 𝔸f E) (ha : a ∈ Ô E)
      (hg : ∀ i j : n, v (a w * g i j) ≤ 1) (i j : n) :
      a * singleGL _ g i j ∈ Ô E := by
    rw [mem_Ô, ← and_forall_ne w.1]
    by_cases h_ij : i = j <;> simp_all [singleGL, mem_Ô]
  -- `q` is integral, and its image in the adeles of `E` is not a unit at `w`.
  have h_loc_mem : ((locIdele w.1 (uniformizer w.1) : (𝔸f E)ˣ) : 𝔸f E) ∈ Ô E := by
    simp +decide +contextual [mem_Ô, ← and_forall_ne w.1]
  have hq_int : (uniformizerNorm w).val ∈ Ô (QuadField d₀) := adeleNorm_mem_Ô h_loc_mem
  have hq_lt : v (finAdeleIncl (QuadField d₀) E (uniformizerNorm w).val w) < 1 := by
    -- `erw`: `norm_localNorm` meets `uniformizerNorm w` at the place below `w` only by unfolding
    -- `uniformizerNorm` and the local idele.
    erw [(isEquiv_comap_locMap _ rfl).lt_one_iff_lt_one, ← toNormedField.norm_lt_one_iff,
      norm_localNorm]
    simp +decide
  -- `D⁻¹ = (det D)⁻¹ • adjugate D`, and `q ^ dim U` absorbs `det D`, of order `dim U` at `w`.
  have h_inv (i j : n) :
      v (finAdeleIncl (QuadField d₀) E ((uniformizerNorm w).1 ^ finrank (ResField w.1) U) w *
        (transposeGL (basicCosetRep U))⁻¹ i j) ≤ 1 := by
    have h_adj : v ((basicCosetRep U).1ᵀ.adjugate i j) ≤ 1 :=
      (IsIntMatrix.transpose (R := (LocInt _).1) h_int).adjugate i j
    have h_pow := pow_le_one' (v_uniformizer_inv_mul_le_one_iff.2 hq_lt) (finrank (ResField w.1) U)
    simpa [mul_comm (exp _), inv_def, h_det, mul_pow, mul_assoc] using mul_le_one' h_pow h_adj
  refine ⟨mul_mem (mem_GU_centralScalar _) (conjAtSplit_mem_GU _), ?_⟩
  unfold invHeckeIsogeny
  -- write the inverse as the transpose of `singleGL w D * (q ^ dim U • singleGL w D⁻¹)ᴴ`
  rw [_root_.mul_inv_rev, Units.val_mul, val_inv_centralScalar, ← smul_eq_mul_diagonal,
    val_inv_conjAtSplit, ← transpose_smul, ← mul_smul_comm, starRingEnd_apply, ← star_smul]
  refine IsIntMatrix.transpose (.mul ?_ (.conjTranspose ?_))
  · have h_loc : ∀ i j : n,
        (singleGL _ (transposeGL (basicCosetRep U)) : Matrix n n (𝔸f E)) i j ∈ Ô E := by
      simpa [h_int] using h_mul_locGL_mem (transposeGL (basicCosetRep U)) 1
    exact h_loc
  · exact h_mul_locGL_mem _ _ ((adeleMap_mem_Ô _).2 (pow_mem hq_int _)) h_inv

end

open _root_.LinearMap _root_.Submodule

/-! ### The operators on the base of a model -/

end New.Variety

end LocalHecke

/-!
## Adelic torsion and multiplication by integers

Degrees and torsion on the abelian schemes of a family `X : New.ThetaFamily D Z τ`.

`New.ThetaObject X T` is a point `T ⟶ Z` of the base `Z` of the family. For such a point `y`,
`y.groupScheme` is the abelian scheme over `T` pulled back along it, and `𝟙_ _ ⟶ y.groupScheme` is
the group of its sections. `New.AdelicTorsion E n` is the module `(𝔸f E / Ô E)ⁿ`, an adelic model of
`(E / 𝓞 E)ⁿ`.
-/

/-! ## Levels for finitely many isogenies, torsion classes and finite index -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.DefiniteTrace
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Variety.DefiniteClass end GRHReadable.New.Variety.DefiniteClass
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trace formula for algebraic forms, finiteness of signed frame classes, the definite side

This file gives a trace formula for a Hecke operator on a finite-dimensional space of algebraic
forms, computed from class representatives with weights. It also shows that only finitely many
double cosets GL_n(E) x (GU ∩ V), with V an open subgroup, contain a signed frame. These results
serve the definite side of the comparison of traces. There the trace of a regular Hecke element on
forms supported on definite frames is written as a sum over orbits of triples.

## Main definitions and results

* `New.trace_eq_weighted_sum`: the trace of the twisted Hecke operator `T` on a finite-dimensional
  space of algebraic forms, from representatives `r i` with weights `w i`.
* `New.Variety.finite_isSignedFrame_classes`: for an open subgroup V, only finitely many double
  cosets GL_n(E) x (GU ∩ V) contain a signed frame.
* `New.Variety.definiteForms`: the forms with values in a representation `ξ` of `GL n E` that
  are left `GL n E`-equivariant, vanish off the definite frames and are right invariant under the
  level.
* `New.Variety.definiteForms.rep`: the action of the Hecke algebra `New.Variety.heckeAlgebra` on it.
* `New.Variety.finite_definiteForms`, `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`: finite dimension, finite support and the
  trace formula.

Notions from other files:
* `New.levelSpace π K`: The vectors fixed by the subgroup `K` under the representation `π`; here
  `π` is `New.rightRegular`, the action of `G` on functions `G → W` by right translation.
* `New.Variety.GU`: The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some
  rational `c > 0` and unit `ε` of `Ẑ`, that is, the frames of the forms `c • 1`.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.IsRegularHecke`: a(x⁻¹y⁻¹xK) ≠ 0 forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## Trace of a Hecke operator from weighted class representatives

The identity of a space `M` of equivariant forms is written as a weighted sum of maps that factor
through `W` by evaluation at representatives `r i`; the trace then moves over to `W`.
-/

/-!
## Finiteness of double cosets carrying signed frames

An element `x` is a frame for a rational matrix β (`New.Variety.IsFrameFor`) if xᴴ β x is a unit of
Ẑ times the identity. `New.Variety.IsSignedFrame x ℓ` asks for such a β that is positive definite at
all infinite places other than the base place v₀ given by `CMBase E`, and such that β ℓ is positive
definite at v₀.
-/

section FiniteClasses

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.QuotientGroup _root_.Units _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Core

/-- Let `V` be an open subgroup of `GL_n(𝔸f E)`. The elements `x` that are signed frames for some
complex matrix `ℓ` (`New.Variety.IsSignedFrame`: `x` is a frame for some form `β` over `E` with
positivity conditions) lie in finitely many double cosets `GL_n(E) x (GU E n ⊓ V)`. Here `GU E n` is
the unitary similitudes `g` with `gᴴ g` a scalar finite idele of `ℚ`, and `GL_n(E)` acts on the left
through its diagonal embedding `toFinGL`. -/
lemma New.Variety.finite_isSignedFrame_classes {E n : Type} [Field E] [CMBase E] [Fintype n]
    [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} (hV : V.IsOpen) :
    (DoubleCoset.mk toFinGL.range (GU E n ⊓ V) ''
      {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ}).Finite := by
  -- Mahler's criterion moves a frame by a rational matrix so that its form lies in a finite set
  -- `F`, and the frame lies in a compact set, which meets finitely many cosets of `V`. Two frames
  -- for one form in one coset of `V` differ by an element of `GU E n ⊓ V`. `rep β q` is a frame
  -- for `β` in the coset `q`, if there is one.
  let rep (β : Matrix n n E) (q : GL n (𝔸f E) ⧸ V) : GL n (𝔸f E) :=
    Classical.epsilon fun x : GL n (𝔸f E) ↦ IsFrameFor β x ∧ (x : GL n (𝔸f E) ⧸ V) = q
  obtain ⟨B, hB, h_gram_mem⟩ := exists_isCompact_gram_mkAdelicGL_mem E n
  obtain ⟨F, C, Cf, hF, -, hCf, h_mahler⟩ := exists_isBoundedDualBasis hB
  refine (hF.image2 (fun β q ↦ ⟦rep β q⟧) (finite_quotient_image_of_isCompact hV hCf)).subset ?_
  -- `x` is a signed frame for the rational form `J₀`
  rintro _ ⟨x, ⟨_ℓ, J₀, h_frame, h_sig⟩, rfl⟩
  -- The form `J₀` is positive definite at a place `v ≠ v₀`, so it is an invertible matrix `J`.
  obtain ⟨v, hv⟩ : ∃ v : NumberField.InfinitePlace E, v ≠ v₀ := exists_ne v₀
  have h_pos : (J₀.map (Φ v)).PosDef := by simpa [hv] using h_sig v
  obtain ⟨J, rfl⟩ : IsUnit J₀ := isUnit_of_mapMatrix _ h_pos.isUnit
  -- Mahler's criterion applies to the adelic frame `g = (a, x)`, whose Gram matrix lies in `B`.
  obtain ⟨a, ha⟩ := h_gram_mem J x h_frame
  let g : GL n (𝔸 E) := mkAdelicGL (a, x)
  obtain ⟨Z, s, hZ⟩ : ∃ (Z : GL n E) (s : Finset n), IsBoundedDualBasis F C Cf J g Z s :=
    h_mahler J g ha
  -- As `Zᴴ J Z` is positive definite at `v`, no vector of `Z` is isotropic, so `s = ∅`.
  have h_conj : ((Z.val.map (Φ v))ᴴ * J.val.map (Φ v) * Z.val.map (Φ v)).PosDef :=
    (Z.map (Φ v)).isUnit.posDef_star_left_conjugate_iff.mpr h_pos
  obtain rfl : s = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi ↦ (h_conj.diag_pos (i := i)).ne' ?_
    simpa [mul_apply] using congrArg (Φ v) (hZ.isotropic i hi i hi)
  -- With the dual basis `Y`, `y = Y⁻¹ x` lies in `Cf` and is a frame for the form `β ∈ F`, and so
  -- is the representative `r = rep β y` of its coset.
  let Y : GL n E := formDual J Z
  let β : Matrix n n E := Y.valᴴ * J.val * Y.val
  let y : GL n (𝔸f E) := toFinGL Y⁻¹ * x
  have hβ_mem : β ∈ F := by simpa [formDualOff, projectionOff] using hZ.gram_mem
  have h_finite_part : finitePartGL (Y⁻¹.map toAdele * g) = y := by aesop
  have hy_mem : y ∈ Cf := by
    rw [← h_finite_part]
    exact hZ.finitePart_mem
  have hy : IsFrameFor β y := (IsFrameFor.conj_iff y Y).mpr (by simpa [y] using h_frame)
  obtain ⟨hr, hr_coset⟩ :
      IsFrameFor β (rep β y) ∧ (rep β y : GL n (𝔸f E) ⧸ V) = (y : GL n (𝔸f E) ⧸ V) :=
    Classical.epsilon_spec (p := fun x ↦ IsFrameFor β x ∧ (x : GL n (𝔸f E) ⧸ V) = y) ⟨y, hy, rfl⟩
  -- `x = Y y`, so `x` and `r` lie in one double coset.
  refine ⟨β, hβ_mem, y, ⟨y, hy_mem, rfl⟩, ?_⟩
  have hx : x = toFinGL Y * y := by simp [y]
  rw [hx]
  exact doubleCoset_mk_eq_of_isFrameFor hr hy hr_coset Y

end FiniteClasses

/-!
## Definite forms, their Hecke action and their trace

Conventions: `New.Variety.IsSignedFrame x 1` says that `x` is a frame for a rational form that is
positive definite at every infinite place (a definite frame).
-/

section DefiniteTrace

open _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.Quotient _root_.Set.Quotient _root_.Submodule

open scoped _root_.NumberField

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] (𝔑 : 𝓞 E) {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

/-- Forms on the definite frames: the functions `φ` from `GL n` of the finite adeles to `W`
such that `φ (y x) = ξ y (φ x)` for `y` in `GL n E`; `φ x = 0` unless
`New.Variety.IsSignedFrame x 1` holds, that is, unless `x` is a frame for a totally positive
definite rational form (the submodule `pi S ⊥` asks for vanishing on `S`); and `φ (x k) = φ x`
for `k` in the principal level `levelGU n 𝔑`. -/
abbrev definiteForms : Submodule ℂ (GL n (𝔸f E) → W) :=
  -- left equivariance under `GL n E`
  ξ.coindV toFinGL ⊓
    -- vanishing at every `x` that is not a definite frame
    Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥ ⊓
    -- right invariance under the level
    levelSpace (rightRegular ℂ (GL n (𝔸f E)) W) (levelGU n 𝔑)

/-- The action of the Hecke algebra of level `𝔑` on definite forms by right translation. Its
elements `a` are supported on `GUPlus E n`, and their coset function is left
`levelGU n 𝔑`-invariant. -/
def definiteForms.rep : Representation ℂ (heckeAlgebra n ℂ 𝔑) (definiteForms 𝔑 ξ) :=
  Representation.subrepresentation
    ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.comp (heckeAlgebra n ℂ 𝔑).val).toMonoidHom
    (definiteForms 𝔑 ξ) fun a φ hφ ↦ by
      -- `a` is supported on `GUPlus E n` (`ha_span`) and its coset function is left
      -- `K`-invariant (`ha_fixed`).
      obtain ⟨ha_span, ha_fixed⟩ := a.prop
      obtain ⟨hφ_equivariant_support, hφ_level⟩ := hφ
      refine ⟨?_, ha_fixed hφ_level⟩
      -- Equivariance and support are preserved by each right translation by an element of `GUPlus`,
      -- hence by their linear combinations.
      refine (comap ((rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom.toLinearMap.flip φ)
        (ξ.coindV toFinGL ⊓ Submodule.pi {x : GL n (𝔸f E) | ¬IsSignedFrame x 1} ⊥)).span_le.mpr ?_
        ha_span
      -- `↓` rewrites the image inclusion first, before the rest unfolds.
      simp_all [↓image_subset_iff, isSignedFrame_mul_iff 1, GUPlus, mul_assoc, subset_def, ratConj]

variable (n) in
/-- The definite classes: the double cosets `GL n E \ GL n (𝔸f E) / K`, with `K = levelGU n 𝔑`,
whose chosen representative is a definite frame. -/
abbrev DefiniteClass : Type :=
  {c : DoubleCosets toFinGL.range (levelGU n 𝔑) // IsSignedFrame c.out 1}

end New.Variety

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

/-- At a neat level `𝔑` there are only finitely many definite classes. -/
lemma finite_definiteClass (hN : IsNeat n 𝔑) : Finite (DefiniteClass n 𝔑) := by
  -- The definite classes are among the classes of signed frames, which are finitely many.
  have h_classes_finite : (DoubleCoset.mk toFinGL.range (levelGU n 𝔑) ''
      {x : GL n (𝔸f E) | ∃ ℓ : Matrix n n ℂ, IsSignedFrame x ℓ}).Finite :=
    finite_isSignedFrame_classes (isOpen_congruenceGL_span hN.ne_zero)
  exact Set.Finite.to_subtype (h_classes_finite.subset fun c hc ↦ ⟨c.out, ⟨1, hc⟩, c.out_eq⟩)

namespace DefiniteClass

/-- The chosen representative `x_j` of the definite class `j`. -/
def frame (j : DefiniteClass n 𝔑) : GL n (𝔸f E) := j.val.out

/-- The representative of a definite class is a definite frame. -/
lemma isSignedFrame_frame (j : DefiniteClass n 𝔑) : IsSignedFrame j.frame 1 := j.property

/-- The coset `y x_j K`. -/
def coset (j : DefiniteClass n 𝔑) (y : GL n E) : GL n (𝔸f E) ⧸ levelGU n 𝔑 :=
  QuotientGroup.mk (toFinGL y * j.frame)

/-- The coset `y x_j K` is `g K` if and only if `g⁻¹ y x_j` lies in `K = levelGU n 𝔑`. -/
lemma coset_eq_mk_iff {j : DefiniteClass n 𝔑} {y : GL n E} {g : GL n (𝔸f E)} :
    j.coset y = QuotientGroup.mk g ↔ g⁻¹ * (toFinGL y * j.frame) ∈ levelGU n 𝔑 :=
  eq_comm.trans QuotientGroup.eq

/-- At a neat level the coset `y x_j K` determines the class `j` and the rational matrix `y`. -/
lemma eq_and_eq_of_coset_eq (hN : IsNeat n 𝔑) {i j : DefiniteClass n 𝔑} {y z : GL n E}
    (h_coset : i.coset y = j.coset z) : i = j ∧ y = z := by
  have h_mem : i.frame⁻¹ * toFinGL (y⁻¹ * z) * j.frame ∈ levelGU n 𝔑 := by
    simpa [mul_assoc] using QuotientGroup.eq.mp h_coset
  -- By neatness only `1` fixes the coset of a definite frame.
  have h_free (γ : GL n E) (hγ : j.frame⁻¹ * toFinGL γ * j.frame ∈ levelGU n 𝔑) : γ = 1 :=
    hN.eq_one_of_mem_levelGU j.isSignedFrame_frame hγ (by simp [ratConj])
  obtain ⟨h_class, h_one⟩ : i.val = j.val ∧ y⁻¹ * z = 1 :=
    eq_and_eq_one_of_doubleCoset_rep out_eq h_free (y⁻¹ * z) h_mem
  exact ⟨Subtype.ext h_class, inv_mul_eq_one.mp h_one⟩

end DefiniteClass

open _root_.GRHReadable.New.Variety.DefiniteClass

end New.Variety

end DefiniteTrace

end
end GRHReadable
end


