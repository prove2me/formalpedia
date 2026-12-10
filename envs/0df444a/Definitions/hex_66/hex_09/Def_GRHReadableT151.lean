-- Prove2me | Definitions.hex_66.hex_09.Def_GRHReadableT151
-- name    : GRHReadableT151
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:46:35.59609+00:00
-- url     : https://prove2.me/theorems/66095f0b-6135-5f17-adc5-6f226e06ba5b
-- title:
--   Definitions bundle GRHReadableT151 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 53 declarations of that development: 11 definitions, 1 instance and 41 theorems. The definitions and types are `GRHReadable.New.Exchange.RowColExchangeIdentity`, `GRHReadable.New.Exchange.adjointCoords`, `GRHReadable.New.Exchange.adjointDatum`, `GRHReadable.New.Exchange.equalRankThetaRatio`, `GRHReadable.New.Exchange.lValueProdInt`, `GRHReadable.New.Exchange.realSlice`, `GRHReadable.New.Exchange.stdKernelForm`, `GRHReadable.New.Exchange.zetaIntegrand`, `GRHReadable.New.Filling.framePerpToX₀`, `GRHReadable.New.Grading.agreeingClasses`, `GRHReadable.New.Seesaw.tripleWeil`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.GLn.Dual`, `Lib.SiegelWeil.Tower.FiniteTateIntegral`, `Lib.SiegelWeil.Tower.LargeSideConstantTerm`, `Lib.SiegelWeil.Tower.RealConeIntegral`, `Lib.Weil.DualPair.Flip`, `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.DualPair.TwoEdges`, `Lib.Weil.Lift`, `Lib.Weil.MixedModel.AdaptedSplitting`, `Lib.Weil.MixedModel.Slices`, `Lib.Weil.Periods.BesselIntegral`, `Lib.Weil.Periods.ConstantTerm`, `Lib.Weil.Periods.GradedLattice`, `Lib.Weil.Periods.Unfolding`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.RealVectors`, `New.Determinant.Exchange.RemovingPlanes`, `New.Determinant.Exchange.TheoremForPartners`, `New.Spanning.Unfolding.TermStructure`, `New.UpperBound.Seesaw.IntegralAsCosetSum`, `New.UpperBound.Seesaw.Sandwich`, `New.UpperBound.Seesaw.StandardLines`.
--
--   **Imports.** It imports the bundles `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT130`, `GRHReadableT133`, `GRHReadableT134` and `GRHReadableT135` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT163`, `GRHReadableT164`, `GRHReadableT165` and `GRHReadableT166`; the proofs of `GRHReadable.New.Filling.IsNearPairOverAgreeingBlock.corank_le_and_pairDiscriminant_le`, `GRHReadable.New.Filling.linkSecondMoment_le_of_le_meetNorm`, `GRHReadable.New.Filling.nonempty_linkSplitting`, `GRHReadable.New.Filling.pairDiscriminant_sq_le` and `GRHReadable.New.Filling.secondMoment_remainingTerms_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_ff.hex_5b.Def_GRHReadableT129
import Definitions.hex_f8.hex_0c.Def_GRHReadableT130
import Definitions.hex_81.hex_33.Def_GRHReadableT133
import Definitions.hex_f2.hex_4c.Def_GRHReadableT134
import Definitions.hex_f7.hex_27.Def_GRHReadableT135

section
-- module Solutions.GRHReadable.Lib.GLn.Dual
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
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

section DualWeights

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

section Parameter

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ κ' : Φ → ℕ → ℕ} {e e' : Φ → ℤ} {l : Φ → n → ℤ}

/-- If `l` and `-l` list the parameters (`New.IsHCParam`) of `(κ, e)` and `(κ', e')`, then each
parameter is the negative of the other read backwards: for `p + q + 1 = card n`, entry `p` of the
parameter of `(κ', e')` is minus entry `q` of that of `(κ, e)`. -/
lemma IsHCParam.hcParameter_rev (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {p q : ℕ} (hpq : p + q + 1 = card n) :
    hcParameter κ' e' (card n) w p = -hcParameter κ e (card n) w q := by
  classical
  -- Entry `q` of the parameter of `(κ, e)` sits at the index `i` of position `q` for `l`; for
  -- `-l` that index has the reversed position `p`.
  obtain ⟨f, hf⟩ : ∃ f : n ≃ Fin (card n), ∀ a : n,
      decreasingPosition (l w) a = f a ∧ decreasingPosition (-l w) a = (f a).rev :=
    exists_equiv_decreasingPosition (hl w).left
  obtain ⟨i, hi_pos, hi_val, -⟩ : ∃ i : n, decreasingPosition (l w) i = q ∧
      l w i = hcParameter κ e (card n) w q ∧ ∀ x < l w i, q < #{k : n | x < l w k} :=
    hl.exists_decreasingPosition_eq w (by omega)
  obtain ⟨hf_pos, hf_rev⟩ := hf i
  have hi_rev : decreasingPosition (-l w) i = p := by
    rw [hf_rev, Fin.val_rev, ← hf_pos, hi_pos]
    omega
  rw [← hi_val, ← hi_rev]
  exact (hl_neg.eq_hcParameter w i).symm

/-- If `l` and `-l` list the parameters of `(κ, e)` and `(κ', e')`, the diagrams are dual: for
`1 ≤ j < card n`, `κ` has as many columns of height `j` as `κ'` has of height `card n - j`. -/
lemma IsHCParam.columns_eq_of_neg (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {j : ℕ} (hj : j ∈ Ico 1 (card n)) : κ w j = κ' w (card n - j) := by
  obtain ⟨hj_pos, hj_lt⟩ := mem_Ico.mp hj
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = q + 1 := ⟨j - 1, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, card n - (q + 1) = p + 1 := ⟨card n - (q + 1) - 1, by omega⟩
  have h_step : hcParameter κ e (card n) w q - hcParameter κ e (card n) w (q + 1) =
      2 * κ w (q + 1) + 2 := hcParameter_sub_succ w hj_lt
  have h_step' : hcParameter κ' e' (card n) w p - hcParameter κ' e' (card n) w (p + 1) =
      2 * κ' w (p + 1) + 2 := hcParameter_sub_succ w (by omega)
  -- Both entries of the parameter of `(κ', e')` are minus the entries of that of `(κ, e)`, read
  -- backwards.
  have h_rev_p : hcParameter κ' e' (card n) w p = -hcParameter κ e (card n) w (q + 1) :=
    hl.hcParameter_rev hl_neg w (by omega)
  have h_rev_succ : hcParameter κ' e' (card n) w (p + 1) = -hcParameter κ e (card n) w q :=
    hl.hcParameter_rev hl_neg w (by omega)
  rw [hp]
  omega

/-- If `l` and `-l` list the parameters of `(κ, e)` and `(κ', e')`, the determinant exponents
add up to minus the length of the first row of `κ'`: `e' w + e w = -∑_{1 ≤ j < card n} κ' w j`. -/
lemma IsHCParam.add_eq_neg_sum_of_neg [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) (w : Φ) : e' w + e w = -∑ j ∈ Ico 1 (card n), (κ' w j : ℤ) := by
  -- Compare the first entry of the parameter of `-l` with the last entry of that of `l`.
  obtain ⟨q, hq⟩ : ∃ q : ℕ, card n = q + 1 := Nat.exists_eq_succ_of_ne_zero card_ne_zero
  have h_first : diagramWeight (fun _ ↦ card n) κ' (w, 0) = ∑ j ∈ Ico 1 (card n), κ' w j := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have h_last : diagramWeight (fun _ ↦ card n) κ (w, q) = 0 := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hq]
  have h_rev : hcParameter κ' e' (card n) w 0 = -hcParameter κ e (card n) w q :=
    hl.hcParameter_rev hl_neg w (by omega)
  simp only [hcParameter, h_first, h_last, Nat.cast_sum] at h_rev
  omega

end Parameter

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}

/-- Let `l` list twice the Harish-Chandra parameter of `(κ, e)`, and `-l` that of `(κ', e')`, in the
sense of `New.IsHCParam`: at each place the entries are distinct values of `hcParameter` at
positions `< card n`. Then some integer matrix `A` makes `v' ⬝ᵥ A *ᵥ v` a duality between the
weights `(κ', e')` and `(κ, e)`, normalised at the highest vector of `l` (`New.IsDualPairing`). It
does so invariantly, computing `New.ofAlgForm` at `-l`, invertibly up to the hook number, and
isometrically. -/
lemma exists_isDualPairing_of_isHCParam [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) :
    ∃ A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ, IsDualPairing κ κ' e e' l A := by
  -- Numbering the indices by decreasing `l` numbers them backwards for `-l`, so `κ'` is dual to
  -- `κ`. The pairing is `A = G * J`, with `G` the Gram matrix and `J` the duality of frames.
  have h_enum (w : InfinitePlace E) : ∃ f : n ≃ Fin (card n), ∀ a : n,
      decreasingPosition (l w) a = f a ∧ decreasingPosition (-l w) a = (f a).rev :=
    exists_equiv_decreasingPosition (hl w).left
  choose p hp using h_enum
  -- `J` is a unimodular isometry, and over a field it matches the evaluation vectors at the two
  -- numberings and intertwines `g` with its inverse transpose.
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ, GL.IsDualIsometry p J :=
    exists_isDualIsometry p (hl.columns_eq_of_neg hl_neg)
  obtain ⟨J', -, h_left_inv⟩ := hJ.exists_inv
  let G : Matrix (WeylIndex n κ') (WeylIndex n κ') ℤ := weylGram (fun _ ↦ n) κ'
  let A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ := G * J
  have h_inv (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
      (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
      weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v = v' ⬝ᵥ A.map (↑) *ᵥ v := by
    -- The determinant power in the duality is `e' + e`.
    let j : Matrix (WeylIndex n κ') (WeylIndex n κ) R := J.map (↑)
    have h_dual : schur κ' (fun τ ↦ (g τ)⁻¹.valᵀ) * j = j * weylRep κ (fun τ ↦ e' τ + e τ) g := by
      simpa only [hl.add_eq_neg_sum_of_neg hl_neg, ← Nat.cast_sum] using hJ.equivariant g
    -- Move the determinant powers to the side of the inverse transpose.
    have h_schur : (∏ τ, (g τ).det ^ e τ)⁻¹ • (∏ τ, (g τ).det ^ e' τ)⁻¹ •
        (schur κ' (fun τ ↦ (g τ)⁻¹.valᵀ) * j) = j * schur κ fun τ ↦ (g τ).val := by
      simpa [weylRep, ← inv_smul_eq_iff, mul_smul, _root_.zpow_add, prod_mul_distrib] using h_dual
    -- Move `schur κ' g` across `G` by `weylGramOver_mul_schur`; it cancels the inverse transpose.
    rw [map_intCast_mul_mulVec, map_intCast_mul_mulVec]
    change weylRep κ' e' g *ᵥ v' ⬝ᵥ weylGramOver *ᵥ j *ᵥ weylRep κ e g *ᵥ v =
      v' ⬝ᵥ weylGramOver *ᵥ j *ᵥ v
    simp [weylRep, weylGramOver_mul_schur, dotProduct_mulVec, vecMul_mulVec,
      ← transpose_mul, ← h_schur, ← Matrix.mul_assoc]
  -- Pairing with `A *ᵥ v` is the Hermitian product with `star (J *ᵥ v)`, as `G` is symmetric.
  have h_pair (v : WeylIndex n κ → ℂ) (u : WeylIndex n κ' → ℂ) :
      u ⬝ᵥ A.map (↑) *ᵥ v = gramForm (star (J.map (↑) *ᵥ v)) u := by
    rw [map_intCast_mul_mulVec, gramForm_apply, star_star, ← dotProduct_transpose_mulVec,
      weylGram_isSymm.map]
  refine ⟨A, h_inv, fun s η x g ↦ ?ofAlgForm, ?left_inverse,
    fun v ↦ ⟨star (J.map (↑) *ᵥ v), ?norm, h_pair v⟩⟩
  case ofAlgForm =>
    calc ofAlgForm (-l) s η (x, g)
      _ = conjWeylRep κ' e' x⁻¹ (η.val g) ⬝ᵥ A.map (↑) *ᵥ highestVector κ l := by
        -- `J` sends the highest vector of `l` to the highest vector of `-l`.
        rw [algFormCoeff_apply, ← star_highestVector]
        simp [hp, h_pair, hJ.mulVec_weylEval, highestVector]
      _ = conjWeylRep κ' e' x (conjWeylRep κ' e' x⁻¹ (η.val g)) ⬝ᵥ
            A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) := (h_inv ℂ ..).symm
      _ = η.val g ⬝ᵥ A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) := by simp
  case left_inverse =>
    -- The matrix `F` of Fock pairings inverts `G` up to the hook number, and `J'` inverts `J`.
    let F : Matrix (WeylIndex n κ') (WeylIndex n κ') ℤ := of fun i j ↦
      fockPairing ℤ (nablaBasis ℤ (fun _ ↦ n) κ' i) (nablaBasis ℤ (fun _ ↦ n) κ' j)
    have h_fock : Fᵀ * G = hookNumber κ' (rankAt fun _ ↦ n) • 1 :=
      transpose_injective (by simp [F, G, weylGram_isSymm.eq, weylGram_mul_fockPairing])
    have h_left : J' * Fᵀ * A = hookNumber κ' (rankAt fun _ ↦ n) • 1 := by
      rw [Matrix.mul_assoc, ← Fᵀ.mul_assoc, h_fock, smul_mul, Matrix.one_mul, J'.mul_smul,
        h_left_inv]
    refine ⟨J' * Fᵀ, fun v ↦ ?_⟩
    rw [← map_intCast_mul_mulVec, h_left]
    simp [← diagonal_intCast]
  case norm =>
    -- Both squared norms are the real part of `star v ⬝ᵥ Jᵀ G J *ᵥ v`, as `J` is an isometry.
    calc weylNormSq (star (J.map (↑) *ᵥ v))
      _ = (star (J.map (↑) *ᵥ v) ⬝ᵥ A.map (↑) *ᵥ v).re := by rw [h_pair, gramForm_apply, weylNormSq]
      _ = weylNormSq v := by
        simp only [weylNormSq, ← hJ.gram_eq, A, G, map_intCast_mul_mulVec]
        -- `J` has integer entries, so `star (J *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Jᵀ *ᵥ w`.
        simp [star_mulVec_dotProduct, conjTranspose, transpose_map, Function.comp_def]

end New

end DualWeights
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaLiftConvergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Growth of theta kernels and convergence of theta lifts

This file proves growth estimates for theta kernels `(g, h) ↦ θ (ω (g, h) φ)` on the product of
the adelic groups of two spaces `S` and `T`, for a representation `ω`, a functional `θ` and a
vector `φ`. Using reduction theory, it first bounds the norm of `ω (g₀, γ g)`, for fixed `g₀` and
a suitable rational translate `γ g`, by a power of the height `New.Space.height` of `g`. The lift
`New.Space.lift` of a function `y` integrates the kernel against `y g` over `[S] = Γ_S \ G_S`.
For `y` of rapid decay the lift converges, the lifts from `S` and from `T` are transposes of each
other, and the adjoint of the lift for the Petersson products is the descent.

## Main definitions and results

* `New.ThetaKernel.moderate_growth`: the kernel grows at most like a power of the heights
  `New.Space.height`.
* `New.ThetaKernel.integrable_theta_mul`, `New.ThetaKernel.liftBilin`,
  `New.ThetaKernel.exists_clm_lift`: for `y` of rapid decay (`New.Space.rapidFunctions`) the lift
  converges, is bilinear in `φ` and `y`, and is continuous in `φ`.
* `New.ThetaKernel.integral_mul_lift_eq_integral_mul_lift_swap`,
  `New.ThetaKernel.petersson_lift_eq_petersson_descent`: the lifts from `S` and from `T` are
  transposes of each other, and the descent is the adjoint of the lift.

Notions from other files:
* `New.G`: The adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places; Γ = x⁻¹U(J)(E)x.
* `New.Space.IsAutomorphic`, `New.Space.IsRapid`: a function F is automorphic if it is continuous,
  left Γ-invariant and right invariant under an open subgroup of G_f; it is rapid if |F(g)|·ht(g)^B
  is bounded for every B, and moderate (`New.Space.IsModerate`) if |F(g)| ≤ C·ht(g)^A for some C and
  A.

## Relation to the literature

Known; see `Lib.Weil.DualPair.KernelDecay` for sources.
-/

noncomputable section

/-!
## Bounds on the operators of a theta kernel

Let `Θ` be a theta kernel (`New.ThetaKernel`) for spaces `S` and `V`, acting by ω on a Banach space.
-/

namespace New

/-! ## Convergence and adjointness of theta lifts of rapid functions -/

section Lift

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : Space E n s} {T : Space E n' t} {φ : X} {y : G E s → ℂ} {y' : G E t → ℂ}
  (K : ThetaKernel X S T)

namespace ThetaKernel

/-- Let y and F be of rapid decay for S and U, and w a `New.Space.ModerateWeight` from U to T, with
weight function `M = w.weightFn` and map `j = w.comparisonMap`. Then
`(v, g) ↦ M(v) F(v) θ(ω(g, j v) φ) y(g)` is integrable for the product of the quotient measures. -/
lemma integrable_prod_weightFn (hy : y ∈ S.rapidFunctions) {m : Type} [Fintype m] [DecidableEq m]
    {u : m → ℤˣ} {F : G E u → ℂ} {U : Space E m u} (w : U.ModerateWeight T)
    (hF : F ∈ U.rapidFunctions) (φ : X) :
    Integrable (fun p : G E u × G E s ↦ (⇑w.weightFn * F) p.1 *
      (K.θ (K.ω (p.2, w.comparisonMap p.1) φ) * y p.2)) (U.quotMeasure.prod S.quotMeasure) := by
  -- The integrand is continuous and bounded: the height of `w.comparisonMap v` is at most a
  -- multiple of that of `v`, and the rapid decay of `w.weightFn * F` absorbs its power.
  obtain ⟨C, A, h_bound⟩ := K.exists_norm_theta_mul_le hy
  obtain ⟨B, h_ht⟩ := w.height_le
  obtain ⟨⟨hF_cont, -⟩, hF_rapid⟩ : U.IsAutomorphic F ∧ U.IsRapid F := hF
  obtain ⟨⟨hy_cont, -⟩, -⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  obtain ⟨D, h_decay⟩ : ∃ D : ℝ, ∀ v : G E u, ‖(⇑w.weightFn * F) v‖ * U.height v ^ A ≤ D :=
    hF_rapid.mul w.isModerate A
  refine .of_bound (by fun_prop) (D * |B ^ A| * |C| * ‖φ‖) (.of_forall fun (v, g) ↦ ?_)
  have hv_pos : 0 < U.height v := U.height_pos v
  have hj_pos : 0 < T.height (w.comparisonMap v) := T.height_pos _
  calc _ ≤ ‖(⇑w.weightFn * F) v‖ * ((U.height v * B) ^ A * |C| * ‖φ‖) := by
        grw [norm_mul, h_bound, h_ht]
    _ = ‖(⇑w.weightFn * F) v‖ * U.height v ^ A * B ^ A * |C| * ‖φ‖ := by ring
    _ ≤ _ := by grw [le_abs_self (B ^ A), h_decay]

/-- For a kernel (ω, θ), y automorphic and rapid on S, and y' automorphic and rapid on T, ∫_{[T]}
y'·(lift of y by φ) equals ∫_{[S]} y·(transposed lift of y' by φ). -/
lemma integral_mul_lift_eq_integral_mul_lift_swap (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ T.rapidFunctions) :
    ∫ h : G E t, y' h * lift K φ y h ∂T.quotMeasure =
      ∫ g : G E s, y g * lift K.swap φ y' g ∂S.quotMeasure := by
  -- Fubini for `y' h * K.θ (K.ω (g, h) φ) * y g`, integrable by `integrable_prod_weightFn` for the
  -- weight `1` and the identity map.
  let w : T.ModerateWeight T := ⟨1, .id _, ⟨1, 0, by simp⟩, ⟨1, by simp⟩⟩
  have h_int : Integrable (fun p : G E t × G E s ↦ y' p.1 * (K.θ (K.ω (p.2, p.1) φ) * y p.2))
      (T.quotMeasure.prod S.quotMeasure) := by
    simpa [w] using K.integrable_prod_weightFn hy w hy' φ
  calc _ = ∫ h, ∫ g, y' h * (K.θ (K.ω (g, h) φ) * y g) ∂S.quotMeasure ∂T.quotMeasure := by
        simp [lift, ← integral_const_mul]
    _ = ∫ g, ∫ h, y' h * (K.θ (K.ω (g, h) φ) * y g) ∂T.quotMeasure ∂S.quotMeasure :=
        integral_integral_swap h_int
    _ = _ := by simp [mul_comm, mul_left_comm, lift, ← integral_const_mul]

end ThetaKernel

end Lift

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.AdaptedSplitting
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adapted splittings: hyperbolic polarisation, Hom spaces, composition and stages

A splitting `D : V'.Splitting V p` (`New.Space.Splitting`) writes a hermitian space `V'` as `V` plus
`p` hyperbolic planes, by dual isotropic frames `D.l`, `D.k` and an isometry `D.i`. An adelic matrix
is `New.Exchange.IsOrthoIntegral` if it has orthonormal columns at the infinite places and integral
finite part. The splitting `D` is adapted, `New.Exchange.IsBaseAdapted D`, if its adelic frame
`(l, k, i)` has this property.

## Main definitions and results

* `New.hyperbolicSplitting`: the hyperbolic space `New.hyperbolicSpace E p` splits
  (`New.Space.Splitting`) over the zero space `New.stdSpace E Empty`. Here `l` is the first `p`
  basis vectors and `k` is the last `p` basis vectors.
* `New.Exchange.removePlanes`: the tautological splitting over V of the sum
  `New.Exchange.hyperbolicSum` of hyperbolic planes and V. An instance shows that the tautological
  splitting is adapted.
* `New.Exchange.adaptedHomBasis`: the change of basis `(x⁻¹)ᴴ ⊗ 1` given by the adelic frame `x` of
  `T`.
* `New.Exchange.homSlice_eq_adapted_slice`: the term `A.homSlice T x` is a mixed term of
  `A.homSource T`, after the change of basis `adaptedHomBasis p T`.
* `New.Exchange.isAdapted_homSource`: if `A` is adapted, `A.homSource T` is adapted in the basis
  `adaptedHomBasis p T`.
* `New.Exchange.exists_isBaseAdapted_reindex`,
  `New.Exchange.exists_isBaseAdapted_comp_removePlanes`: an adapted splitting with a single plane
  (`e : Unit ≃ p`) can be reindexed by `Unit`. An adapted splitting can be factored through `V` plus
  some of the planes.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames (`frameAt`) is `IsOrthoIntegral`.
* `New.Space.Splitting.homSource`: From a splitting (k, l, ι) of V over V₀, the splitting of
  Hom(V,T) over Hom(V₀,T) with frames J_T⁻¹⊗(kᴴJ)ᵀ, 1⊗(lᴴJ)ᵀ, 1⊗(J₀⁻¹ιᴴJ)ᵀ.
* `New.Space.Splitting.comp`: From splittings of V over V₀ (rank p) and V₀ over V₁ (rank q), the
  splitting of V over V₁ with frames (k, ik'), (l, il') and embedding ii'.
* `New.Space.Splitting.kCoord`, `lCoord`: the adelic matrices lᴴε, kᴴε (ε = `stdForm`), which send
  la + ιw + kb to b and to a; `iCoord`, built from ιᴴε and the signs, sends it to w.
* `New.Space.Splitting.homSlice`: `A.homSlice T x` is the zero term of `A.homSource T` after the
  Heisenberg operator of the map `x * A.kCoord` in `Hom(W', T)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

/-! ## The hyperbolic space as a splitting over the zero space -/

namespace New.Exchange

/-! ## Adapted splittings and the removal of all hyperbolic planes -/

/-!
## Adapted splittings of Hom spaces

Here `A` is a splitting of `W'` over `W`, `T` is a space, and `A.homSource T` is the induced
splitting of `Hom(W', T)`.
-/

section AdaptedHom

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Equiv

variable {E : Type _} [Field E] [CMType E] {n n' r : Type _} {p : Type _}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {W : Space E n s}
  {W' : Space E n' s'} (A : W'.Splitting W p) (T : Space E r t)

variable {M : Matrix n' n (𝔸 E)}

/-- In the basis `adaptedHomBasis p T`, the adelic frame of the induced splitting `A.homSource T`
(for the group element `1`) has the three column blocks `1 ⊗ₖ A.kCoordᵀ`,
`stdForm E t ⊗ₖ A.lCoordᵀ` and `1 ⊗ₖ A.iCoordᵀ`. -/
lemma frameAt_homSource :
    (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
      ((1 ⊗ₖ A.kCoordᵀ).fromCols (stdForm E t ⊗ₖ A.lCoordᵀ)).fromCols (1 ⊗ₖ A.iCoordᵀ) := by
  simp [Splitting.frameAt, homSource_iAdelic, mul_assoc, dualFrame, homSource_lAdelic,
    adaptedHomBasis, kroneckerGL, star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, homSource_kAdelic, ← conjTranspose_mul]

/-- The term `A.homSlice T x` is the mixed term `slice` of the induced splitting
`A.homSource T` at the vector of entries of `x` (`matrixToVec x`), after the change of basis
`adaptedHomBasis p T`. -/
lemma homSlice_eq_adapted_slice [WeilData E] (x : Matrix r p (𝔸 E)) :
    A.homSlice T x = (A.homSource T).slice ((adaptedHomBasis p T)⁻¹.valᴴ *ᵥ matrixToVec x) := by
  simp [slice, homSlice, kronecker_mulVec_eq_matrixToVec, homSource_lAdelic, adaptedHomBasis,
    kroneckerGL, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]

/-- If the splitting `A` of `W'` over `W` is adapted (`IsBaseAdapted`: its adelic frame is
orthonormal at the infinite places and integral at the finite places), then so is the induced
splitting `A.homSource T` of `Hom(W', T)` over `Hom(W, T)` (`Space.Splitting.IsAdapted`) for the
group element `1` and the change of basis `t = adaptedHomBasis p T = (x⁻¹)ᴴ ⊗ 1`, where `x` is the
adelic frame of `T`. That is, the matrix `(l (t⁻¹)ᴴ, k t, ι)` built from the frames of
`A.homSource T` has orthonormal columns at every infinite place and integral entries at every finite
place. -/
lemma isAdapted_homSource [h : IsBaseAdapted A] :
    (A.homSource T).IsAdapted 1 (adaptedHomBasis p T) := by
  -- Up to signs on rows and columns and a reordering `e` of the columns, the frame of the induced
  -- splitting is `1 ⊗ₖ Fᴴᵀ`, where `F` is the frame of `A`.
  let F : Matrix n' ((p ⊕ p) ⊕ n) (𝔸 E) := (A.lAdelic.fromCols A.kAdelic).fromCols A.iAdelic
  let e : ((r × p) ⊕ (r × p)) ⊕ (r × n) → r × ((p ⊕ p) ⊕ n) :=
    (prodSumDistrib r (p ⊕ p) n).symm ∘ Sum.map (prodSumDistrib r p p).symm id
  let ε : ((r × p) ⊕ (r × p)) ⊕ (r × n) → ℤˣ :=
    1 ⊕ᵥ (fun x : r × p ↦ t x.1) ⊕ᵥ fun x : r × n ↦ s x.2
  have h_kron : IsOrthoIntegral
      ((stdForm E fun x : r × n' ↦ s' x.2) * (1 : Matrix r r (𝔸 E)) ⊗ₖ Fᴴᵀ) :=
    .mul (.of_stdForm fun x : r × n' ↦ s' x.2) (.kronecker .one h.isOrthoIntegral)

  have h_frame : (A.homSource T).frameAt 1 (adaptedHomBasis p T) =
      ((stdForm E fun x : r × n' ↦ s' x.2) * (1 : Matrix r r (𝔸 E)) ⊗ₖ Fᴴᵀ).submatrix id e *
        stdForm E ε := by
    -- By `frameAt_homSource` the entries agree block by block, up to the order of the factors.
    rw [frameAt_homSource]
    ext ⟨i, j⟩ ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) : 1
    · -- The `l` block `1 ⊗ₖ A.kCoordᵀ`: both sides are `δ i a * star (A.lAdelic j b)` times a sign.
      simp [F, e, ε, kCoord, stdForm, Matrix.one_apply, ← Pi.one_def, Prod.mk_one_one, mul_comm]
    · -- The `k` block `stdForm E t ⊗ₖ A.lCoordᵀ`: both sides are `δ i a * star (A.kAdelic j b)`
      -- times signs.
      simp +contextual [F, e, ε, lCoord, stdForm, Matrix.one_apply, diagonal_apply, mul_comm,
        mul_left_comm]
    · -- The `ι` block `1 ⊗ₖ A.iCoordᵀ`: both sides are `δ i a * star (A.iAdelic j b)` times signs.
      simp [F, e, ε, iCoord, stdForm, Matrix.one_apply, mul_comm, mul_left_comm]
  show IsOrthoIntegral ((A.homSource T).frameAt 1 (adaptedHomBasis p T))
  exact h_kron.of_eq_submatrix_mul e (.of_stdForm ε) h_frame (by simp [e, Function.Injective])

end AdaptedHom

/-!
## Composition, reindexing and staging of adapted splittings

Bookkeeping for removing hyperbolic planes from a hermitian space in several steps.
-/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.Slices
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange.IntegralFrame end GRHReadable.New.Exchange.IntegralFrame
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real, named and finite slices of data in the mixed model of an adapted splitting

For a splitting `D` of `V` over `V₀` adapted at the point 1 in a basis `t` (`D.IsAdapted 1 t`), the
adelic mixed model separates into a real part and a finite part. Vectors named by a function `Φ` of
their components at finitely many finite places have slices that are scalar multiples of named
vectors when `Φ` factors in an adapted frame. For `Φ` standard in an integral frame, orthogonality
of characters then gives the source term explicitly.

## Main definitions and results

* `New.Space.Splitting.IsAdapted.mixedModel`: the mixed Schrödinger–Fock model v ↦ v[a]
  (`New.Fock.MixedModel`) at the infinite places that D induces.
* `New.Exchange.zeroTerm_integrated`: the zero term of v ⊗ f is v[0] ⊗ (zero term of f°).
* `New.Exchange.slice_integrated`: the slice at `(t⁻¹)ᴴ x` of v ⊗ f is the real slice of v at
  the real part of x tensored with the slice of f° at the finite part.
* `New.Exchange.ReadsAt.lift`: a chosen continuous additive section of the map `π` that reads the
  components at `S`.
* `New.Exchange.slice_localDatum`: if `Φ` factors in an adapted frame, a slice is a scalar times
  a named vector.
* `New.Exchange.adaptedFrame`: a base-adapted splitting gives, through `π`, an integral frame over
  `F` in three blocks.
* `New.Exchange.ReadsAt.homSlice_localDatum`: the source term of `v ⊗ Φ` for `Φ` that is standard
  in that frame at the matrices whose first block is `π` of the finite part of the given point.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1 for the hermitian form J of V, an isometry ι from V₀ orthogonal to both, and
  rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames has orthonormal columns at the infinite places and integral finite part.
* `New.𝔸`: The product of one copy of ℂ for each infinite place of E with the finite adeles 𝔸_f:
  the adele ring of E when E is totally complex.
* `New.Space.Splitting.slice`: the slice `f ↦ f[x]` at `x ∈ 𝔸^p`, a bounded map from 𝒮(V) to
  𝒮(V₀).
* `New.Exchange.IsBaseAdapted`: The adelic frame (l, k, ι) of the splitting has orthonormal columns
  at every infinite place and integral entries at every finite place.
* `New.Exchange.IntegralFrame`: An integral invertible matrix cut into column blocks (K I L), with
  its integral inverse cut into row blocks K′, I′, L′. `adaptedFrame h D` is the frame (k, ι, l) of
  an adapted splitting read through π.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## The real slice of a datum in the mixed model

For an adapted splitting `D` of `X` into a hyperbolic part and `W₁` (`New.Space.Splitting`,
`New.Exchange.IsBaseAdapted`), a vector of the Fock space `New.PairFock` of the pair `(X, V)` is
read in the mixed model as a function of a matrix `x` with values in the Fock space of `(W₁, V)`.
-/

/-- The slice of a real datum for (X, V) at the real part of the adelic matrix x: its value in the
mixed model attached to the splitting of Hom(X, V) induced by the base-adapted splitting D of X
over W₁, a real datum for (W₁, V). -/
noncomputable def New.Exchange.realSlice {E : Type} [Field E] [CMType E] [WeilData E]
    {n a b m : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ}
    {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b) (V : Space E a t) [IsBaseAdapted D]
    (x : Matrix a b (𝔸 E)) : PairFock E r t →L[ℂ] PairFock E s t :=
  (isAdapted_homSource D V).mixedModel.slice fun p ↦ (matrixToVec x p.2).1 p.1

namespace New.Exchange

/-!
## Slices of named data in the mixed model

A vector of the global model is named by a function `Φ` of the components at a set `S` of finite
places (`New.Exchange.namedVector`). The components are read by a ring map `π : 𝔸f E →+* F`
(`New.Exchange.ReadsAt`) into a product of local fields `F` with integers `O`
(`New.SemilocalField`).
-/

/-!
## Slices of data standard in an integral frame

`New.Exchange.ReadsAt.homSlice_localDatum` computes the term `New.Space.Splitting.homSlice` of a
datum `v ⊗ Φ` (`New.Exchange.localDatum`) for a base-adapted splitting `D`
(`New.Exchange.IsBaseAdapted`), when the function `Φ` of the components at `S` agrees with a
standard datum (`New.Exchange.IntegralFrame.stdDatum`) of the integral frame of `D` on the matrices
with the given first block.
-/

section FiniteSlices

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange.IntegralFrame

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} {a : Type _} {b m : Type}
  [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
  {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}

open scoped _root_.Classical in
/-- Let `Φ` be a Schwartz–Bruhat function, and write `y` for the finite part of `x`. Suppose that
on the matrices `w` whose first block in the frame of `D` is `π y`, the function `Φ` is `G` of the
first two blocks if `w` is integral and `0` otherwise (`stdDatum`). Then `D.homSlice` (translate
by the map that is the given point on the `k`-frame, then take the zero term) of `v ⊗ Φ`
(`localDatum`) at `scaleIdele E • x` is zero unless `y` is integral; then it is `vacuumFactor`
times the real slice of `v` at `x` tensored with the function `z ↦ G (π y, z)` on integral `z`. -/
lemma ReadsAt.homSlice_localDatum [Fintype a] [DecidableEq a]
    (D : X.Splitting W₁ b) (V : Space E a t) (h : ReadsAt S π)
    [IsBaseAdapted D] {G : Matrix a (b ⊕ n) F → ℂ} {Φ : Matrix a m F → ℂ} {U : Set (Matrix a m F)}
    (hΦ : Φ ∈ schwartzBruhat U) (x : Matrix a b (𝔸 E)) (v : PairFock E r t)
    (h_std : ∀ w : Matrix a m F,
      w * (adaptedFrame h D).K =
          (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π →
        Φ w = (adaptedFrame h D).stdDatum G w) :
    D.homSlice V (scaleIdele E • x) (localDatum X V v Φ h) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource D V) : ℂ) else 0) •
        localDatum W₁ V (realSlice D V x v)
          (fun z : Matrix a n F ↦ if IsIntMatrix O z then
            G (fromCols ((x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π) z)
          else 0) h := by
  -- Along the frame of `D`, with first block `π y`, the function `Φ` factors as indicators of `O`
  -- times `Ψ`. Then `slice_localDatum` applies, and orthogonality of characters evaluates the
  -- Fourier integrals.
  set y : Matrix a b (𝔸f E) := x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  set A : IntegralFrame F m n b := adaptedFrame h D
  let f : a × b → F → ℂ := fun i _ ↦ if π (matrixToVec y i) ∈ O then 1 else 0
  let Ψ : Matrix a n F → ℂ := fun z ↦ if IsIntMatrix O z then G (fromCols (y.map π) z) else 0
  -- the point at which `slice_localDatum` reads `Φ`, in the dual basis of the frame
  have h_point (w : Matrix a n F) (z : a × b → F) :
      vecToMatrix
          (((D.homSource V).frameAt 1 (adaptedHomBasis b V)).map (fun c : 𝔸 E ↦ π c.2) *ᵥ
            ((fun c : 𝔸 E ↦ π c.2) ∘ matrixToVec x ⊕ᵥ z ⊕ᵥ matrixToVec w)) =
        y.map π * A.dualK + vecToMatrix z * A.dualL + w * A.dualI := by
    ext i j
    -- both sides are sums over the same blocks, up to the order of the terms
    simp [frameAt_homSource, stdForm, dotProduct, mulVec, vecToMatrix, sum_prod_type, diagonal,
      apply_ite, Matrix.one_apply]
    ac_rfl
  -- that point has blocks `π y`, `w`, `vecToMatrix z`, so `h_std` and `stdDatum_blocks` evaluate
  -- `Φ`
  have h_factor (w : Matrix a n F) (z : a × b → F) :
      Φ (y.map π * A.dualK + vecToMatrix z * A.dualL + w * A.dualI) =
        (∏ i : a × b, if z i ∈ O then f i (z i) else 0) * Ψ w := by
    have h_prod : (∏ i : a × b, if z i ∈ O then f i (z i) else 0) =
        if IsIntMatrix O (y.map π) ∧ IsIntMatrix O (vecToMatrix z) then 1 else 0 := by
      simp only [f, ← ite_and, Fintype.prod_boole]
      simp [IsIntMatrix, forall_and, matrixToVec, vecToMatrix, and_comm]
    rw [h_std _ (A.blocks_mul_K (y.map π) (vecToMatrix z) w), A.stdDatum_blocks, h_prod]
    simp [Ψ, ← ite_and, and_assoc, and_comm]
  -- integrality off `S` and its conjugate, on the conjugate and on `S` is integrality everywhere
  have h_scalar (c : ℂ) :
      (if ∀ i : a × b, idem S.conjClosureᶜ * (matrixToVec x i).2 ∈ Ô E then c else 0) *
          ∏ i : a × b,
            ∫ t : F in (O : Subring F), h.ψ (π (Star.star (matrixToVec x i).2) * t) * f i t =
        if IsIntMatrix (Ô E) y then c else 0 := by
    have h_coord (i : a × b) : (matrixToVec x i).2 = matrixToVec y i := rfl
    have h_int : IsIntMatrix (Ô E) y ↔
        (∀ i : a × b, idem S.conjClosureᶜ * matrixToVec y i ∈ Ô E) ∧
          ∀ i : a × b, π (Star.star (matrixToVec y i)) ∈ O ∧ π (matrixToVec y i) ∈ O := by
      simp [IsIntMatrix, h.mem_Ô_iff (y _ _), forall_and, matrixToVec]
    have h_integral (i : a × b) :
        ∫ t : F in (O : Subring F), h.ψ (π (Star.star (matrixToVec y i)) * t) * f i t =
          if π (Star.star (matrixToVec y i)) ∈ O ∧ π (matrixToVec y i) ∈ O then 1 else 0 := by
      rw [integral_mul_const, h.setIntegral_psi_mul, ite_zero_mul_ite_zero, mul_one]
    simp only [h_coord, h_integral, h_int, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  have h_scale : matrixToVec (scaleIdele E • x) = scaleIdele E • matrixToVec x := rfl
  have h_real : (isAdapted_homSource D V).mixedModel.slice
      (fun q : NumberField.InfinitePlace E × (a × b) ↦ (matrixToVec x q.2).1 q.1) v =
      realSlice D V x v := rfl
  rw [homSlice_eq_adapted_slice, h_scale, slice_localDatum h (isAdapted_homSource D V) hΦ
    (matrixToVec x) v f fun w z ↦ (congrArg Φ (h_point w z)).trans (h_factor w z), h_scalar, h_real]

end FiniteSlices

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.RealConeIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `A` and `X` be base-adapted splittings, by one hyperbolic plane, of `W'` over `W` and of
`V'` over `V`. For `p = (k, a)`, with `k` in the maximal compact subgroup of `U(V')` and
`a ∈ (InfinitePlace E → ℂ)ˣ`, `coneIntegrand A X μ β z v p` is the line term `lineTermReal A X β a`
of `k v` (`k` acting through the Weil representation), times `∏ w, (a w / |a w|) ^ (2 μ w)` and the
`z`-th power of the idele norm of `a`. For `z > 0` and a Schwartz Fock vector `v` (all moments
`fockMoment N v` finite), there is a function `φ` of `p`, integrable for the product Haar measure,
such that the `N`-th moment of `coneIntegrand A X μ β z v p` is at most `‖φ p‖ₑ` for every `p`. -/
lemma exists_integrable_fockMoment_coneIntegrand_le (β : Bool) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (N : ℕ) :
    ∃ φ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ, Integrable φ (haar.prod haar) ∧
      ∀ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        fockMoment N (coneIntegrand A X μ β z v p) ≤ ‖φ p‖ₑ := by
  -- The moment at `(k, a)` is at most a continuous function of `k`, which runs over a compact
  -- group, times `∏ w, (1 + log² ‖a w‖)⁻¹`: the scalar factor grows polynomially in `a` and the
  -- vector decays rapidly.
  obtain ⟨c, M, hc, h_scalar⟩ := exists_prod_norm_sq_rpow_le (E := E) hz
  obtain ⟨C, hC, h_decay⟩ := exists_fockMoment_lineTermReal_le A X β N M
  let L (a : (InfinitePlace E → ℂ)ˣ) : ℝ := c * ∏ w, (1 + log ‖a.val w‖ ^ 2)⁻¹
  have hL : Integrable L haar := integrable_prod_inv_one_add_log_sq.const_mul c
  -- `K k` is `C` times the bound of `fockMoment_realWeil_le` for the moment of `k v`.
  let u (k : maxCompact E t') : USign (realSigns E (homSigns s' t')) :=
    pairHomInf ((1 : GInf E s'), (k : G E t').1)
  let m₀ : ℝ≥0∞ := fockMoment (N + M) (Fock.vacVector : PairFock E s' t')
  open _root_.Matrix.Norms.Operator in
  let K (k : maxCompact E t') : ℝ≥0∞ := C * (‖realMultiplier (u k)‖ₑ *
    ((1 + ‖(u k).val.val‖ₑ) ^ (N + M) * m₀ * fockMoment (N + M) v))
  have hK (k : maxCompact E t') : K k ≠ ⊤ := by
    simp [K, m₀, mul_eq_top, hC, hv (N + M), isSchwartzVector_vacVector (N + M)]
  have hK_cont : Continuous fun k : maxCompact E t' ↦ (K k).toReal := by
    -- In terms of the matrix entries of `k`, the multiplier is a product of minors.
    simp [K, u, toReal_add, pairHomInf, realMultiplier]
    fun_prop [kroneckerMap]
  refine ⟨fun p ↦ (K p.1).toReal * L p.2,
    .mul_prod (DiscreteSeries.integrable_of_compactSpace hK_cont) hL, fun ⟨k, a⟩ ↦ ?_⟩
  have h_enorm : ‖(∏ w, ‖a.val w‖ ^ 2) ^ z‖ₑ ≤ (1 + ‖a.val‖ₑ) ^ M * ‖L a‖ₑ := by
    have h_abs : |(∏ w, ‖a.val w‖ ^ 2) ^ z| ≤ (1 + ‖a.val‖) ^ M * |L a| := by
      simpa (disch := positivity) only [abs_of_nonneg, L] using h_scalar a
    simpa [← toReal_le_toReal, mul_eq_top, toReal_add] using h_abs
  calc fockMoment N (coneIntegrand A X μ β z v (k, a))
      = ‖(∏ w, ‖a.val w‖ ^ 2) ^ z‖ₑ * fockMoment N (lineTermReal A X β a (realWeil (u k) v)) :=
        fockMoment_coneIntegrand A X μ β z v N k a
    _ ≤ (1 + ‖a.val‖ₑ) ^ M * fockMoment N (lineTermReal A X β a (realWeil (u k) v)) *
        ‖L a‖ₑ := by grw [h_enorm, mul_right_comm]
    _ ≤ C * fockMoment (N + M) (realWeil (u k) v) * ‖L a‖ₑ := by grw [h_decay]
    _ ≤ K k * ‖L a‖ₑ := by grw [fockMoment_realWeil_le]
    _ = ‖(K k).toReal * L a‖ₑ := by rw [enorm_mul (K k).toReal, enorm_toReal (hK k)]

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FiniteTateIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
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

/-- `L_*(e)` for the character `𝔠.character` and its set `𝔠.ramifiedPlaces` of ramified places,
extended to every integer `e` by `L_*(-e) = L_*(e)⁻¹`. -/
def lValueProdInt (e : ℤ) : ℝ := lValueProd 𝔠.ramifiedPlaces 𝔠.character e.toNat / lValueProd
  𝔠.ramifiedPlaces 𝔠.character (-e).toNat

/-! ### Tate's integral at the finite places -/

/-! ### Unfolding over the idele classes -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LargeSideConstantTerm
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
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

/-! ### Tate's integral on the line -/

attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable (ν) in
/-- The integrand of Tate's integral `𝒵(x)` at `p = ((a, h), k)`, for an idele `a`, a point `h` of
`U(V)` and a point `k` of the maximal compact subgroup of `U(V')`: it is `ν̃(a u) |a u| ^ x` times
the sum of `lineValue` at `(h, k)` over `Eˣ a u`. -/
def zetaIntegrand (f : 𝒮 (W'.hom V')) (g : G E s) (u : (𝔸 E)ˣ) (x : ℝ)
    (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℂ :=
  ν.baseChange.val (p.1.1 * u) *
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * (p.1.1 * u : (𝔸 E)ˣ)) p.1.2 p.2) *
    (ideleAbs (p.1.1 * u) ^ x : ℝ)

variable [IsBaseAdapted X]

variable (W V 𝔠) in
/-- The theta kernel of `(W, V)` at `(g, h)` on the standard datum of `y`, as a linear form in the
real vector. -/
def stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) :
    PairFock E s t →L[ℂ] ℂ :=
  θ (W.hom V) ∘L pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) (g, h) ∘L
    (W.hom V).integrated.flip (namedVector W V (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)

/-! ### The cone kernel and the unfolded integral -/

/-! ### Analytic continuation and the constant term -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Flip
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flipping a dual pair by adjoints: Weil actions and theta kernels modulo ideals

For hermitian spaces `V`, `W`, the Weil representation on the data space of `Hom(V, W)` gives the
action `New.pairWeil V W` of the two unitary groups and the theta kernel `New.pairTheta V W`.
Taking adjoints identifies this pair with the pair `(W, V⁻)`, where `V⁻ = New.Seesaw.flipSpace V`
has the signs opposite to those of `V`. This file gives the effect of the adjoint on Weil actions,
on theta kernels and on the polynomial vectors of the Fock model (`New.flipPoly`). For theta
kernels `New.modKernel` built from functions on matrices modulo an ideal `𝔪`, the flip is expressed
by a finite Fourier transform.

## Main definitions and results

* `New.flipCoords`: the adjoint, twisted by the idele `New.flipIdele`, as a change of coordinates
  `New.CoordChange`; it depends on a unit `c` of `Ô` with `c̄ c = -1`. `New.Seesaw.flipSpace` is the
  opposite space `V⁻`.
* `New.flipCoords_map_pairWeil`, `New.exists_theta_flipCoords_map_eq_mul`,
  `New.flipCoords_map_schrodingerOp`: it intertwines the actions of the pairs once the characters
  are changed, keeps the theta functional up to a number of modulus one, and moves a datum to the
  conjugate places.
* `New.exists_pairTheta_flip`: the resulting identity of theta kernels, after a change of point.
* `New.Modulus.exists_modKernel_flip`: a kernel `New.modKernel` of (V, S) as a constant times a
  kernel of (S, T), where V has the signs opposite to T.
* `New.Exchange.exists_conj_modKernel_eq_swap`: the complex conjugate of a kernel of (S, T) as a
  kernel of (T, S).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Modulus`: a nonzero ideal 𝔪 of O_E prime to its complex conjugate; `𝔪.ResidueRing` is O_E/𝔪,
  `𝔪.generator` a finite idele generating 𝔪 in Ô, equal to 1 off 𝔪, and `𝔪.primAddChar` the
  primitive additive character x ↦ ψ_f(ȷαᾱ x / 𝔪.generator) of O_E/𝔪.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New

/-!
## The adjoint flip on Weil actions and theta kernels

The change of coordinates `New.flipCoords`, its effect on Weil actions and theta kernels, the
opposite space `New.Seesaw.flipSpace`, and its effect on the polynomial vectors of the Fock model
(`New.flipPoly`, `New.realMap_flipCoords_polyVector`).
-/

section Flip

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Fock _root_.GRHReadable.New.stdLattice _root_.Fintype _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.G _root_.Int _root_.GRHReadable.New.Weil _root_.MvPolynomial

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  {s : n → ℤˣ} {t t' : a → ℤˣ} {c : (Ô E)ˣ} (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s) (V' : Space E a t')

/-- The adjoint moves a datum to the conjugate places. Let `A` be a set of finite places disjoint
from its conjugate and `Ψ` a Schwartz–Bruhat function above `A`. Transport by `New.flipCoords`
sends the vector named by `Ψ` at `A` on the vacuum of Hom(V, W) to the vector named by
`y ↦ Ψ (c yᴴ)` at the conjugate of `A` on the vacuum of Hom(W, V'). -/
lemma flipCoords_map_schrodingerOp {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (Ψ : (n × a → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat A Ψ] :
    (flipCoords hc ht).map ((V.hom W).schrodingerOp A Ψ (V.hom W).vacElem) =
      (W.hom V').schrodingerOp (star ⁻¹' A)
        (fun y : a × n → 𝔸f E ↦ Ψ (matrixToVec ((c : 𝔸f E) • (vecToMatrix y)ᴴ)))
          (W.hom V').vacElem := by
  have h_apply (y : a × n → 𝔸f E) :
      (flipCoords (s := s) hc ht).finEquiv y = matrixToVec ((c : 𝔸f E) • (vecToMatrix y)ᴴ) := rfl
  have hA_star : (star ⁻¹' A).IsConjDisjoint := by
    simpa [Set.IsConjDisjoint, Set.preimage_preimage] using Disjoint.symm hA
  -- The finite part carries the part at the conjugate of a set of places to the part at that set.
  have h_idem (B : Set (FinPlace E)) (y : a × n → 𝔸f E) :
      (flipCoords (s := s) hc ht).finEquiv (idem (star ⁻¹' B) • y) =
        idem B • (flipCoords (s := s) hc ht).finEquiv y := by
    simp [h_apply, matrixToVec, vecToMatrix, _root_.funext_iff, mul_left_comm, star_idem]
  have h_conjClosure : (star ⁻¹' A).conjClosure = star ⁻¹' A.conjClosure := by
    simp [Set.conjClosure]
  refine map_schrodingerOp _ (h_idem A) (fun y ↦ ?_) hA hA_star
  rw [h_conjClosure, h_idem]

/-- The archimedean part `New.CoordChange.realMap` of `New.flipCoords` sends the Fock vector of a
polynomial `P` to the Fock vector of `New.flipPoly t' s P`. -/
lemma realMap_flipCoords_polyVector (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    (flipCoords (s := s) hc ht).realMap (polyVector (realSigns E (homSigns t s)) P) =
      polyVector (realSigns E (homSigns s t')) (flipPoly t' s P) := by
  -- The real part of `flipCoords` fixes the Gaussian, so it suffices to compare the points at which
  -- `P` is evaluated: the coordinates `holomorphicCoord` are swapped and multiplied by signs.
  ext x
  have h_coord :
      holomorphicCoord (realSigns E (homSigns t s)) ((flipCoords (s := s) hc ht).realEquiv x) =
        fun i ↦ -(s i.2.1 * t' i.2.2 *
          holomorphicCoord (realSigns E (homSigns s t')) x (i.1, i.2.swap)) := by
    aesop (add simp [holomorphicCoord_eq, flipCoords, mul_comm, starCoordEquiv, pairSign,
      units_ne_iff_eq_neg])
  simp [realMap, ← aeval_eq_eval, aeval_bind₁, ↓vac_realEquiv, flipPoly, h_coord, pairSign]

end Flip

/-!
## Flipped and conjugate theta kernels modulo an ideal

A theta kernel `New.modKernel` S T a b 𝔪 D P g h is attached to spaces S, T, characters a, b of
[U(1)], a function D on matrices modulo 𝔪 and a polynomial P. A kernel of one pair is written as a
constant times a kernel of the reversed pair.

The idea: the indicator of a class modulo 𝔪 comes from a translate of the vacuum, and after the flip
this translate is the datum of an additive character modulo 𝔪. Throughout υ is
`New.WeilData.upsilonU1`, and a constant is controlled only through the square of its modulus.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.TwoEdges
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two edges V → V′ → V″ joined into one datum of the pair (V′, V⁻ ⊕ V″)

This file joins data on two consecutive edges V → V′ → V″ into one datum of the pair
(V′, V⁻ ⊕ V″), where V⁻ ⊕ V″ is `New.Seesaw.flipSum`. A datum on `Hom(V, V′)` is carried by the
adjoint to `Hom(V′, V⁻)` and multiplied with a datum on `Hom(V′, V″)`. The joining map is
compatible with the theta functional `New.Space.θ`, with translations and with the Weil actions,
which become `New.Seesaw.tripleWeil`. On the finite parts `New.Space.finitePart`, the spans of the
finite translates of the vacuum, it induces an injective map from the tensor product onto the
finite part.

## Main definitions and results

* `New.Seesaw.arrowProduct`: for two consecutive edges V → V′ → V″, the bounded bilinear map that
  joins data on Hom(V, V′) and Hom(V′, V″) into one datum of the pair (V′, V⁻ ⊕ V″). It is
  compatible with the theta functional up to a nonzero constant (`New.Seesaw.theta_arrowProduct`)
  and with the Weil actions (`New.Seesaw.arrowProduct_twistedPairWeil`).
* `New.Seesaw.homHeisenbergOp_arrowProduct`, `New.Seesaw.finHeisenbergOp_arrowProduct`: the
  joining map is compatible with translations.
* `New.Seesaw.arrowTensor`: the induced map on the tensor product of the finite parts. It is
  injective (`New.Seesaw.injective_arrowTensor`), with a left inverse
  (`New.Seesaw.leftInverse_arrowTensor`), and its range is the finite part
  (`New.Seesaw.range_arrowTensor`).
* `New.Seesaw.theta_tripleWeil_rat_mul`: `θ` of `New.Seesaw.tripleWeil` is invariant under rational
  points in the first two groups.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄; its restriction to the norm-one ideles is
  `New.WeilData.upsilonU1`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = χ_{a,b}(g, h) ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)), where
  χ_{a,b}(g, h) = a(det h) b(det g)⁻¹ is `New.pairChar`. The theta kernel `New.pairTheta` S T a b f
  (g, h) is θ(ω_{a,b}(g, h) f), where θ is the theta functional `New.Space.θ`.
* `New.Seesaw.flipSpace` (in `Lib.Weil.DualPair.Flip`): the opposite space V⁻ of V, with matrix −J
  and the opposite signs.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

noncomputable section

namespace New.Seesaw

open _root_.Prod _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Fintype _root_.LinearMap _root_.GRHReadable.New.Weil

variable {E ι ι' ι'' : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')) (a b : AutChar E) (g : G E ε)
  (t : (V.hom V').finitePart ⊗[ℂ] (V'.hom V'').finitePart)

/-- For g = (g₁,g₂,g₃), the Weil operator of (g₂, g₁ ⊕ g₃) on Hom(V', V⁻ ⊕ V''), times the product
of `pairChar` for `rankTwist a` at (g₁,g₂), `pairChar` for `rankTwist b` at (g₂,g₃) and `pairChar`
for (υ^{rk V'}, υ^{rk V}) at (g₂,g₁). -/
def tripleWeil (g : G E ε × G E ε' × G E ε'') :
    𝒮 (V'.hom (flipSum V V'')) →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (pairChar (rankTwist a ι) (rankTwist a ι') (Prod.fst g, g.2.1) *
      pairChar (rankTwist b ι') (rankTwist b ι'') g.2 *
      pairChar (upsilonU1 ^ card ι') (upsilonU1 ^ card ι) (g.2.1, g.1)) •
    (V'.hom (flipSum V V'')).ω (G.onHom (g.2.1, G.sum (g.1.neg, g.2.2)))

/-! ### Compatibility of the joining map with `θ`, translations and the Weil action -/

/-! ### The joining map on finite parts -/

/-- The point evaluations separate the finite part: a vector u of the finite part of the data on
Hom(V, V′) with θ(ϱ(x) u) = 0 for every point x is zero. -/
lemma eq_zero_of_forall_theta_rho_eq_zero {u : (V.hom V').finitePart}
    (h : ∀ x : ι' × ι → 𝔸 E, (V.hom V').θ ((V.hom V').ϱ x u) = 0) : u = 0 :=
  -- `θ (ϱ x f)` is the value `f x` (`theta_rho`), and data are determined by their values.
  Subtype.ext ((V.hom V').data_ext fun x ↦ by simpa [theta_rho] using h x)

/-- The theta functional of `tripleWeil a b (g, g', k) f` is unchanged when `g` is multiplied on the
left by a rational point `γ` of `U(V)` and `g'` by a rational point `δ` of `U(V')`. -/
lemma theta_tripleWeil_mul_mul_eq_of_mem_Gamma (f : 𝒮 (V'.hom (flipSum V V''))) {γ : G E ε}
    (hγ : γ ∈ V.Γ) {δ : G E ε'} (hδ : δ ∈ V'.Γ) (g : G E ε) (g' : G E ε') (k : G E ε'') :
    (V'.hom (flipSum V V'')).θ (tripleWeil a b (γ * g, δ * g', k) f) =
      (V'.hom (flipSum V V'')).θ (tripleWeil a b (g, g', k) f) := by
  -- Automorphy of the theta kernel of `V'` and `flipSum V V''` with trivial characters.
  have hγ_sum : G.sum (γ.neg, 1) ∈ (flipSum V V'').Γ :=
    (sum_mem_Gamma _ _).mpr ⟨by simpa [mem_Gamma_iff_ratCoordMatrix] using hγ, one_mem _⟩
  have h_aut : pairTheta V' (flipSum V V'') 1 1 f (δ * g', .sum (γ.neg, 1) * .sum (g.neg, k)) =
      pairTheta V' (flipSum V V'') 1 1 f (g', .sum (g.neg, k)) :=
    (pairThetaKer V' (flipSum V V'') 1 1).rat_mul hδ hγ_sum g' _ f
  -- The characters in `tripleWeil` are trivial on the determinants of rational points.
  obtain ⟨γ, rfl⟩ := hγ
  obtain ⟨δ, rfl⟩ := hδ
  simpa [pairTheta, pairWeil, ← G.sum.map_mul, tripleWeil] using h_aut

/-- The function `F x = θ (tripleWeil a b x f)` of a triple of adelic points is unchanged when the
first point is multiplied on the left by a rational point `γ` of `U(V)` and the second by a rational
point `δ` of `U(V')`. -/
lemma theta_tripleWeil_rat_mul (f : 𝒮 (V'.hom (flipSum V V''))) :
    let F (x : G E ε × G E ε' × G E ε'') := (V'.hom (flipSum V V'')).θ (tripleWeil a b x f)
    ∀ γ ∈ V.Γ, ∀ δ ∈ V'.Γ, ∀ (g : G E ε) (g' : G E ε') (k : G E ε''),
      F (γ * g, δ * g', k) = F (g, g', k) :=
  fun _ hγ _ hδ g g' k ↦ theta_tripleWeil_mul_mul_eq_of_mem_Gamma a b f hγ hδ g g' k

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

namespace IsArrow

/-- If φ is an arrow e → e' and, for the swapped kernel, an arrow ε' → ε, then
∫_{[T]} z·L_φ y = ∫_{[S]} y·Lᵗ_φ z for forms y of type e and z of type ε', where L_φ is the lift and
Lᵗ_φ the transposed lift by φ. -/
lemma integral_mul_formLift_swap (hφ : IsArrow K e e' φ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ}
    (h_swap : IsArrow K.swap ε' ε φ) (y : S.Form e) (z : T.Form ε') :
    ∫ g : G E t, z g * formLift K e e' φ y g ∂T.quotMeasure =
      ∫ g : G E s, y g * formLift K.swap ε' ε φ z g ∂S.quotMeasure := by
  simpa only [hφ.coe_formLift, h_swap.coe_formLift] using
    K.integral_mul_lift_eq_integral_mul_lift_swap (hφ y).left (h_swap z).left

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.BesselIntegral
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals over the Bessel subgroup and the orbits surviving unipotent twists

A hermitian space `V` is graded by `Y`, which presents it as `X` plus a string of `s` vectors, and
`B` is its Bessel (Fourier–Jacobi) subgroup. For a second space `V'` graded by `Y'` with a string of
length `s - 1`, the file determines which terms of a Fourier expansion over rational maps
`w : V → V'` survive the unipotent twists. Each such `w` can be moved to a map of type
`New.Grading.AgreesWithStringMap`, and if that map also survives with degrees `Y'.gradeOf`, then
that map minus `Y.stringMap Y'` has degree `≥ 0`.

## Main definitions and results

* `New.Grading.isCocompact_ratBessel`: the adelic group `B` is compact modulo its rational points.
* `New.Grading.besselMeasure`: the measure that integrates over `B` modulo its rational points.
* `New.Grading.integral_besselMeasure_eq_of_mean`: such an integral is a fixed multiple of an
  integral over `U(X)` modulo its rational points, after averaging over the row of the unipotent
  part.
* `New.Grading.Survives`: no unipotent twist kills the term at `w`.
* `New.Grading.exists_agreesWithStringMap`: a rational `w` that is not killed can be moved by a
  rational unitary element of `V'` to a map of type `New.Grading.AgreesWithStringMap`;
  `New.Grading.agreesWithStringMap_mul_iff`: that element is unique up to `Y'.besselGroup`.
* `New.Grading.hasDegreeGe_of_survives`: a map of type `New.Grading.AgreesWithStringMap` is killed
  unless `w - Y.stringMap Y'` has degree `≥ 0`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.eichlerMap`: `eichlerMap J x u ς` is v ↦ v + h(u, v)x − h(x, v)(u + ςx), h the form of J.
* `New.Space.homBicharacter`: the phase `ψ ((j / 2) tr (y† x))` of two adelic maps `x`, `y`.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## The Bessel subgroup, Eichler maps and integrals over [B]

`Y : New.Grading V N X s` presents the hermitian space `V` as `X` plus a string of `s` vectors, with
Gram matrix `gradedGram` built from a nonzero scalar `N : E`, graded by `New.Grading.gradeOf` (0 on
`X`, `s - 1 - 2 i` on the string). `New.Grading.unipotent` is the unipotent group that raises
grades, `New.Grading.inclX` embeds `U(X)`, and `New.Grading.besselGroup` is the Bessel
(Fourier–Jacobi) subgroup `B` that contains both. `Y.genericConst` is a nonzero scalar of `E`
carried by `Y`; with `c` for this scalar, the factors of `Y.shift` are `c`, `-N c` and `-N c²`.

`G E ε` is the adelic group containing the isometries of `V`; `U(X)` is `G E (1 : X → ℤˣ)`, the
group of the definite space `stdSpace E X`. `New.Space.ratCoordMatrix` is the matrix `x g x⁻¹` of
`g` in rational coordinates.

`Subgroup.quotMeasure` is the measure that integrates invariant functions over the quotient by a
subgroup (Haar measure times a cutoff). `New.IsContPeriodic` says that a function is continuous and
periodic under a subgroup of translations, and `New.quotMean` is its mean over the quotient.
-/

namespace New.Grading

open _root_.GRHReadable.New.Space _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Fintype

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- Haar measure on the preimage `S` of the rational points of `U(X)` under a homomorphism `pr`
from the Bessel group is right invariant, when `S` is closed and `pr` keeps rational points
rational: the rational points of the Bessel group then lie in `S` and are cocompact in it. -/
lemma isMulRightInvariant_haar_comap_Gamma {pr : Y.besselGroup →* G E (1 : X → ℤˣ)}
    [S_closed : IsClosed ((stdSpace E X).Γ.comap pr).carrier]
    (pr_rat : ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → pr r ∈ (stdSpace E X).Γ) :
    (haar : Measure ((stdSpace E X).Γ.comap pr)).IsMulRightInvariant := by
  obtain ⟨C, hC, cover⟩ : ∃ C : Set Y.besselGroup, IsCompact C ∧
      ∀ g : Y.besselGroup, ∃ γ ∈ Y.ratBessel.subgroupOf Y.besselGroup, γ * g ∈ C :=
    Y.isCocompact_ratBessel
  refine isMulRightInvariant_of_finite_covolume
    (isFiniteMeasure_quotMeasure_of_cocompact haar
      (Γ := (Y.ratBessel.subgroupOf Y.besselGroup).subgroupOf ((stdSpace E X).Γ.comap pr))
      ⟨_, hC.preimage_val S_closed, fun g ↦ ?_⟩)
  -- A rational `γ` with `γ * g ∈ C` lies in `S`, since `pr γ` is rational.
  obtain ⟨γ, γ_rat, hγ⟩ := cover g
  exact ⟨⟨γ, pr_rat γ γ_rat⟩, γ_rat, hγ⟩

/-- Integration over `B = Y.besselGroup` modulo its rational points reduces to `U(X)`. Let `v`
embed `q` into the basis indices of grade `1` (there is at most one, so `q` has at most one
element), and let `row n` be the adelic vector with entry `Y.genericConst` times `(n - 1) (v j, x)`
at `(j, x)`, for `n` in rational coordinates and `x` a basis vector of `X`. There is one constant
`κ` such that `∫ φ = κ * ∫ M` for all `φ`, `f`, `M` with
(a) `φ : B → ℂ` continuous and left invariant under the rational points `Y.ratBessel` of `B`;
(b) `φ (n * a) = f a (row n)` for `n` unipotent and `a` in `U(X)`;
(c) each `f a` continuous and periodic under the rational vectors, with mean `M a` over the
adelic vectors modulo the rational ones;
(d) `M` continuous and left invariant under the rational points of `U(X)`. -/
lemma integral_besselMeasure_eq_of_mean {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    let row (n : G E ε) (p : q × X) : 𝔸 E :=
      ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))
    ∃ κ : ℂ, ∀ {φ : Y.besselGroup → ℂ} {f : G E (1 : X → ℤˣ) → (q × X → 𝔸 E) → ℂ}
      {M : G E (1 : X → ℤˣ) → ℂ},
      (φ_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft φ) → (φ_cont : Continuous φ) →
      (φ_eq : ∀ (n : G E ε) (hn : n ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)),
        φ (⟨n, Y.unipotent_le_besselGroup hn⟩ * ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩) =
          f a (row n)) →
      (f_mean : ∀ a : G E (1 : X → ℤˣ), IsContPeriodic (ratVectors E (q × X)) (f a) ∧
        quotMean (ratVectors E (q × X)) (f a) = M a) →
      (M_cont : Continuous M) → (M_inv : (stdSpace E X).Γ.FixesLeft M) →
      ∫ r : Y.besselGroup, φ r ∂Y.besselMeasure =
        κ * ∫ a : G E (1 : X → ℤˣ), M a ∂(stdSpace E X).quotMeasure := by
  -- Let `pr : Y.besselGroup → U(X)` be the projection. Averaging `φ - M ∘ pr` over the Eichler maps
  -- `u b` gives 0, so its integral for `Y.besselMeasure` vanishes; and `M ∘ pr` integrates to a
  -- multiple of `∫ M`.
  intro row
  obtain ⟨pr, pr_cont, unip_part, pr_section, mem_unip, pr_rat⟩ :
      ∃ pr : Y.besselGroup →* G E (1 : X → ℤˣ), Continuous pr ∧
        (∀ r : Y.besselGroup, (r : G E ε) * (Y.inclX (pr r))⁻¹ ∈ Y.unipotent) ∧
        (∀ a : G E (1 : X → ℤˣ), pr ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a) ∧
        (∀ r : Y.besselGroup, (r : G E ε) ∈ Y.unipotent ↔ pr r = 1) ∧
        ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → pr r ∈ (stdSpace E X).Γ :=
    Y.exists_besselGroup_proj
  obtain ⟨u, u_cont, u_mem, row_mul⟩ : ∃ u : (q × X → 𝔸 E) → G E ε, Continuous u ∧
      (∀ b : q × X → 𝔸 E, u b ∈ Y.unipotent) ∧
      ∀ n : G E ε, n ∈ Y.unipotent → ∀ b : q × X → 𝔸 E, row (n * u b) = b + row n :=
    Y.exists_continuous_unipotent_besselRow_mul v
  let S : Subgroup Y.besselGroup := (stdSpace E X).Γ.comap pr
  have S_closed : IsClosed S.carrier := Subgroup.isClosed_of_discrete.preimage pr_cont
  have unimodular : (haar : Measure S).IsMulRightInvariant :=
    Y.isMulRightInvariant_haar_comap_Gamma pr_rat
  -- `∫ M ∘ pr = κ • ∫ M`, so it remains to see `∫ φ = ∫ M ∘ pr`.
  obtain ⟨κ, push⟩ : ∃ κ : ℝ, ∀ F : G E (1 : X → ℤˣ) → ℂ, Measurable F →
      (stdSpace E X).Γ.FixesLeft F →
      ∫ r : Y.besselGroup, F (pr r) ∂Y.besselMeasure = κ • ∫ a, F a ∂(stdSpace E X).quotMeasure :=
    exists_integral_comp_quotMeasure_eq_smul (V := ℂ) (Γ := (stdSpace E X).Γ)
      (Y.ratBessel.subgroupOf Y.besselGroup) volume haar
      pr_cont (fun a ↦ ⟨⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩, pr_section a⟩) pr_rat
  refine ⟨κ, fun {φ f M} φ_inv φ_cont φ_eq f_mean M_cont M_inv ↦
    .trans ?_ (push M M_cont.measurable M_inv)⟩
  have M_comp_pr_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft (fun r ↦ M (pr r)) := by
    intro γ hγ r
    show M (pr (γ * r)) = M (pr r)
    rw [map_mul, M_inv _ (pr_rat γ hγ)]
  rw [← sub_eq_zero, ← integral_sub (integrable_of_isCocompact Y.isCocompact_ratBessel φ_cont φ_inv)
    (integrable_of_isCocompact Y.isCocompact_ratBessel (by fun_prop) M_comp_pr_inv)]
  -- At `r`, average over the elements `j r b = u b * (r * (Y.inclX (pr r))⁻¹)⁻¹` of `S`. Right
  -- translation keeps the Haar measure of `S` (factor 1), while the average is 0 (factor 0); as the
  -- factors differ, the integral vanishes (`integral_quotMeasure_eq_zero_of_mean`).
  let j₀ (r : Y.besselGroup) (b : q × X → 𝔸 E) : Y.besselGroup :=
    ⟨u b, Y.unipotent_le_besselGroup (u_mem b)⟩ * ⟨_, Y.unipotent_le_besselGroup (unip_part r)⟩⁻¹
  have pr_j₀ (r : Y.besselGroup) (b : q × X → 𝔸 E) : pr (j₀ r b) = 1 := by
    have pr_u : pr ⟨u b, Y.unipotent_le_besselGroup (u_mem b)⟩ = 1 := (mem_unip _).mp (u_mem b)
    have pr_unip : pr ⟨_, Y.unipotent_le_besselGroup (unip_part r)⟩ = 1 :=
      (mem_unip _).mp (unip_part r)
    simp only [j₀, map_mul, map_inv, pr_u, pr_unip, inv_one, mul_one]
  have j_mem (r : Y.besselGroup) (b : q × X → 𝔸 E) : j₀ r b ∈ S := by
    show pr (j₀ r b) ∈ (stdSpace E X).Γ
    rw [pr_j₀ r b]
    exact one_mem _
  let j (r : Y.besselGroup) (b : q × X → 𝔸 E) : S := ⟨j₀ r b, j_mem r b⟩
  have diff_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft (fun r ↦ φ r - M (pr r)) :=
    fun γ hγ r ↦ congrArg₂ HSub.hSub (φ_inv γ hγ r) (M_comp_pr_inv γ hγ r)
  have translate_one (r : Y.besselGroup) (b : q × X → 𝔸 E) :
      (haar : Measure S).map (· * j r b) = (1 : NNReal) • haar := by
    rw [one_smul]
    exact unimodular.map_mul_right_eq_self (j r b)
  have j_meas (r : Y.besselGroup) : Measurable (j r) := by fun_prop
  refine integral_quotMeasure_eq_zero_of_mean _ diff_inv (by fun_prop)
    (fun γ hγ ↦ mem_comap.mpr (pr_rat γ hγ)) (ratVectors E (q × X)).quotMeasure j j_meas 1
    translate_one zero_ne_one fun g r ↦ ?_
  -- Write `g = Y.inclX (pr g) * n` with `pr g` rational and `n` unipotent.
  let n : G E ε := (Y.inclX (pr g))⁻¹ * g
  have n_mem : n ∈ Y.unipotent := by simpa [n] using inv_mem (unip_part g⁻¹)
  -- Here `g * (j r b * r) = Y.inclX (pr g) * (n * u b * Y.inclX (pr r))`.
  have value (b : q × X → 𝔸 E) : φ (g * (j r b * r)) = f (pr r) (b + row n) := by
    have h_factor : (g : Y.besselGroup) * (j r b * r) =
        ⟨Y.inclX (pr g), Y.inclX_mem_besselGroup (pr g)⟩ *
          (⟨n * u b, Y.unipotent_le_besselGroup (mul_mem n_mem (u_mem b))⟩ *
            ⟨Y.inclX (pr r), Y.inclX_mem_besselGroup (pr r)⟩) := by
      ext1
      simp [j, j₀, n, mul_assoc]
    rw [h_factor, φ_inv ⟨Y.inclX (pr g), Y.inclX_mem_besselGroup (pr g)⟩
        (Y.inclX_mem_ratBessel g.property),
      φ_eq _ (mul_mem n_mem (u_mem b))]
    exact congrArg (f (pr r)) (row_mul n n_mem b)
  have pr_value (b : q × X → 𝔸 E) : M (pr (g * (j r b * r))) = M (pr r) := by
    simp only [map_mul, j, pr_j₀, one_mul, M_inv _ g.property]
  suffices ∫ b, f (pr r) (b + row n) - M (pr r) ∂(ratVectors E (q × X)).quotMeasure = 0 by
    simpa only [coe_mul, mul_assoc, value, pr_value, zero_smul, zero_mul]
  obtain ⟨f_periodic, f_quotMean⟩ := f_mean (pr r)
  rw [← f_quotMean]
  exact integral_add_sub_quotMean_eq_zero f_periodic (row n)

end New.Grading

/-!
## Rational maps surviving unipotent twists

`New.Grading.gradeOf` is the weight of a basis vector and `New.Grading.stringReversal` the dual
index. `New.HasDegreeGe w' w d x` says that `x` raises weights by at least `d`.
`New.Space.formAdjoint` is the adjoint `†`. `New.Grading.stringMap` is the standard map `T` of
degree `-1`. `New.Grading.AgreesWithStringMap` is agreement with `T` in negative degree on the
vectors of positive weight.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.ConstantTerm
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Constant terms of Weil functions along maps of positive degree

This file studies the theta kernel on `Hom(V, V')` for gradings `Y` of `V` and `Y'` of `V'`
(`New.Grading`), with strings of lengths `s` and `s'`. It computes how the Weil action moves
Heisenberg operators and zero terms. It defines the constant term `New.Grading.constTerm` of
`f ∈ 𝒮 (Hom (V, V'))` along the maps of positive degree. It proves the transformation laws of this
constant term and the Fourier expansion of `f 0` in constant terms. It defines the unfolded
function `New.Grading.unfoldStep` and, for `s' = s - 1`, proves its continuity and invariance
properties.

## Main definitions and results

* `New.Seesaw.pairWeil_homHeisenbergOp`: the Weil action of a pair `(g, g₀)` moves the Heisenberg
  operator of `w` to that of `g₀ w g⁻¹`, in rational coordinates.
* `New.Grading.constTerm`: the constant term of `f ∈ 𝒮 (Hom (V, V'))` along the maps of positive
  degree; `New.Grading.constTerm_eq_theta_zeroTerm` and `New.Grading.exists_splitting_constTerm`
  write it as a theta value in a mixed model.
* `New.Grading.constTerm_mul_of_mem_ratBessel`, `New.Grading.constTerm_mul_of_mem_unipotent` (both
  cases together: `New.Grading.constTerm_mul`), `New.Grading.constTerm_congr_rat`,
  `New.Grading.constTerm_eq_homBicharacter_mul`: its transformation laws.
* `New.Grading.hasSum_constTerm_out`, `New.Grading.exists_tsum_enorm_constTerm_le` (both together:
  `New.Grading.hasSum_constTerm`): Fourier expansion of `f 0` in constant terms, with a bound.
* `New.Grading.unfoldStep`: the unfolded function `𝒲'`. The laws of the constant term and the
  following properties are proved for `s' = s - 1`. `New.Grading.continuous_unfoldStep`: it is
  continuous if `W` is equivariant. `New.Grading.unfoldStep_rat_mul`: it is left invariant under the
  rational points of the Bessel subgroup of `Y'`. `New.Grading.isEquivariant_unfoldStep`: if `W` is
  equivariant and `Y'.genericConst = Y.genericConst`, each `γ ↦ 𝒲'(γ h)` is again equivariant
  (`New.Grading.IsEquivariant`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.stringMap`, written `T`: the rational map `V → V'` that kills `X` and sends each
  string vector of `Y` to a multiple of the string vector of `Y'` with the same number (to `0` if
  there is none).
* `New.Grading.AgreesWithStringMap`: `w` agrees with `T` at the entries `(b, a)` where `a` has
  positive grade and `b` has grade below that of `a`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.

## Relation to the literature

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## The frame of Hom(V, V′) in rational coordinates

A space (`New.Space`) is a rational hermitian matrix with an adelic frame `x`. The space
`Hom(V, V')` (`New.Space.hom`) carries the frame built from the frames of `V` and `V'`.

* `New.Seesaw.x_inv_mulVec_matrixToVec`: the inverse frame of `Hom(V, V')`, applied to an adelic
  matrix `w` read as a vector, gives `New.Space.homAtPoint V V' w`, that is `x'⁻¹ w x`.
-/

/-!
## Weil action on Heisenberg operators and the zero term

The basis of a hermitian space `U` carries integer weights `wt`. `D` is a splitting of `U`
(`New.Space.Splitting`: two dual isotropic frames `k`, `l` and a complement `V₀`) whose frame `k`
consists of the basis vectors of positive weight. `D.zeroTerm` is the zero term along `k`, the mean
over translations by the span of `k`.

`U.ratCoordMatrix g = x g x⁻¹` is `g` in rational coordinates, `x` the adelic frame of `U`.
-/

/-!
## Constant terms along maps of positive degree and the unfolded function

The graded spaces are `V = X ⊕ J_s`, `V' = X' ⊕ J_s'` (`New.Grading`). From the splitting of the
constant term on, `s' = s - 1`. An entry `(b, a)` of a map `V → V'` has degree `d b - gradeOf a`,
for weights `d` on `V'`; the transformation laws ask that the weights `d` be odd under
`Y'.stringReversal`, which sends each index to its dual index for the Gram matrix, of opposite
grade.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Seesaw _root_.QuotientAddGroup _root_.Subtype _root_.GRHReadable.New.WeilData _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {N : E}
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

namespace Grading

variable {d α f Y} {W : Y.besselGroup → ℂ} {Y' : Grading V' N X' (s - 1)}

/-- The classes of rational maps `V → V'` modulo maps of degree `≥ 0` are countable. -/
instance instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps : Countable (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) := Quotient.countable

omit [WeilData E] [Fintype X] [Fintype X'] in
/-- If `d ≤ Y'.gradeOf ⊔ 0`, agreement with `T = Y.stringMap Y'` at the entries `(b, a)` with `a`
of positive grade and `b` of lower grade (`New.Grading.AgreesWithStringMap`) depends only on the
class modulo maps of degree `≥ 0` (`New.Grading.nonnegMaps`). -/
lemma agreesWithStringMap_congr_rat (hd_le : d ≤ Y'.gradeOf ⊔ 0) {w w' : ratMatrices E ι' ι}
    (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.AgreesWithStringMap Y' w ↔ Y.AgreesWithStringMap Y' w' := by
  refine forall₄_congr fun b a ha hba ↦ ?_
  have h_neg : d b < Y.gradeOf a + 0 := (hd_le b).trans_lt (by simp [ha, hba])
  exact (sub_eq_zero.1 (eq_iff_sub_mem.1 hw b a h_neg)).congr_left

/-! ### Fourier expansion -/

variable (Y) in
/-- The set `𝒞` of classes whose chosen representative agrees with `T = Y.stringMap Y'`
(`New.Grading.AgreesWithStringMap`). For `d ≤ Y'.gradeOf ⊔ 0` any representative may be used
(`agreesWithStringMap_congr_rat`). -/
def agreeingClasses (Y' : Grading V' N X' (s - 1)) (d : ι' → ℤ) :
    Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :=
  {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d | Y.AgreesWithStringMap Y' w.out}

/-! ### The unfolded function -/

end Grading

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.GradedLattice
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Iwasawa decomposition for the flag of the grades

`New.Grading.exists_isGraded`: let `V` be a hermitian space over a CM field with a primitive root of
unity of order 5040, with a grading `Y` of its basis. Every point of the finite adelic unitary group
is moved by some unipotent element to a point whose lattice is graded.

The lattice has a basis that does not lower grades (Hermite form). Witt's theorem over `Ô` corrects
it so that its Gram matrix is that of its part of degree `0`
(`New.Grading.exists_gram_mul_eq_gram_degreeZeroPart`).

The map between the corrected basis and that part is a unipotent isometry.

Notions from other files:
* `New.Grading`: an indexing of the basis of a hermitian space by `X` and a string of `s` vectors in
  which the Gram matrix `V.J` is the standard one, `gradedGram Y.indexEquiv N`, with constant `N`
  (and `V.J⁻¹` is the one with constant `N⁻¹`); it gives every index a grade `Y.gradeOf i`.
* `New.HasDegreeGe w' w d A`: the entry `A i k` is `0` whenever `w' i < w k + d`.
* `New.intGL ι (Ô E)`: the invertible matrices with entries in the integral finite adeles `Ô E`
  whose inverse has entries there too.
* `New.Space.lattice V x`: the vectors whose coordinates in the frame `V.xFin * x` are integral,
  where `x` is a finite adelic unitary matrix.
* `New.Grading.IsGraded`: a lattice contains the part in each grade of each of its vectors.

## Relation to the literature

Known result: the Iwasawa decomposition of an unramified unitary group. Source: J. Tits, Reductive
groups over local fields, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

open _root_.GRHReadable.Matrix _root_.Matrix

noncomputable section

namespace New

variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
  [DecidableEq X] {ε : ι → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

namespace Grading

/-- Iwasawa decomposition for the flag of the grades of the grading `Y` of `V`, over a CM field with
a primitive root of unity of order 5040: for every point `x` of the finite adelic unitary group
there is a `u` such that `(1, u)`, the adelic element that is `1` at the infinite places, lies in
`Y.unipotent` (its matrix in rational coordinates, minus `1`, raises grades) and the lattice
`V.lattice (u * x)` of the point `u * x` is graded, that is, contains the part in each grade of each
of its vectors. -/
lemma exists_isGraded [Fintype X] [HasPrimitiveRoot5040 E] (x : Gf E ι) :
    ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) := by
  -- The lattice has a basis `b * n` with the Gram matrix of the part `d` of degree `0` of `b`. So
  -- `v = b * n * d⁻¹` is a unipotent isometry, and `v⁻¹` carries the lattice to the span of `d`.
  obtain ⟨b, hb_int, hb_deg, hb_inv_deg⟩ := Y.exists_basis_hasDegreeGe (V.xFin * x.val)
  obtain ⟨n, hn_int, hn_deg, hn⟩ :=
    Y.exists_gram_mul_eq_gram_degreeZeroPart hb_int hb_deg hb_inv_deg
  set w : ι → ℤ := Y.gradeOf
  set J : Matrix ι ι (𝔸f E) := V.J.map (algebraMap E (𝔸f E))
  set d : Matrix ι ι (𝔸f E) := degreeZeroPart w w b.val
  let d' : Matrix ι ι (𝔸f E) := degreeZeroPart w w b⁻¹.val
  have hd_inv : d * d' = 1 := by
    rw [← degreeZeroPart_mul hb_deg hb_inv_deg, b.mul_inv, degreeZeroPart_one]
  let v : Matrix ι ι (𝔸f E) := b.val * n.val * d'
  have hv_gram : vᴴ * J * v = J := by
    rw [gram_mul, hn, ← gram_mul, hd_inv, conjTranspose_one, one_mul, mul_one]
  have hv_deg : HasDegreeGe w w 1 (v - 1) := by
    have h_eq : v - 1 = (b.val - d) * d' + b.val * (n.val - 1) * d' := by
      simp [v, sub_mul, mul_sub, hd_inv]
    have hd'_deg : HasDegreeGe w w 0 d' := hasDegreeGe_degreeZeroPart _
    have h_left : HasDegreeGe w w 1 ((b.val - d) * d') :=
      hb_deg.sub_degreeZeroPart.mul hd'_deg (add_zero 1).ge
    have h_right : HasDegreeGe w w 1 (b.val * (n.val - 1) * d') :=
      (hb_deg.mul hn_deg (zero_add 1).ge).mul hd'_deg (add_zero 1).ge
    intro i k h_lt
    rw [h_eq, Matrix.add_apply, h_left i k h_lt, h_right i k h_lt, add_zero]
  obtain ⟨g, hg⟩ : ∃ g : Gf E ι, V.ratCoordMatrixFin g = v := by
    refine ⟨U.of isUnit_one (V.xFin⁻¹.val * v * V.xFin.val) ?_, ?_⟩
    · rw [gram_mul, gram_mul, gram_inv_of_gram_eq V.gram_xFin, hv_gram, V.gram_xFin]
    · simp [Space.ratCoordMatrixFin, U.of, mul_assoc]
  have hg_mem : ((1, g) : G E ε) ∈ Y.unipotent := Y.mem_unipotent.2 fun i k h_lt ↦ by
    -- The matrix of `(1, g)` is `1` at the infinite places and `v` at the finite places.
    simpa [V.ratCoordMatrix_inr, hg, Prod.ext_iff, Matrix.one_apply, apply_ite Prod.fst,
      apply_ite Prod.snd] using (hv_deg i k h_lt : (v - 1) i k = 0)
  have h_lattice (y : ι → 𝔸f E) : y ∈ V.lattice (g⁻¹ * x) ↔ d' *ᵥ y ∈ intVectors (Ô E) ι := by
    rw [← Space.mulVec_mem_lattice_mul (g := g), mul_inv_cancel_left, hg,
      ← mulVec_mem_intVectors_iff (mul_mem hb_int hn_int)]
    simp [Space.mem_lattice, v, intVectors, mul_assoc]
  refine ⟨g⁻¹, by simpa using inv_mem hg_mem, fun e y hy ↦ ?_⟩
  rw [h_lattice] at hy ⊢
  rw [Y.degreeZeroPart_mulVec_gradeProj]
  intro i
  simpa [gradeProj, mulVec_diagonal, ite_mem, d', w] using
    fun (_ : Y.gradeOf i = e) ↦ hy i

end Grading

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Unfolding
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One step of the seesaw unfolding of the theta integral over the Bessel group

This file unfolds the period of an equivariant function `W` (`New.Grading.IsEquivariant`) on the
Bessel group `New.Grading.besselGroup` of `Y` against the theta kernel, where the strings of `Y`
and `Y'` have lengths `s` and `s - 1`. The theta kernel at `(r, h)` is `θ` of the translate
`twistedPairWeil α (r, h) Φ`; it is expanded in constant terms indexed by rational maps `V → V'`
modulo those of degree at least zero (`New.Grading.nonnegMaps`). Over a set of classes that is
stable under the rational points of the Bessel group and in which no chosen representative survives
(`New.Grading.Survives`), the sum of the terms integrates to zero. Hence only the translates of
`𝒞 = New.Grading.agreeingClasses` by the rational points of `U(V')` contribute. This writes the
period as a sum of values of `New.Grading.unfoldStep`, and its integral against a rapidly decreasing
automorphic `y` as an integral of `New.Grading.unfoldStep` times `y`.

## Main definitions and results

* `New.Grading.hasSum_unfoldStep`: for `W` equivariant, the period of `W` against the theta kernel
  at `h` is the sum of the values of `New.Grading.unfoldStep` at `γ h` over the rational points `γ`
  of `U(V')`, modulo those of `Y'.besselGroup` on the left.
* `New.Grading.integral_besselGroup_unfold`: the period of `W` against the theta integral of a
  rapidly decreasing automorphic `y` unfolds to the integral of `New.Grading.unfoldStep` times `y`
  modulo the rational points of `Y'.besselGroup`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.
* `New.Grading.constTerm`: the constant term of `f` at `w` along the maps of positive degree.
* `New.Grading.unfoldStep`: the function `h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` on
  U(V′)(𝔸), integrated over the Bessel group of `Y` modulo its rational points.
* `New.Grading.agreeingClasses`: the set `𝒞` of classes whose chosen representative agrees with
  `T = Y.stringMap Y'` (`New.Grading.AgreesWithStringMap`).

## Relation to the literature

Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step).
Here the setting is unitary pairs and hook orbits with a definite complement, and the Bessel and
Fourier–Jacobi cases are treated together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, and the unfolded
integral converges absolutely. Source: B. Wang Peng Jun, Global theta lifting and automorphic
periods associated to nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5;
for the local case, R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K.
Morimoto, Math. Ann. 391 (2025) §3.
-/

noncomputable section

/-- Suppose that for every `y` in `C`, the point `γ • y` lies in `C` exactly when `γ` lies in `S`,
and let `D` be the union of the translates of `C`. Then `(q, y) ↦ q.out • y` is a bijection from the
pairs of a left coset of `S` and a point of `C` onto `D`. -/
lemma New.exists_equiv_quotient_prod_block {Λ Y : Type*} [Group Λ] [MulAction Λ Y] {S : Subgroup Λ}
    {C D : Set Y} (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) :
    ∃ e : (Λ ⧸ S) × C ≃ D, ∀ (q : Λ ⧸ S) (y : C), (e (q, y) : Y) = q.out • (y : Y) := by
  let f (p : (Λ ⧸ S) × C) : D := ⟨p.1.out • (p.2 : Y), (hD _).2 ⟨p.1.out⁻¹, by simp⟩⟩
  have f_inj : Function.Injective f := by
    rintro ⟨q, y⟩ ⟨q', y'⟩ h_eq
    have h_smul : q.out • (y : Y) = q'.out • (y' : Y) := congrArg Subtype.val h_eq
    have h_mem : q.out⁻¹ * q'.out ∈ S :=
      (hC _ _ y'.2).1 (by simp [mul_smul, ← h_smul])
    obtain rfl : q = q' := by simpa using QuotientGroup.eq.2 h_mem
    exact Prod.ext rfl (Subtype.ext (MulAction.injective _ h_smul))
  have f_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨γ, hγ⟩ := (hD y).1 hy
    let q : Λ ⧸ S := (γ⁻¹ : Λ)
    have h_mem : q.out⁻¹ * γ⁻¹ ∈ S := QuotientGroup.eq.1 q.out_eq'
    have h_block : q.out⁻¹ • y ∈ C := by simpa [mul_smul] using (hC _ _ hγ).2 h_mem
    exact ⟨(q, ⟨q.out⁻¹ • y, h_block⟩), Subtype.ext (smul_inv_smul q.out y)⟩
  exact ⟨.ofBijective f ⟨f_inj, f_surj⟩, fun _ _ ↦ rfl⟩

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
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

/-- The squared absolute value at `1` of the theta integral `thetaLarge` of the pair `(X, X)`, for
the real vector `v` and the datum `χ⁻¹ ∘ det` on integral invertible matrices, divided by `L_*(e)`
with `e` half the rank of `X`, rounded down. Here `L_*(e) = lValueProdInt 𝔠 e` is
`∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
noncomputable def equalRankThetaRatio
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns r r)))) : ℝ :=
  ‖thetaLarge X X 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1‖ ^ 2 / lValueProdInt 𝔠 (card m / 2)

/-- The exchange identity for standard data. The real vectors `v` and `y` are Schwartz vectors (all
weighted norms finite), and there is a real `C` such that for every tame character `𝔠` of weight `μ`
some `c : ℂ` satisfies (a) `C * ‖c‖ ^ 2 = L_*(rk V - rk X / 2) * ℓ 𝔠`, with the half rounded down,
and (b) for all integral `z`, the theta integral of `(X, V)` on `v` and the row datum of `z` is `c`
times the theta integral of `(X, V')` on `y` and the column datum of `z`. Here
`L_*(e) = lValueProdInt 𝔠 e` is `∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `e ≥ 0`,
`ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`, and `L_*(-e) = L_*(e)⁻¹`. The row datum sends `x` to
`χ⁻¹ ∘ det` of the matrix with the rows of `z` and `x`, ordered by `σ`; the column datum sends `x`
to `χ⁻¹ (det (z x))`; both vanish unless `x` is integral and the determinant is a unit. No sign is
asked of `C`; by (a) it is positive as soon as `ℓ 𝔠 > 0` for one `𝔠`. -/
def RowColExchangeIdentity (μ : NumberField.InfinitePlace E → ℤ) (σ : b ⊕ a ≃ m)
    (v : PairFock E r t) (y : PairFock E r t') (ℓ : SplitTameChar E μ → ℝ) : Prop :=
  IsSchwartzVector v ∧ IsSchwartzVector y ∧
  ∃ C : ℝ, ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
    -- (a) the size of the factor
    C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card a - card m / 2) * ℓ 𝔠 ∧
    -- (b) the two theta integrals are proportional on standard data
    ∀ z : Matrix b m (LocProd 𝔠.ramifiedPlaces), IsIntMatrix O z →
      thetaLarge X V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar z) = c • thetaSmall X V' 𝔠 y
        (stdColDatum 𝔠.semilocalChar z)

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RealVectors
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `τ ≥ 0` be smooth, compactly supported and nonzero at some `y`, and let `v` be a Schwartz
vector for `(W₁, V')`. Then there are a complex number `κ` and a Schwartz vector `Λ` for `(X, V')`
whose slice at each `x` is `τ x • κ` times `realWeil 1 v`, and whose slice at `0` for `D.symm`, the
splitting with the two isotropic frames exchanged, is `v`. -/
lemma exists_isSchwartzVector_realSlice_eq (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    {v : fockSpace (realSigns E (homSigns s t'))} (hv : IsSchwartzVector v)
    (hsupp : HasCompactSupport τ) (hτ₀ : 0 ≤ τ) (y : InfinitePlace E × a × b → ℂ) (hy : τ y ≠ 0) :
    ∃ (κ : ℂ) (Λ : fockSpace (realSigns E (homSigns r t'))),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : InfinitePlace E × a × b → ℂ,
        (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • κ) • realWeil 1 v := by
  -- Choose `κ` so that `τ κ` and the Gaussian slices of the vacuum have the same integral. The
  -- slice at `0` for `D.symm` is the integral of all slices, so the section `τ κ • v` gives `v`.
  have hpos : 0 < ∫ x, τ x ∂normalizedVolume _ :=
    hτ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hτ₀ hy
  set 𝓜 := (isAdapted_homSource D V').mixedModel
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ,
      ∫ x, 𝓜.slice x Fock.vacVector 0 ∂normalizedVolume _ = (∫ x, τ x ∂normalizedVolume _ : ℝ) *
        κ :=
    ⟨_, (mul_div_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')).symm⟩
  obtain ⟨Λ, hΛ, hslice⟩ := 𝓜.exists_isSchwartzVector_slice_eq (hτ.smul_const κ) hsupp.smul_right
    (u := fun _ ↦ 1) contDiff_const hv
  -- It is enough to compare the two vectors after tensoring with zero terms.
  refine ⟨κ, Λ, hΛ, eq_of_integrated_zeroTerm_eq (isAdapted_homSource D.symm V') fun f ↦ ?_, hslice⟩
  -- Both sides are integrals of slices for `volume`, which is a multiple of the Haar measure
  -- `vacuumMeasure` moved by `star g`, for the change of frame `g`.
  let g : GL (a × b) (𝔸 E) := adaptedHomBasis b V'
  have : MeasurableConstSMul (GL (a × b) (𝔸 E)) (a × b → 𝔸 E) :=
    ContinuousConstSMul.toMeasurableConstSMul
  let ν : Measure (a × b → 𝔸 E) := DomMulAct.mk (star g) • vacuumMeasure
  obtain ⟨c, hc⟩ : ∃ c : NNReal, volume = c • ν := ⟨_, isAddLeftInvariant_eq_smul volume ν⟩
  let term (x : a × b → 𝔸 E) : 𝒮 (X.hom V') → 𝒮 (W₁.hom V') :=
    (D.homSource V').slice ((g⁻¹ : GL (a × b) (𝔸 E)).valᴴ *ᵥ x)
  suffices h : ∫ x, term x ((X.hom V').integrated Λ f) ∂vacuumMeasure =
      ∫ x, (W₁.hom V').integrated v (term x ((X.hom V').projReal f)) ∂vacuumMeasure by
    calc _ = (D.symm.homSource V').zeroTerm ((X.hom V').integrated Λ f) :=
        (zeroTerm_integrated (isAdapted_homSource D.symm V') Λ f).symm
      _ = ∫ x, (D.homSource V').slice x ((X.hom V').integrated Λ f) :=
        symm_homSource_zeroTerm_eq_integral D V' _
      _ = ∫ x,
          (W₁.hom V').integrated v ((D.homSource V').slice x ((X.hom V').projReal f)) := by
        simpa [hc, ν, term, integral_domSMul, star, -coe_units_inv] using congrArg (c • ·) h
      _ = (W₁.hom V').integrated v ((D.symm.homSource V').zeroTerm ((X.hom V').projReal f)) := by
        rw [symm_homSource_zeroTerm_eq_integral,
          ← (integrated _ v).integral_comp_comm (by fun_prop)]
  -- In real and finite coordinates, both integrands are a function of the real variable times the
  -- same function `ψ` of the finite one.
  have term_eq (Φ : PairFock E r t') (x : a × b → 𝔸 E) : term x ((X.hom V').integrated Φ f) =
      (W₁.hom V').integrated (𝓜.slice (realCoord x) Φ) ((D.homSource V').slice
        (g⁻¹.valᴴ *ᵥ fun i ↦ (0, (x i).2)) ((X.hom V').projReal f)) :=
    slice_integrated (isAdapted_homSource D V') x Φ f
  let ψ (x : a × b → 𝔸f E) : 𝒮 (W₁.hom V') :=
    (W₁.hom V').integrated v ((D.homSource V').slice
      (g.val⁻¹ᴴ *ᵥ fun i ↦ (0, (WeilData.scaleIdele E).val.2 * x i)) ((X.hom V').projReal f))
  let μ := (normalizedVolume (InfinitePlace E × a × b)).prod (latticeMeasure E (a × b))
  -- Split off the real integrals (Fubini) and compare them by `hκ`.
  have h : ∫ x, ((τ x.1 : ℂ) * κ) • ψ x.2 ∂μ = ∫ x, 𝓜.slice x.1 Fock.vacVector 0 • ψ x.2 ∂μ := by
    rw [integral_prod_smul (fun x ↦ (τ x : ℂ) * κ) ψ, integral_mul_const, integral_complex_ofReal,
      integral_prod_smul (fun x ↦ 𝓜.slice x Fock.vacVector 0) ψ, hκ]
  -- Here `projReal` is `integrated` at the vacuum, so `term_eq` applies to both sides.
  simp only [term_eq]
  -- Insert the slice of `Λ` and split the adelic variable into real and finite parts.
  simpa [g, (adelicSum E 1).integral_eq_integral_prod, adelicSum, realCoord.eq_unfold, hslice]
    using h

/-- Taking the slice at `0` is onto on Schwartz vectors. Every Schwartz vector `v` (all moments
finite) in the Fock space `PairFock E s t'` of `(W₁, V')` is the slice at `0` of a Schwartz vector
in the Fock space `PairFock E r t'` of `(X, V')`. -/
lemma exists_isSchwartzVector_realSlice_zero_eq (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ w : PairFock E r t', IsSchwartzVector w ∧ realSlice A V' 0 w = v := by
  -- Prescribe the slices along `A.symm`, with the standard smooth bump function. The splitting
  -- opposite to `A.symm` is `A` by definition.
  let τ : (InfinitePlace E × a × b → ℂ) → ℝ := ExistsContDiffBumpBase.u
  have hτ_zero : τ 0 ≠ 0 := (ExistsContDiffBumpBase.u_support _).ge (by simp)
  obtain ⟨-, w, hw, hw_zero, -⟩ := exists_isSchwartzVector_realSlice_eq A.symm V' τ
    (ExistsContDiffBumpBase.u_smooth _) hv (ExistsContDiffBumpBase.u_compact_support _)
    ExistsContDiffBumpBase.u_nonneg 0 hτ_zero
  exact ⟨w, hw, hw_zero⟩

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RemovingPlanes
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

section OnePlane

open scoped _root_.Classical in
/-- Let `A` split one hyperbolic plane off `W'`, with complement `W`, and let `z` be an integral
matrix at the ramified places of the tame character `𝔠`. Take the datum for `(W', U)` with real part
`y` and the standard datum of `z ∘ pr_W`, read on transposes at the conjugates of these places. Its
slice along `A` at `WeilData.scaleIdele E • x` vanishes unless the finite part of `x` is integral.
In that case it is the nonzero constant `vacuumFactor` of `A`, by which slices multiply the vacuum,
times the datum for `(W, U)` with real part the slice of `y` at `x` and the standard datum of `z`,
read in the same way. -/
lemma homSlice_localDatum_stdColDatum (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (y : PairFock E s' u) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (x : Matrix b Unit (𝔸 E)) :
    A.homSlice U (WeilData.scaleIdele E • x)
        (localDatum W' U y (fun w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) ↦
          stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) 𝔠.readsAt.star) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource A U)).val else 0) •
        localDatum W U (realSlice A U x y)
          (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ stdColDatum 𝔠.semilocalChar z wᵀ)
            𝔠.readsAt.star := by
  -- The projection to `W` read at `𝔠.ramifiedPlaces` is the transpose of the inclusion read at the
  -- conjugates.
  have h_frame : (adaptedFrame 𝔠.readsAt A).dualI = (adaptedFrame 𝔠.readsAt.star A).Iᵀ := by
    ext i j w : 3
    simp [adaptedFrame, iCoord, stdForm, evalPlaces_apply, starRingEnd_apply, finAdele_star_apply]
  have h_int {m : Type} (w : Matrix b m (LocProd 𝔠.ramifiedPlaces)) :
      IsIntMatrix SemilocalField.O wᵀ ↔ IsIntMatrix SemilocalField.O w := forall_comm
  -- In the frame of `A` the datum reads only the block of columns along `W`.
  let blockDatum (w : Matrix b (Unit ⊕ n) (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
    invOnUnits 𝔠.semilocalChar (z * w.toCols₂ᵀ).det
  have h_std (w : Matrix b n' (LocProd 𝔠.ramifiedPlaces)) :
      stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ =
        (adaptedFrame 𝔠.readsAt.star A).stdDatum blockDatum w := by
    simp only [blockDatum, stdColDatum, IntegralFrame.stdDatum, h_int, h_frame, mul_fromCols,
      toCols₂_fromCols, transpose_mul, Matrix.mul_assoc]
  rw [𝔠.readsAt.star.homSlice_localDatum A U
    (stdColDatum_mul_transpose_mem_schwartzBruhat A 𝔠 hz) x y fun w _ ↦ h_std w]
  simp only [blockDatum, stdColDatum, h_int, toCols₂_fromCols]

/-- Let `X` split a hyperbolic plane off `U`, with complement `U₀`, and let `z` be an integral
matrix at the ramified places of the tame character `𝔠`. The standard datum `stdColDatum χ z`, for
the character `χ = 𝔠.semilocalChar` at these places, sends an integral `w` with `det (z w)` a unit
to `χ⁻¹ (det (z w))` and any other `w` to zero, so it lives on matrices of full rank. Take the datum
for `(W, U)` with real part `v` and this function on transposes, read at the conjugate places
(`𝔠.readsAt.star`), and translate it by `(g, h)` in the Weil representation with characters `α`,
`β`. The theta functional of `Hom(W, U₀)` vanishes on its zero term along the isotropic line `X.k`,
the datum for `(W, U₀)` whose theta function is the mean over adelic translations along this line,
modulo rational ones. -/
lemma theta_zeroTerm_stdColDatum_eq_zero (U : Space E b u) {μ : NumberField.InfinitePlace E → ℤ}
    {m : Type} [Fintype m] [DecidableEq m] {u₀ : m → ℤˣ} {U₀ : Space E m u₀}
    (X : U.Splitting U₀ Unit) (𝔠 : SplitTameChar E μ) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (α β : AutChar E) (g : G E s) (h : G E u)
    (v : PairFock E s u) :
    θ (W.hom U₀) ((X.homTarget W).zeroTerm (pairWeil W U α β (g, h)
      (localDatum W U v (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦
        stdColDatum 𝔠.semilocalChar z wᵀ) 𝔠.readsAt.star))) = 0 := by
  -- The functional `ℓ` is invariant under the translations along `x = h⁻¹ X.kAdelic`, so it kills
  -- data supported on matrices that do not annihilate `x`.
  let ℓ : 𝒮 (W.hom U) →L[ℂ] ℂ :=
    θ (W.hom U₀) ∘L (X.homTarget W).zeroTerm ∘L pairWeil W U α β (g, h)
  let x : Matrix b Unit (𝔸 E) := h⁻¹.adeleMatrix * X.kAdelic
  have h_inv (a : Unit × n → 𝔸 E) (f : 𝒮 (W.hom U)) :
      ℓ (ϱ (W.hom U) (shiftMatrix s x 1 *ᵥ a) f) = ℓ f := by
    -- `(g, h)` turns the translation along `x` into one along the isotropic line of `X`.
    let a' := matrixToVec (vecToMatrix a * stdForm E s * g⁻¹.adeleMatrix * W.dualFrame.inv)
    have h_shift : pairWeil W U α β (g, h) (ϱ (W.hom U) (shiftMatrix s x 1 *ᵥ a) f) =
        ϱ (W.hom U) ((X.homTarget W).kAdelic *ᵥ a') (pairWeil W U α β (g, h) f) := by
      simp [x, a', rho_pairWeil, homTarget_kAdelic, kronecker_mulVec_eq_matrixToVec,
        vecToMatrix_matrixToVec, G.adeleMatrix, Matrix.mul_assoc]
    simp only [ℓ, ContinuousLinearMap.comp_apply, h_shift, zeroTerm_rho_kAdelic]
  let π : 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
    (evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))
  let Ψ (w : b × n → 𝔸f E) : ℂ := stdColDatum 𝔠.semilocalChar z ((vecToMatrix w).map π)ᵀ
  have hπ : ReadsAt (star ⁻¹' 𝔠.ramifiedPlaces) π := 𝔠.readsAt.star
  have h_mem : (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) ∈
      schwartzBruhat {w : Matrix b n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv wᵀ} :=
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar hz).transpose_mem_schwartzBruhat
  -- A matrix in the support has full rank, so it does not annihilate `x ≠ 0`.
  have h_supp (w : b × n → 𝔸f E) (hw : Ψ w ≠ 0) :
      (x.map (RingHom.snd _ _))ᴴ *
        (vecToMatrix w * (1 : Matrix n n (𝔸 E)).map (RingHom.snd _ _)) ≠ 0 := by
    obtain ⟨-, -, h_subset⟩ := h_mem
    have h_ne : X.k ≠ 0 := fun h_zero ↦ by simpa [h_zero] using X.gram_lk
    exact U.coordMatrix_mul_ne_zero (by simpa using h_ne) 1 (h_subset hw)
  have h_kill (f : 𝒮 (W.hom U)) :
      ℓ (Space.schrodingerOp (W.hom U) (star ⁻¹' 𝔠.ramifiedPlaces) Ψ f) = 0 :=
    map_schrodingerOp_eq_zero_of_invariant hπ.disjoint_star (hΨ := hπ.isSchwartzBruhat h_mem) x 1
      h_inv
      h_supp f
  -- The datum is `Ψ` at the conjugates of the places `𝔠.ramifiedPlaces`, tensored with `v` and
  -- vacuum elsewhere.
  change ℓ (localDatum W U v (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) hπ) = 0
  simpa [Ψ, localDatum, integrated_schrodingerOp] using h_kill _

end OnePlane

end RemovingPlanes

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.TheoremForPartners
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

variable (E s u) in
/-- Passing to adjoint maps: the change of coordinates that carries data for the pair `(U, W)` to
data for `(W, U⁻)`. Here `W` has signs `s`, `U` has signs `u` and the opposite space `U⁻` has
signs `-u`. -/
abbrev adjointCoords : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) :=
  flipCoords (E := E) (s := s) star_normNegOne_mul_self (t := u) rfl

/-- On finite adelic matrices `adjointCoords` is the conjugate transpose, scaled by the integral
unit `normNegOne` of norm `-1`. -/
lemma adjointCoords_finEquiv_apply (x : b × n → 𝔸f E) (i : n × b) :
    (adjointCoords E s u).finEquiv x i = (normNegOne (E := E) : Ô E) * star (x i.swap) :=
  rfl

/-- The real vector `y^ad` for `(W, U⁻)` that belongs to a real vector `y` for `(U, W)`: the image
of `y` under the real part of `adjointCoords`. -/
def adjointDatum (y : PairFock E u s) : PairFock E s (-u) := (adjointCoords E s u).realMap y

/-- Let `U`, `W` have signs `u`, `s` and let `y` be a vector of the real Fock space of `(U, W)` all
of whose moments are finite. Then so are all moments of `adjointDatum y`, the vector for `(W, U⁻)`
obtained by passing to adjoint maps; the opposite space `U⁻` has signs `-u`. -/
lemma IsSchwartzVector.adjointDatum {y : PairFock E u s} (hy : IsSchwartzVector y) :
    IsSchwartzVector (adjointDatum y) := by
  -- The real part `f.realEquiv` of the change of coordinates preserves the norm and the measure.
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  have h_norm (x : InfinitePlace E × b × n → ℂ) : ‖f.realEquiv x‖₊ = ‖x‖₊ := by
    have h_coord (i : InfinitePlace E × n × b) : ‖f.realEquiv x i‖₊ = ‖x (i.1, i.2.swap)‖₊ := by
      simp [f, flipCoords, starCoordEquiv, nnnorm, Prod.map, abs_unit_intCast]
    refine eq_of_forall_ge_iff fun c ↦ ?_
    simp only [pi_nnnorm_le_iff, h_coord, Prod.forall, Prod.swap_prod_mk]
    exact forall_congr' fun _ ↦ forall_comm
  have h_measure : MeasurePreserving f.realEquiv (normalizedVolume _) (normalizedVolume _) :=
    Heisenberg.IsVacuum.measurePreserving_equiv (realHeisenberg 1) (realHeisenberg 1)
      f.vac_realEquiv
  intro N
  calc fockMoment N (Exchange.adjointDatum y)
      = ∫⁻ x, (1 + ‖f.realEquiv x‖ₑ) ^ N * ‖y (f.realEquiv x)‖ₑ ∂normalizedVolume _ := by
        simp only [enorm, h_norm]
        rfl
    _ = fockMoment N y := h_measure.lintegral_comp_emb f.realEquiv.measurableEmbedding
        fun x ↦ (1 + ‖x‖ₑ) ^ N * ‖y x‖ₑ
    _ ≠ ⊤ := hy N

/-- Let `σ` split `n` into `b` and `r`, let `𝔠` be a tame character: a character `ν = 𝔠.character`
of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set `S = 𝔠.ramifiedPlaces` of split
places, and let `y` lie in the real Fock space of `(U, W)`. There is a number `a` of modulus one
with the following property. Let `Ψ` be a Schwartz–Bruhat function on left invertible matrices that
is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹` and `Ψ` on the first columns of
`k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`, and there
`Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `U⁻ = flipSpace U` be the opposite space, `adjointCoords` the
passage to adjoint maps from `(U, W)` to `(W, U⁻)`, and `y^ad = adjointDatum y` the image of `y`.
Then the datum with real part `y^ad`, the function `x ↦ Ψ xᵀ` at the conjugates of `S`
(`𝔠.readsAt.star`) and the vacuum elsewhere is `a` times the image of the datum with real part `y`,
the function `Ψ` at `S` (`𝔠.readsAt`) and the vacuum elsewhere. -/
lemma exists_localDatum_adjointDatum_eq_smul (W : Space E n s) (U : Space E b u) (σ : b ⊕ r ≃ n)
    {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat HasLeftInv → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        localDatum W (flipSpace U) (adjointDatum y)
            (fun x : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ xᵀ) 𝔠.readsAt.star =
          a • (adjointCoords E s u).map (localDatum U W y Ψ 𝔠.readsAt) := by
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  -- `ε` is the component at `𝔠.ramifiedPlaces` of the integral unit `normNegOne` of norm `-1`.
  let ε : (SemilocalField.O : Subring (LocProd 𝔠.ramifiedPlaces))ˣ :=
    normNegOne.map ((evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O).toMonoidHom
  refine ⟨𝔠.semilocalChar ε ^ card b,
    by simp [TameLocalChar.norm_eq_one, IsIntegralUnit, isIntegralUnit_iff_isUnit.2],
    fun Φ Ψ hΨ hΦΨ ↦ ?_⟩
  -- The flip transposes the matrix and scales it by `ε`, dividing `Ψ` by
  -- `𝔠.semilocalChar ε ^ card b`.
  have h_scale (x : b × n → 𝔸f E) :
      Ψ ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ =
        𝔠.semilocalChar ε ^ card b * Ψ ((vecToMatrix (f.finEquiv x)).map
          (evalPlaces 𝔠.ramifiedPlaces)) := by
    have h_matrix : (vecToMatrix (f.finEquiv x)).map (evalPlaces 𝔠.ramifiedPlaces) =
      (ε.val : LocProd 𝔠.ramifiedPlaces) •
        ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ := by
      simp [f, adjointCoords_finEquiv_apply, vecToMatrix, starRingEnd_apply, ← ext_iff, ε]
    rw [h_matrix]
    exact hΦΨ.right_eq_pow_mul_apply_smul ε _
  rw [map_integrated, flipCoords_map_schrodingerOp _ _ U W (flipSpace U) 𝔠.readsAt.disjoint_star _
    (hΨ := 𝔠.readsAt.isSchwartzBruhat hΨ), ← map_smul, Space.smul_schrodingerOp]
  -- Both sides have real part `y^ad`; the functions that name their finite parts agree.
  change (W.hom (flipSpace U)).integrated (adjointDatum y) ((W.hom (flipSpace U)).schrodingerOp
      (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E)))
      (fun x ↦ Ψ ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ)
        _) =
    (W.hom (flipSpace U)).integrated (adjointDatum y) ((W.hom (flipSpace U)).schrodingerOp _
      (fun x ↦ 𝔠.semilocalChar ε ^ card b * Ψ
        ((vecToMatrix (f.finEquiv x)).map (evalPlaces 𝔠.ramifiedPlaces))) _)
  simp only [h_scale]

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
-- module Solutions.GRHReadable.New.Spanning.Unfolding.TermStructure
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The structure of a term

An element `γ` gives two frames, with the spans `A⁺` and `γ A⁺`, and two isotropic spaces `A` and
`γ A` with the intersection `I_γ`. This file describes `A⁺_γ = A⁺ + γ A⁺`, its radical and its
orthogonal complement, which modulo `I_γ` is isometric to `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` by the map
`framePerpToX₀`. For an element that agrees and has `gr(γ) = 0` it proves that `A = A_{≤j} ⊕ I_γ`
and `γ A = γ A_{≤j} ⊕ I_γ` for `j = n - 1 - rk I_γ`, and that `j` is the cell rank of `γ`. It also
shows that `I_{u γ u'} = u I_γ` for `u`, `u'` in the unipotent group `U₀`, and that agreement
depends only on the double coset `U₀ γ U₀`. Finally it defines the set `Γ*` (`remainingTerms`) of
the terms that are left for the estimate of the second moment.

Here `n = ϱ + 1`, the frame is `e_1, …, e_{n-1}, z_N` (indexed from `0` in the code), `A` is spanned
by `e_1, …, e_{n-1}`, `A⁺ = A + E z_N`, and `A_{≤j}` is spanned by the first `j` vectors of the
frame. The space has rank `r` and `A^⊥ / A = X₀ ⊥ E z_N` with `X₀` of rank `k`. For `y` orthogonal
to `A` and `γ A` the classes of `y` and `γ⁻¹ y` are `y₀ + λ' z_N` and `y₀' + λ z_N`. A pair
`(μ, μ')` occurs at an index `a` if the two frames share a vector with coefficients `μ`, `μ'` at `a`
and `0` above `a`. In names, `_one` and `_coe` after a word for a span, as in `isotropicSpan_one`
and `flagSpan_coe`, refer to the frames `e_•` and `γ e_•`. The hypothesis `HasPrimitiveRoot5040 E`
says that `E` contains a primitive root of unity of order `5040`.

Notions from other files:
* `linkIsometry γ` is the link isometry `Υ_γ` of `X₀ ⊥ E z⁺` with `y₀ + λ z⁺ ↦ y₀' + λ' z⁺`.
* `termDisc γ` is `gr(γ) = |δ_n|² - N² |δ_{n-1}|²` for the leading minors `δ_j` of the matrix
  `frameProducts γ` of products of the two frames.
* `CharsAgree γ` (`γ` agrees) says that the character `unipotentChar` takes the same value at
  rational `u`, `u'` in `U₀` whenever `u γ = γ u'`.
* `HasCellRank j γ` says that one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs at all indices `a ≥ j`
  (`NormOnePairOccursFrom j γ`), that `δ_j ≠ 0`, and that `j = n` exactly when `gr(γ) ≠ 0`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

/-! ### The sum of the two frames and its orthogonal complement -/

/-- The map `y ↦ y₀` from `(A⁺_γ)^⊥` to `X₀`. -/
def framePerpToX₀ (γ : S.G E) : framePerp γ →ₗ[E] (𝔰.κ → E) :=
  (LinearMap.funLeft E E 𝔰.indexX₀).domRestrict (framePerp γ)

/-! ### The flags of the two frames and the cell rank -/

/-! ### The action of the unipotent group -/

/-! ### The terms that remain -/

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.IntegralAsCosetSum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrals over a quotient as finite sums over cosets with controlled multiplicity

A finite set of cosets serves as a weighted fundamental domain. For subgroups `S`, `A`, `J` of `H`
and a finite `T ⊆ H ⧸ J`:
* `New.Seesaw.coverMultiplicity`: the number of classes in `S ⧸ (S ⊓ A)` that have a
  representative `r` with `t ∈ r • T` (zero if infinite).
* `New.Seesaw.exists_finset_coverMultiplicity_dvd_pow`: for `H = New.Gf E ι`, levels `J ≤ A` and a
  compact `D` on which the `q ^ n`-th powers of conjugates of `J` fall into `A`, a `T` stable under
  `S ⊓ A` whose multiplicities divide powers of `q` at the points of `T` and at the points with a
  given property that forces their `S`-orbit to meet `D`.
* `New.Grading.exists_integral_eq_sum_over_cut`: if the periods of a function over the Bessel
  subgroup factor over `T` and the multiplicities are non-zero on its support, its integral over the
  quotient of the adelic group `New.G E ε` by the rational points of `New.Grading.besselGroup` is a
  constant times a sum over `T` weighted by the inverse multiplicities.

In these names, a "cut" is such a finite set `T` of cosets.

Notions from other files:
* `New.G E ε = New.GInf E ε × New.Gf E ι`: the adelic unitary group, with its infinite and finite
  parts.
* `New.IsLevel J`: `J` is an open subgroup of the compact open subgroup `New.stdLevel E ι` of
  integral points of `New.Gf E ι`; its index there is `New.stdLevelIndex J`.
* `New.Grading.besselGroup`: the Bessel (Fourier–Jacobi) subgroup of `New.G E ε` attached to a
  grading, with finite part `New.Grading.besselFin` and rational points `New.Grading.ratBessel`.
* `Subgroup.quotMeasure`: the measure on a group that computes integrals over the quotient by a
  subgroup acting on the left; `New.Grading.besselMeasure` is this measure for the quotient of the
  Bessel subgroup by its rational points.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.QuotientGroup _root_.MulAction _root_.GRHReadable.Set _root_.Set _root_.Pointwise _root_.ProbabilityTheory

namespace New.Seesaw

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

/-- Let `A` and `J` be levels in the finite adelic unitary group `Gf E ι`, let `η` be a left
invariant measure on the subgroup `S` giving `S ⊓ A` mass one, and let the finite set `T` of cosets
of `J` be stable under `S ⊓ A`. Let `m x = coverMultiplicity S A T x` be the number of classes of
`r ∈ S` modulo `S ⊓ A` with `r⁻¹ • x ∈ T`. The function equal to `1 / m` on `T` and zero off `T`,
evaluated at `u⁻¹ • t` and integrated over `u` in `S` against `η`, gives one if `m t ≠ 0` and zero
otherwise. -/
lemma lintegral_indicator_inv_coverMultiplicity {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {η : Measure S} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf S) = 1)
    (hT : ∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) (t : Gf E ι ⧸ J) :
    ∫⁻ u : S, (indicator T (fun x : Gf E ι ⧸ J ↦ (coverMultiplicity S A T x : NNReal)⁻¹) (u⁻¹ • t) :
      NNReal) ∂η =
      {x : Gf E ι ⧸ J | coverMultiplicity S A T x ≠ 0}.indicator 1 t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  set R : Set S := {u | u⁻¹ • t ∈ T}
  have hR_meas : MeasurableSet R := (T.finite_toSet.isClosed.preimage
    ((continuous_subtype_val.comp continuous_inv).smul continuous_const)).measurableSet
  -- The multiplicity is constant on the orbit of `t`, so the integrand is the constant
  -- `1 / coverMultiplicity S A T t` on `R` and zero off `R`.
  trans ((coverMultiplicity S A T t : NNReal)⁻¹ : NNReal) * η R
  · rw [← lintegral_indicator_const hR_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u⁻¹ • t ∈ T <;> simp [R, hu, coverMultiplicity_smul]
  by_cases h_ne : coverMultiplicity S A T t ≠ 0
  · -- `R` is a union of `coverMultiplicity S A T t` cosets of `S ⊓ A`, each of mass one.
    have hR_sat : R = QuotientGroup.mk (s := A.subgroupOf S) ⁻¹' (QuotientGroup.mk '' R) := by
      refine (subset_preimage_image _ R).antisymm fun r ⟨s, hs, hsr⟩ ↦ ?_
      have h_mem : r⁻¹ * s ∈ A.subgroupOf S := QuotientGroup.eq.mp hsr.symm
      simpa [R, mul_smul] using (hT (r⁻¹ * s) h_mem _).mp hs
    have hR_mass : η R = coverMultiplicity S A T t := by
      rw [hR_sat, measure_union_cosets hA.isOpen.preimage_val.measurableSet h_ne, hη, mul_one,
        coverMultiplicity]
    simp [hR_mass, h_ne, ENNReal.inv_mul_cancel]
  · simp [not_not.mp h_ne]

end Levels

section Bessel

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

omit [Fintype X] in
/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of `G E ε`
with Haar measure `haar`, and `Y.besselFin` the group of `u ∈ Gf E ι` with `(1, u)` in
`Y.besselGroup`. Let `β` be measurable on `G E ε`, of integral one over each orbit of
`Y.besselGroup`, let `η` be a left invariant measure on `Y.besselFin`, and let `φ` be measurable on
`Gf E ι`. The integral of the weight `g ↦ (∫ u, β (g.1, u) ∂η) * φ g.2` over the orbit of `t` under
`Y.besselGroup` is the integral of `u ↦ φ (u⁻¹ * t.2)` against `η`. -/
lemma lintegral_besselGroup_cutoff_mul {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1) (η : Measure Y.besselFin)
    [SFinite η] [IsMulLeftInvariant η] {φ : Gf E ι → ENNReal} (hφ : Measurable φ) (t : G E ε) :
    ∫⁻ r : Y.besselGroup, (∫⁻ u : Y.besselFin, β ((r * t : G E ε).1, u) ∂η) * φ (r * t : G E ε).2
        ∂haar =
      ∫⁻ u : Y.besselFin, φ ((u : Gf E ι)⁻¹ * t.2) ∂η :=
  -- Substitute `r ↦ (1, u⁻¹) * r`, then `u ↦ r.2 * u`: this moves `r` from `φ` to `β`, whose orbit
  -- integral is one.
  calc
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ (r * t : G E ε).2 ∂haar ∂η := by
      rw [← lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun r ↦ (lintegral_mul_const _ (by fun_prop)).symm
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ ((u : Gf E ι)⁻¹ * (r * t : G E ε).2) ∂haar ∂η := by
      refine lintegral_congr fun ⟨u, hu⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨(1, u⁻¹), Y.besselFin.inv_mem hu⟩ : Y.besselGroup)]
      simp [mul_assoc]
    _ = ∫⁻ r : Y.besselGroup, ∫⁻ u : Y.besselFin,
        β (r * (t.1, (u : Gf E ι))) * φ ((u : Gf E ι)⁻¹ * t.2) ∂η ∂haar := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun ⟨r, hr⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨r.2, Y.snd_mem_besselFin hr⟩ : Y.besselFin)]
      simp [mul_assoc, Prod.mul_def]
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_mul_const _ (by fun_prop), hβ, one_mul]

/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of the
adelic unitary group `G E ε = GInf E ε × Gf E ι`, and `Y.ratBessel` the rational points of that
subgroup. Let `w` be a measurable weight on `G E ε` such that the integral of `r ↦ w (r * t)` over
`Y.besselGroup`, against its Haar measure `haar`, is one for `t` in the measurable set `U` and zero
otherwise. Let `f` vanish off `U` and be measurable, left invariant (`FixesLeft`) under
`Y.ratBessel` and integrable on the quotient of `G E ε` by it. Then the integral of `f` over this
quotient is the `w`-weighted integral over `t` of the period of `r ↦ f (r * t)` over `Y.besselGroup`
modulo `Y.ratBessel`. -/
lemma integral_quotMeasure_eq_integral_withDensity {w : G E ε → ENNReal} (hw : Measurable w)
    {U : Set (G E ε)} (hU : MeasurableSet U)
    (h_orbit : ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t)
    {f : G E ε → ℂ} (hf_meas : Measurable f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.quotMeasure) (hf_supp : ∀ g : G E ε, g ∉ U → f g = 0) :
    ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
      ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w := by
  -- The map `(t, r) ↦ r * t` carries the weighted measure times Haar measure to the measure on `U`.
  have h_push : MeasurePreserving (fun p : G E ε × Y.besselGroup ↦ (p.2 : G E ε) * p.1)
      ((volume.withDensity w).prod haar) (volume.restrict U) := by
    rw [← withDensity_indicator_one hU, ← funext h_orbit]
    simpa only [Measure.inv_eq_self, Subgroup.smul_def, smul_eq_mul] using
      measurePreserving_smul_prod (ν := (haar : Measure Y.besselGroup)) (μ := volume) hw
  have h_restrict :
      Y.ratBessel.quotMeasure.restrict U = Y.ratBessel.quotMeasure (volume.restrict U) :=
    restrict_withDensity' U _
  -- Unfold in stages along the inclusion of `Y.besselGroup`, with `h_push` as the fibration.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp, h_restrict]
  refine (integral_quotMeasure_stages _ haar id Y.besselGroup.subtype_injective h_push
    (map_subgroupOf_eq_of_le inf_le_right) hf_meas hf_rat ?_).2
  simpa only [h_restrict] using hf_int.restrict (s := U)

/-- Let `Y` be a grading of the hermitian space `V`, with Bessel subgroup `Y.besselGroup` of
`G E ε`, finite part `Y.besselFin` and rational points `Y.ratBessel`. Given a level `A` and a
function `a` on `GInf E ε`, there is a constant `κ` with the following property. For every level
`J`, finite set `T ⊆ Gf E ι ⧸ J` (the "cut"), function `f` on `G E ε` and function `b` on
`Gf E ι ⧸ J`, the integral of `f` over the quotient of `G E ε` by `Y.ratBessel` is
`κ * ∑ t ∈ T, b t / m t`, where `m t = coverMultiplicity Y.besselFin A T t` counts the classes of
`r ∈ Y.besselFin` modulo `A` with `r⁻¹ • t ∈ T`, whenever:
* `hf_cont`, `hf_rat`, `hf_int`: `f` is continuous, left invariant under `Y.ratBessel` (`FixesLeft`)
  and integrable for `Y.ratBessel.quotMeasure`, the measure of integration over the quotient;
* `hT_stable`: `T` is stable under `Y.besselFin ⊓ A`;
* `hf_supp`: `m ≠ 0` at the finite part of each point where `f ≠ 0`;
* `h_period`: at each `t` with finite part in `T`, the integral of `r ↦ f (r * t)` over
  `Y.besselGroup` modulo `Y.ratBessel` is the index `stdLevelIndex J` of `J` in `stdLevel E ι` times
  `a t.1 * b t.2`. -/
lemma _root_.GRHReadable.New.Grading.exists_integral_eq_sum_over_cut (A : Subgroup (Gf E ι)) [hA : IsLevel A]
    (a : GInf E ε → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι)} [IsLevel J] {T : Finset (Gf E ι ⧸ J)} {f : G E ε → ℂ}
      (b : Gf E ι ⧸ J → ℂ) (_hf_cont : Continuous f) (_hf_rat : Y.ratBessel.FixesLeft f)
      (_hf_int : Integrable f Y.ratBessel.quotMeasure)
      (_hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T)
      (_hf_supp : ∀ g : G E ε, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0)
      (_h_period : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
        stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
        κ * ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t := by
  -- From a cutoff `β` for `Y.besselGroup` acting on `G E ε` we build a weight `α g.1 * ψ g.2`
  -- whose integral over each orbit is `1` on `U = {coverMultiplicity ≠ 0}` and `0` off it.
  -- Unfolding in stages turns the integral into the weighted integral of the period; this
  -- factors, and the finite part is a sum over `T`.
  -- `η` is the Haar measure on `Y.besselFin` that gives `Y.besselFin ⊓ A` mass one.
  let K : TopologicalSpace.PositiveCompacts Y.besselFin :=
    ⟨⟨A.subgroupOf Y.besselFin, hA.isCompact.preimage_val⟩,
      ⟨1, hA.isOpen.preimage_val.interior_eq.ge A.one_mem⟩⟩
  let η : Measure Y.besselFin := haarMeasure K
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : G E ε → ENNReal, Measurable β ∧
      ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1 :=
    (hasCutoff_of_proper : HasCutoff (haar : Measure Y.besselGroup) (G E ε)).out
  let α (g : GInf E ε) : ENNReal := ∫⁻ u : Y.besselFin, β (g, u) ∂η
  refine ⟨∫ g, a g ∂volume.withDensity α, ?_⟩
  intro J hJ T f b hf_cont hf_rat hf_int hT_stable hf_supp h_period
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  let ψ : Gf E ι ⧸ J → NNReal :=
    indicator T fun t ↦ (coverMultiplicity Y.besselFin A T t : NNReal)⁻¹
  have hψ_meas : Measurable fun g : Gf E ι ↦ ψ g := Continuous.measurable (by fun_prop)
  let w (g : G E ε) : ENNReal := α g.1 * ψ g.2
  have hw_meas : Measurable w := by fun_prop
  let U : Set (G E ε) := {g | coverMultiplicity Y.besselFin A T g.2 ≠ 0}
  have hU : MeasurableSet U := (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h_orbit (t : G E ε) : ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t :=
    calc
      _ = ∫⁻ u : Y.besselFin, ψ (u⁻¹ • (t.2 : Gf E ι ⧸ J)) ∂η :=
        lintegral_besselGroup_cutoff_mul hβ_meas hβ η hψ_meas.coe_nnreal_ennreal t
      _ = _ := lintegral_indicator_inv_coverMultiplicity haarMeasure_self hT_stable t.2
  have h_index : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero hJ.isOpen
  have h_finite_part : ∫ g : Gf E ι, ψ g • b g = (stdLevelIndex J : ℂ)⁻¹ *
      ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t :=
    (integral_indicator_smul_quotient T _ b).trans (by simp)
  calc
    _ = ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w :=
      integral_quotMeasure_eq_integral_withDensity hw_meas hU h_orbit hf_cont.measurable hf_rat
        hf_int fun g hg ↦ not_imp_comm.1 (hf_supp g) hg
    -- The weight vanishes unless `t.2 ∈ T`, where `h_period` gives the period.
    _ = ∫ t : G E ε, (stdLevelIndex J : ℂ) * (a t.1 * b t.2) ∂volume.withDensity w := by
      refine integral_congr_ae ((ae_withDensity_iff hw_meas).2 (.of_forall fun t ht ↦ ?_))
      exact h_period t (by_contra fun h ↦ ht (by simp [w, ψ, h]))
    _ = stdLevelIndex J * ((∫ g, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g) := by
      rw [integral_const_mul, integral_withDensity_mul_eq_mul (by fun_prop) hψ_meas a fun g ↦ b g]
    _ = _ := by
      rw [h_finite_part]
      field_simp

end Bessel

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.StandardLines
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The standard lattice of a graded space, line by line

Let `Y` grade the hermitian space `V` by an index set `X ⊕ Unit` of grade `0` and a string of `s`
basis vectors, and let the finite frame of `V` span the same lattice `Λ` as the standard basis
`New.gradedLatticeBasis`. The intersection `Λ⁻` of `Λ` with the span of the string and its
projection `Λ⁺` to this span are sums of lines.

* `New.Grading.SpansLattice.isGraded`: `Λ` is graded.
* `New.Grading.SpansLattice.mem_latticeMinus_iff`, `New.Grading.SpansLattice.mem_latticePlus_iff`:
  the generators of the lines; they differ only by `N⁻¹` at the middle vector of the string.
* `New.Grading.SpansLattice.mem_lattice_and_stringProj_eq_zero_iff`: for odd `s`, the
  intersection of `Λ` with the span of `X ⊕ Unit`.
* `New.Grading.SpansLattice.stringSum_mem_latticeMinus_iff`,
  `New.Grading.SpansLattice.stringSum_mem_latticePlus_iff`: the generators on the lines of the
  vectors `𝔢 ^ i`, for the scale `u = (a / ā) ^ ⌊(s + 2) / 2⌋` and when the constant `c` of `Y`
  has the valuations of `a ā`.
* `New.Grading.SpansLattice.map_stringMapFin_latticePlus`: under the same conditions, the shift to
  a space with a string of `s - 1` vectors and the same constant `c` takes `Λ⁺` onto `a Λ'⁻`.
* `New.Grading.SpansLattice.odd_of_notMem_latticeMinus`: a vector of `Λ⁺` outside `Λ⁻` exists
  only for odd `s`.
* `New.Grading.SpansLattice.exists_place_generates_of_notMem_latticeMinus`: such a vector
  generates `Λ⁺` over `Λ⁻` at some place above `N`.

The results on `Λ⁺` and on the span of `X ⊕ Unit` assume that `N` is split and squarefree
(`IsSplitSquarefree P N π`).

Notions from other files:
* `Y.SpansLattice a π u`: the lattice `Λ = V.lattice 1` has the standard basis
  `New.gradedLatticeBasis Y.indexEquiv a π u` over the integral finite adeles `Ô E`. This basis
  consists of the vectors of `X`, the multiples of the string vectors `b` by `lineIdele a u b`, and
  the last vector `e₀` of `X ⊕ Unit`, replaced for odd `s` by `e₀ / π̄ + u z / (π π̄)`, where `z`
  is the middle vector of the string.
* `IsSplitSquarefree P N π`: `N = π π̄`, where `π` is a uniformiser at the places of `P`, a unit
  elsewhere, and no place of `P` has its conjugate in `P`.
* `Y.stringSum t`: the vector `∑ t i • 𝔢 ^ i`, where `𝔢 ^ i = Y.stringPower i` is a multiple of
  the string vector `i` by an element of `E`.
* `Y.genericConst`: the constant `c` of the grading, a nonzero element of `E` fixed by conjugation.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Pointwise _root_.Valued

noncomputable section

namespace New

open _root_.GRHReadable.New.Seesaw

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N (X ⊕ Unit) s} {Y' : Grading V' N (X' ⊕ Unit) (s - 1)} {a π : (𝔸f E)ˣ}
  {u : unitary (𝔸f E)} {P : Finset (FinPlace E)}

open scoped _root_.Classical in
/-- Let `N = π π̄`, with `π` a uniformiser at the places of `P` and a unit elsewhere, and no place
of `P` conjugate to a place of `P`. Then `N` is a uniformiser at the places of `P` and their
conjugates, and a unit elsewhere. -/
lemma Seesaw.IsSplitSquarefree.v_algebraMap (hπ : IsSplitSquarefree P N π) (w : FinPlace E) :
    v (algebraMap E (𝔸f E) N w) = if w ∈ P ∨ star w ∈ P then WithZero.exp (-1) else 1 := by
  rw [hπ.algebraMap_eq_mul_star, finAdele_mul_apply, map_mul, v_star_apply, hπ.v_apply,
    hπ.v_apply]
  by_cases hw : w ∈ P <;> simp +contextual [hw, hπ.star_notMem w]

/-- Under `IsSplitSquarefree P N π` the element `N = π π̄` is integral, being a uniformiser or a
unit at every place. -/
lemma Seesaw.IsSplitSquarefree.algebraMap_mem_Ô (hπ : IsSplitSquarefree P N π) :
    algebraMap E (𝔸f E) N ∈ Ô E := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [hπ.v_algebraMap]
  split_ifs <;> simp [← WithZero.exp_zero, -WithZero.exp_neg]

omit [DecidableEq ι] in
/-- The string coordinates of a combination of the vectors of `New.gradedLatticeBasis`: the
coordinate of `gradedLatticeBasis e a π u *ᵥ c` at the string vector `b` is `lineIdele a u b` times
the coefficient `c` at `b`. For the middle vector, with `b = b.rev`, there is an added term:
`u (π̄ π)⁻¹` times the coefficient `c` at the last index `.inr ()` of `X ⊕ Unit`. -/
lemma gradedLatticeBasis_mulVec_apply_inr (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (c : ι → 𝔸f E) (b : Fin s) :
    (gradedLatticeBasis e a π u *ᵥ c) (e (.inr b)) =
      (if b = b.rev then u.val * (star π * π)⁻¹.val else 0) * c (e (.inl (.inr ()))) +
        (lineIdele a u b).val * c (e (.inr b)) := by
  simp [gradedLatticeBasis, lineIdele, mulVec, dotProduct, ← e.sum_comp, diagonal_apply,
    apply_ite Units.val]

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.Sandwich
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounds for the lattices of points on graded spaces

Let `Λ'` be the lattice `V.lattice x` of a finite point `x` of a graded space and `Λ` the lattice
of the point `1`. The file proves lattice steps of the induction for the bounds
`Q̄ ^ k Λ⁻ ⊆ Λ'⁻ ⊆ Q ^ (-k) Λ⁻`, where `q` generates `Q`.

* `New.Grading.smul_latticeMinus_le_of_map_latticePlus`: if `sh Λ⁺` is `a` times the `Λ⁻` of the
  next space, then the upper bound on one space and an inclusion `(q̄ / a) sh Λ'⁺ ⊆ Λ''⁻`, with
  `Λ''` the lattice of a point on the next space, give the lower bound on the next space.
* `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt`: for a grading over `X ⊕ Unit`,
  duality turns the lower bound into both bounds, unless `s` is odd and `Λ'` splits along `X ⊕ Unit`
  at a place above `N`.
* `New.Grading.LatticeSplitsAt.conj_scalarFin_mem`: if `Λ'` splits along `X` at a place `w ≠ w̄`,
  then the integral scalings of `X` supported at `w` and `w̄` preserve `Λ'`.

Notions from other files:

* `Gf E ι`: the finite adelic unitary group in the variables `ι`, whose elements are the finite
  points. The lattice `V.lattice x` is spanned over `Ô E` by the columns of `V.xFin * x`, where
  `V.xFin` is the finite frame of the hermitian space `V`.
* `New.Grading V N X s`: a splitting of the basis `ι` of `V` into an orthonormal part `X` of grade
  `0` and a string of `s` vectors, where vector `i` pairs only with vector `s - 1 - i`, to `1`,
  except that the middle vector (for odd `s`) pairs with itself to `-N`.
* `Y.latticePlus x`, `Y.latticeMinus x`: the projection `Λ'⁺` of the lattice of `x` to `X^⊥` and
  its intersection `Λ'⁻` with `X^⊥`, the span of the string.
* `Y.stringMapFin Y'`: the shift `sh` from the vectors of one graded space to those of the next.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Pointwise _root_.Valued

noncomputable section

namespace New

open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Space

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}

namespace Grading

section Splitting

/-- In rational coordinates, the finite point `Y.inclXFin (scalarFin X z)` of `U(V)`, which scales
`X` by `z`, sends a vector `y` to `y + (z - 1) (y - p y)`, where `p = Y.stringProj` is the
projection to `X^⊥`. -/
lemma inclXFin_scalarFin_mulVec {Y : Grading V N X s} (z : unitary (𝔸f E)) (y : ι → 𝔸f E) :
    V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z)) *ᵥ y =
      y + (z.val - 1) • (y - Y.stringProj y) := by
  ext1 i
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective i <;>
    simp [ratCoordMatrixFin_inclXFin, submatrix_mulVec_equiv, fromBlocks_mulVec,
      stringProj_apply_inl, stringProj_apply_inr, sub_mul, scalarFin]

/-- At a place `u` where the unitary adele `z` is `1`, the finite point that scales `X` by `z`,
conjugated by the finite frame `V.xFin` into rational coordinates, has the identity matrix. -/
lemma inclXFin_scalarFin_map_evalAt {Y : Grading V N X s} {z : unitary (𝔸f E)} {u : FinPlace E}
    (hz : z.val u = 1) :
    (V.xFin * Y.inclXFin (scalarFin X z) * V.xFin⁻¹).map (evalAt u) = 1 := by
  refine Units.ext ?_
  change (V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z))).map (evalAt u) = 1
  rw [ratCoordMatrixFin_inclXFin]
  ext i l
  obtain ⟨i | i, rfl⟩ := Y.indexEquiv.surjective i <;>
    obtain ⟨l | l, rfl⟩ := Y.indexEquiv.surjective l <;>
    simp [scalarFin, one_apply, diagonal_apply, apply_ite, hz]

/-- Let `x` be a point of the finite adelic unitary group `Gf E ι` whose lattice, spanned by the
columns of `V.xFin * x`, splits along `X` at a place `w ≠ w̄`: there its projection to `X^⊥` lies in
the lattice. Let `z` be an integral unitary adele that is `1` off `w` and `w̄`. Then the conjugate
by `x` of the scaling `Y.inclXFin (scalarFin X z)` of `X` by `z` lies in `maxCompactAt ι w`: it is
integral and trivial off `w` and `w̄`. -/
lemma LatticeSplitsAt.conj_scalarFin_mem {Y : Grading V N X s} {w : FinPlace E} {x : Gf E ι}
    (h_split : Y.LatticeSplitsAt w x) (hw : star w ≠ w)
    {z : unitary (𝔸f E)} (hz_int : z.val ∈ Ô E)
    (hz_off : ∀ u : FinPlace E, u ≠ w → star u ≠ w → z.val u = 1) :
    x⁻¹ * (Y.inclXFin (scalarFin X z) * x) ∈ maxCompactAt ι w := by
  refine ⟨V.conj_mem_stdLevel_iff.2 fun y hy ↦ ?_, mem_supportedOn.2 fun u hu hu' ↦ ?_⟩
  · -- The conjugate is integral, as the scaling by `z` maps the lattice of `x` into itself.
    show V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z)) *ᵥ y ∈ V.lattice x
    have h_supp : z.val - 1 = (z.val - 1) * (idem {w} + idem {star w}) := by
      ext u
      by_cases hu : u = w
      · simp [hu, hw.symm]
      by_cases hu' : u = star w
      · simp [hu', hw]
      -- At a place other than `w` and `w̄` both sides are `0`.
      have h_off : z.val u = 1 := hz_off u hu fun h_eq ↦ hu' (eq_star_of_eq_star h_eq.symm)
      simp [h_off]
    rw [inclXFin_scalarFin_mulVec, h_supp, mul_smul, add_smul]
    -- The two components of the part of `y` in `X`, at `w` and at `w̄`, lie in the lattice.
    exact add_mem hy ((V.lattice x).smul_mem ⟨_, sub_mem hz_int (one_mem _)⟩ (add_mem
      (h_split.idem_smul_sub_stringProj_mem hy) (h_split.conj.idem_smul_sub_stringProj_mem hy)))
  · -- The conjugate is trivial at a place other than `w` and `w̄`, where `z` is `1`.
    have h_scaling : atPlace u (Y.inclXFin (scalarFin X z)) = 1 := by
      simpa [atPlace, mul_eq_one_iff_eq_inv] using inclXFin_scalarFin_map_evalAt (hz_off u hu hu')
    simp [h_scaling]

end Splitting

/-- Write `Λ⁺` and `Λ'⁺` for the projections to `X^⊥` of the lattices of `1` and `x`, `Λ⁻` and `Λ'⁻`
for their intersections with `X^⊥`, and `M⁻` and `M'⁻` for the intersections with `X'^⊥` of the
lattices of `1` and `x'` in `V'`. Let `sh Λ⁺ = a M⁻` and `(q̄ / a) sh Λ'⁺ ⊆ M'⁻` for finite ideles
`a`, `q`. Then the upper bound `q ^ k Λ'⁻ ⊆ Λ⁻` on `V` gives `q̄ ^ (k + 1) M⁻ ⊆ M'⁻` on `V'`. -/
lemma smul_latticeMinus_le_of_map_latticePlus {Y : Grading V N X s} {Y' : Grading V' N X' (s - 1)}
    {a q : (𝔸f E)ˣ} {k : ℕ} {x : Gf E ι} {x' : Gf E ι'}
    (h_shift_one_eq : (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      a.val • Y'.latticeMinus 1)
    (h_upper : q.val ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1)
    (h_shift_le : (star q / a).val •
      (Y.latticePlus x).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤ Y'.latticeMinus x') :
    star q.val ^ (k + 1) • Y'.latticeMinus 1 ≤ Y'.latticeMinus x' := by
  refine smul_le_iff_forall.2 fun y hy ↦ ?_
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ Y.latticePlus 1, Y.stringMapFin Y' z = a.val • y :=
    h_shift_one_eq.ge (Submodule.smul_mem_pointwise_smul y a.val _ hy)
  -- The dual `q̄ ^ k Λ⁺ ⊆ Λ'⁺` of the upper bound puts `q̄ ^ k z` into `Λ'⁺`.
  have h_mem : star (q.val ^ k) • z ∈ Y.latticePlus x :=
    smul_le_iff_forall.1 (star_smul_latticePlus_le h_upper) z hz
  have h_eq : star q.val ^ (k + 1) • y =
      (star q / a).val • Y.stringMapFin Y' (star (q.val ^ k) • z) := by
    rw [map_smul, hzy, smul_smul, smul_smul, mul_right_comm, ← Units.val_mul, div_mul_cancel,
      Units.coe_star, star_pow, pow_succ']
  rw [h_eq]
  exact smul_le_iff_forall.1 h_shift_le _ (Submodule.mem_map_of_mem h_mem)

/-- Suppose that each translate `r x` by the finite Bessel subgroup `Y.besselFin` whose lattice is
graded (closed under the projections to the grades) has the bounds `Y.HasLatticeBounds q k`. Then
the orbit of `x` is bounded: some translate has both properties, as every orbit has a graded
lattice. The field `E` is assumed to contain a primitive root of unity of order `5040`. -/
lemma HasBoundedOrbit.of_forall [HasPrimitiveRoot5040 E] {Y : Grading V N X s} {q : 𝔸f E} {k : ℕ}
    {x : Gf E ι} (h_bounds : ∀ r ∈ Y.besselFin,
      Y.IsGraded (V.lattice (r * x)) → Y.HasLatticeBounds q k (r * x)) :
    Y.HasBoundedOrbit q k x := by
  obtain ⟨u, hu, h_graded⟩ :
      ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) :=
    Y.exists_isGraded x
  have hu_bessel : u ∈ Y.besselFin := Y.unipotent_le_besselGroup hu
  exact ⟨u, hu_bessel, h_graded, h_bounds u hu_bessel h_graded⟩

end Grading

end New

end
end GRHReadable
end


