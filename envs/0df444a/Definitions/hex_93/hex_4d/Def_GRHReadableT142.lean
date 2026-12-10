-- Prove2me | Definitions.hex_93.hex_4d.Def_GRHReadableT142
-- name    : GRHReadableT142
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:43:22.042866+00:00
-- url     : https://prove2.me/theorems/934df195-4500-5949-9ae7-00db49b1303e
-- title:
--   Definitions bundle GRHReadableT142 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 25 declarations of that development: 4 definitions, 1 inductive type or structure and 20 theorems. The definitions and types are `GRHReadable.New.Variety.TangentBound.TangentBoundData`, `GRHReadable.New.Variety.TangentBound.sqZeroSpecMap`, `GRHReadable.New.Variety.TangentBound.toSqZeroSpec`, `GRHReadable.New.Variety.UniversalFamily.GraphClosure`, `GRHReadable.New.Variety.UniversalFamily.datumPoint`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.Shimura.CongruenceRelation.KernelReduction`, `Lib.Shimura.Deformation.TangentBound`, `Lib.Shimura.Deformation.TangentCount`, `Lib.Shimura.Eigenspace`, `Lib.Shimura.IntegralModel.UniversalFamily`, `Lib.Shimura.ThetaModuli.UniversalFamily`, `Lib.Shimura.Uniformisation.TorusModel`.
--
--   **Imports.** It imports the bundles `GRHReadableT119`, `GRHReadableT120`, `GRHReadableT121`, `GRHReadableT122` and `GRHReadableT123` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT154`, `GRHReadableT155` and `GRHReadableT156`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_dc.hex_21.Def_GRHReadableT119
import Definitions.hex_24.hex_88.Def_GRHReadableT120
import Definitions.hex_b4.hex_c4.Def_GRHReadableT121
import Definitions.hex_db.hex_62.Def_GRHReadableT122
import Definitions.hex_2f.hex_0e.Def_GRHReadableT123

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison theorem and finiteness of p-adic cohomology

This file concerns a proper scheme `Y` over `R` that is charted over an algebraic closure `Ω` of `ℚ`
(`New.Variety.IsCharted`). A p-adic test is a product of valuation rings over `O_C`, the integers of
`ℂ_p`, and `O^♭` is the tilt of `O_C`. The primitive comparison theorem compares the mod `p`
cohomology of `Y`, tensored with `O^♭`, with the cohomology of its points in p-adic tests with
tilted coefficients.

## Main definitions and results

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over `Ω`,
  and assume `IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))`. Then `Y_Ω` has flat base change and
  finite mod `p` cohomology, and the comparison map is bijective.
* `New.Variety.finite_padic_cohomology`: the cohomology with coefficients `ℤ_p` is finitely
  generated; hence `New.Variety.ellAdicCohom R Ω n`, which is `ℚ_p ⊗` this module, is
  finite-dimensional at `Y`.
* `New.Variety.ellAdicCohom.continuous_galoisAction`: the Galois action
  `New.Variety.ellAdicCohom.galoisAction` is continuous, tested on a vector and a linear map to
  `Q̄_p ^ N`. Modulo `p ^ k` a class is defined over finitely many elements of `Ω`, so it is fixed
  by an open subgroup.

Notions from other files:
* `New.Variety.genericTestOver`: The functor sending a p-adic test with ring R to R[1/p], a test
  over Ω with algebra structure through Ω → ℂ_p.
* `New.Variety.primitiveMap`: The natural map O^♭ ⊗ LC(Spec S[1/p], 𝔽_p) → S^♭ on p-adic tests S,
  with LC the locally constant functions; its source is `New.Variety.oFlatLocConst`.
* `New.Variety.HasFlatBaseChange` N: M ⊗ Hⁿ(N, Φ) → Hⁿ(N, M ⊗ Φ) is bijective for flat M.
* `New.Variety.testPoints`: For R → O_C, the functor sending an R-scheme X to the functor S ↦ X(S)
  of its points over R in p-adic tests.
* `New.Variety.H`: `H N F n` is Extⁿ(N, F) among functors to abelian groups; for
  `N = freeAb X = ℤ[X]` it is the cohomology Hⁿ(X, F). `testIncl ⋙ X` restricts `X` to test rings.

## Relation to the literature

Known result: Finiteness and Galois continuity of p-adic étale cohomology. The result is stated for
cohomology on test rings, not identified with étale cohomology, of proper schemes charted over an
algebraic closure of Q, with constant coefficients, where integral coefficients are the Witt vectors
of the mod p functions. Finiteness is lifted from finiteness modulo p, which comes from the
primitive comparison. Source: SGA 4, Exp. XIV (Artin), finiteness for proper morphisms; Scholze 2013
Thm 1.1; by duality, Zavyalov arXiv 2301.03821 Appl. 1.3.4.

See also `Lib.PadicComparison.HodgeTate.PeriodMap`.
-/

/-! ## The primitive comparison theorem and flat base change -/

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/

section FiniteCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.ModuleCat.Algebra

namespace New.Variety

variable {p : ℕ} [ThePrime p]
  {R : CommRingCat} [Algebra R Ω]
  {Y : Over (AlgebraicGeometry.Spec R)} [IsCharted (R := R) Y Ω] [AlgebraicGeometry.IsProper Y.hom]

/-- Let `Y` be proper over `R` and charted over `Ω`, and `Gal(Ω/K)` the profinite Galois group of
`Ω` over a field `K`, acting `R`-linearly. For a class `x` in `Vⁿ(Y) = ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)` and a
`ℚ_p`-linear map `l : Vⁿ(Y) → Q̄_p ^ N`, the map `g ↦ l (g x)` is continuous. -/
lemma ellAdicCohom.continuous_galoisAction (n : ℕ) (K : Type*) [Field K] [Algebra K Ω] [Algebra R K]
    [IsScalarTower R K Ω] [G : IsProGalois Gal(Ω/K) K Ω]
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) {N : ℕ}
    (l : ellAdicCohom R Ω n ⟨Y⟩ →ₗ[ℚ_[p]] Fin N → PadicAlgCl p) :
    Continuous fun g : Gal(Ω/K) ↦ l (galoisAction R Ω Gal(Ω/K) Y n g x) := by
  -- Reduce to a pure tensor `a ⊗ t` and to continuity at `g₀`: given a neighbourhood `U` of `0`,
  -- find an open subgroup of `g` with `L (g t - t) ∈ U`, where `L y = l (g₀ (a ⊗ y))`. The image of
  -- `L` is compact, so `p ^ k` maps it into `U`; and `g t - t` is divisible by `p ^ k` as soon as
  -- `g` fixes the finitely many elements of `Ω` over which `t` modulo `p ^ k` is defined.
  let M := H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n
  obtain ⟨S, rfl⟩ : ∃ S : Finset (ℚ_[p] × M), x = ∑ i ∈ S, i.1 ⊗ₜ[ℤ_[p]] i.2 := x.exists_finset
  -- `l` after the action of `g` is additive, so the map is a sum of maps `g ↦ l (g (a ⊗ t))`.
  -- `erw`: the sum lives in the tensor product, which is the cohomology only up to unfolding.
  erw [funext fun _ ↦ map_sum (l ∘ₗ _) ..]
  refine continuous_finsetSum S fun ⟨a, t⟩ _ ↦ continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  refine tendsto_sub_nhds_zero_iff.1 fun U hU ↦ (map_mul_left_nhds_one _).ge (Filter.mem_map.2 ?_)
  let L : M →ₗ[ℤ_[p]] Fin N → PadicAlgCl p :=
    (l ∘ₗ galoisAction R Ω Gal(Ω/K) Y n g₀).restrictScalars ℤ_[p] ∘ₗ TensorProduct.mk _ _ _ a
  -- `M` is finitely generated, so `L M` is compact, hence bounded.
  have h_bounded : Bornology.IsVonNBounded ℚ_[p] (Submodule.map L ⊤ : Set (Fin N → PadicAlgCl p)) :=
    (Submodule.isCompact_of_fg (.map L (finite_padic_cohomology n).fg_top)).isVonNBounded ℚ_[p]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Set.MapsTo ((p : ℚ_[p]) ^ k • ·) (Submodule.map L ⊤ : Set _) U :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).eventually
      ((h_bounded hU).eventually_nhds_zero (mem_of_mem_nhds hU))).exists
  -- `q` is reduction modulo `p ^ k`: the sequence `0 → ℤ_p → ℤ_p → W_k(𝔽_p) → 0` is exact.
  obtain ⟨q, hq⟩ := exists_ellAdicCoeff_modShortExact_pow (ℓ := p) k
  -- The cohomology of `Y_Ω` with these coefficients is the colimit over the subalgebras generated
  -- by finite subsets `s` of `Ω`, so `t` modulo `p ^ k` is the pullback of a class `z` at some
  -- stage `s`. Take `g` in the intersection of the stabilisers of the elements of `s`.
  obtain ⟨s, z, hz⟩ :=
    ((isProperOver_pointsToBase Y.hom).isCohomContinuous.isFilteredColimit_adjoin _ Ω (𝟙 _) n).2
      (t.push _ q n)
  filter_upwards [s.eventually_all.mpr fun b _ ↦ (G.isOpen_stabilizer b).mem_nhds rfl] with g hg
  simp only [Set.mem_preimage, map_mul]
  -- `gt` is the integral class `g t`: the pullback of `t` along the automorphism `g` of `Y_Ω`.
  let gt : M := H.map _ (freeAb.map (mapOnTests (baseChangeTransition (pointsToBase Y.hom)
    (CommRingCat.ofHom (MulSemiringAction.toAlgAut Gal(Ω/K) R Ω g : Ω →+* Ω)) (by aesop)))) n t
  change L gt - L t ∈ U
  -- Pullback commutes with reduction, and `g` is the identity on the subalgebra generated by `s`.
  have h_red : H.push _ q n (gt - t) = 0 := by
    erw [map_sub, sub_eq_zero, ← H.map_push, ← hz, ← TestCohomology.map_comp, ← Functor.map_comp,
      ← op_comp]
    congr with b
    exact (g.toAlgHom.restrictScalars R).adjoin_le_equalizer 1 hg b.2
  obtain ⟨y, hy⟩ : ∃ y : M, ((p ^ k : ℕ) : ℤ_[p]) • y = gt - t :=
    hq.exists_smul_eq_of_push_eq_zero _ h_red
  -- apply `L` to `hy`; the scalar `p ^ k` of `ℤ_p` and that of `ℚ_p` both act as `p ^ k • ·`
  have h_eq : L gt - L t = (p : ℚ_[p]) ^ k • L y := by
    rw [← map_sub, ← hy, map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [h_eq]
  exact hk (Submodule.mem_map_of_mem Submodule.mem_top)

end New.Variety

end FiniteCohomology
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.KernelReduction
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.specOver end GRHReadable.New.specOver
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reduction of isogeny kernels: Cartier density, the tangent line and torsion sections

The file studies how kernels of isogenies of abelian schemes in a family `X : New.ThetaFamily D Z τ`
reduce from a valuation subring of `ℂ` to a field. The file records what goodness of the PEL data
gives at the kernel of a map to a field. It also finds the line of tangent vectors on which `𝓞 E`
acts through `x.baseHom`. From this line it gets a function that detects tangent vectors, and from
that function a parameter `t` whose powers are local equations for the torsion sections.

## Main definitions and results

* `New.Variety.cartier`: a function on a finite flat subgroup scheme (or coset) of a commutative
  group scheme that vanishes at all `K`-points is zero, for `K` an algebraically closed field of
  characteristic zero containing the base ring.
* `New.Variety.ker_factors_of_points`: over a valuation ring with fraction field `ℂ`, a closed
  condition that holds for the torsion complex points of the kernel of a finite flat homomorphism
  holds for all points of the kernel.
* `New.Variety.placeTorsion`: the points of `x.groupScheme` with values in a `k`-algebra `C` that
  are killed by the kernel of `x.baseHom`.
* `New.Variety.ker_factors_of_torsionPoint`: the torsion sections are dense in the kernel of an
  isogeny.
* `New.Variety.exists_isLieLine`: the line of tangent vectors on which `𝓞 E` acts through
  `x.baseHom`.
* `New.Variety.exists_isLocalEquation_pow_sectionCount`: at a local point `z` of the special fibre
  killed by a power of `β - b`, the power `t ^ N` of a parameter `t` is a local equation for a
  family of torsion sections, `N` of which pass through the closed point of `z`.
* `New.Variety.exists_param_pow_card_eq_zero`: the resulting parameter at a point killed by
  `ker x.baseHom`, and a nonzero torsion section that reduces to zero.

Notions from other files:
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism x from T to the base of
  X; `x.groupScheme` is the pull-back of the abelian scheme along it.
* `New.ThetaObject.baseHom`: For an object x over Spec R, the ring homomorphism O_E → R induced by x
  and the structure morphism of the base of the family to Spec O_E.
* `New.AddObj`: A commutative group object.
* `New.specOver`: The spectrum of an R-algebra B, as a scheme over Spec R.
* `New.ValuativeArc`: A valuation ring O with fraction field ℂ, with its generic point Spec ℂ → Spec
  O.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness`,
`Lib.Shimura.CongruenceRelation.HeckeNeighbours`, `Lib.Shimura.Deformation.TangentBound` and
`Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

/-!
## Cartier's theorem on density of characteristic zero points

Over a subring `V` of an algebraically closed field `K` of characteristic `0`, the `K`-points of a
finite flat subgroup scheme of a fixed commutative group scheme are schematically dense in it.
-/

/-!
## Goodness of the PEL data at the kernel of a map to a field

`New.Variety.ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker` states what `New.PEL.IsGoodAt`
gives when the ideal is the kernel of a map `ρ` from `𝓞 E` to a field, in the form used by the
deformation arguments. `D.β` is an element with `star D.β = 1 - D.β`, and `D.level` is the level of
the PEL data `D`.
-/

/-!
## Torsion sections, the tangent line and local equations

This section studies how kernels of isogenies of the abelian schemes of a family
`X : New.ThetaFamily D Z τ` reduce. In the statements about torsion sections, `y` is an object over
a valuation subring `V` of `ℂ` with a full structure `e : y.FullLevelStructure`, which gives
sections `e.torsionPoint s` of `y.groupScheme` over `V`. These are injective and `𝓞 E`-linear in
`s : AdelicTorsion E D.Index`, and over `ℂ` every torsion point is one of them. In the statements
about reduction, the object `x` over the field `k` is the pull-back of `y` along `φ : V →+* k`, and
`w` in the docstrings, except that of `torsionReduction_eq_iff`, stands for the ideal
`ker x.baseHom` of `𝓞 E`. The lemmas on tangent vectors allow a local base ring `R` with a map to
`k`.

The idea: the tangent vectors at a point of the kernel of an element `d` of `𝓞 E` that is coprime to
`star β - b` and zero in `k` lie on one line, so a single function detects them. For
`d = (β - b) ^ (M + 1)` this function gives a local equation for the torsion sections through the
point.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.Submodule _root_.CommRingCat _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.TrivSqZeroExt _root_.DualNumber _root_.CategoryTheory.AddMonObj _root_.Module _root_.GRHReadable.New.specOver _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {V : ValuationSubring ℂ} {k : Type} [Field k]
  {φ : V →+* k} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (Spec (CommRingCat.of k))}
  {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
  {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

/-- Vanishing along `G` may be tested on any morphism `a` over `R` given by `G`. -/
lemma vanishesAlong_iff {R B B' : Type} [CommRing R] [CommRing B] [CommRing B']
    {A : Over (Spec (.of R))} [AddObj A] {s : Spec (.of B) ⟶ Spec (.of R)}
    {s' : Spec (.of B') ⟶ Spec (.of R)} {p : Over.mk s ⟶ A} {G : B →+* B'}
    (a : Over.mk s' ⟶ Over.mk s) (ha : a.left = specMap G) :
    VanishesAlong p G ↔ a ≫ p = 0 := by
  simp [VanishesAlong, eq_zero_iff_factors_zero_section, ha]

/-- A local equation for the closure of torsion sections. Let `x` over `k` be the pull-back of `y`
(`ho`), let `β - b ∈ w = ker x.baseHom` be coprime to `star β - b`, and let `z` be a point of
`y.groupScheme` killed by `(β - b) ^ M` over a local `k`-algebra `B` with `k`-point `π`. Some
`t ∈ ker π` makes `t ^ N` a local equation at `z` for the sections of any injective family `c` of
`w`-torsion vectors, `N` the number of them through the closed point of `z`. -/
lemma exists_isLocalEquation_pow_sectionCount (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) {b : ℤ} (hb : x.baseHom (D.β - b) = 0)
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (M : ℕ) {B : Type} [CommRing B]
    [IsLocalRing B] [Algebra k B] (z : (Over.map (specMap φ)).obj (specOver k B) ⟶ y.groupScheme)
    (hz : (D.β - b) ^ M • z = 0) (π : B →ₐ[k] k) :
    ∃ t : B, π t = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index), c.Injective →
      (∀ i : J, c i ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)) →
      IsLocalEquation e c z
        (t ^ sectionCount e c ((Over.map (specMap φ)).map (specOver.map π) ≫ z)) := by
  -- Let `Spec S` be the kernel of `(β - b) ^ (M + 1)` and `o` the closed point of `z` on it. Its
  -- tangent space at `o` is at most a line, so one function `T` detects tangent vectors; `t` is
  -- `o T - T` read on `z`.
  algebraize [φ]
  -- if `β = b` then `star β = b` too, against coprimality
  have h_ne : D.β - b ≠ 0 := by
    intro h_eq
    have h_star : star D.β - b = 0 := by simp [sub_eq_zero.mp h_eq]
    exact not_isCoprime_zero_zero (by rwa [h_eq, h_star] at h_coprime)
  have h_isog : IsIsogeny ((D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) :=
    y.isIsogeny_smul_id (pow_ne_zero (M + 1) h_ne)
  obtain ⟨S, ι, hS_finite, hS_flat, hι_closed, ι_ker, ι_lift⟩ :=
    exists_finite_kernel_ring (f := (D.β - b) ^ (M + 1) • 𝟙 y.groupScheme) inferInstance
  obtain ⟨z', rfl⟩ := ι_lift z (by simp [mul_smul, hz, pow_succ'])
  -- The point `z'` is `Spec` of a ring map `γ` compatible with `φ`, as is every point of `Spec S`.
  obtain ⟨γ, hγ, hz'⟩ : ∃ γ : of S ⟶ of B,
      (∀ a : V, γ.hom (algebraMap V S a) = algebraMap k B (φ a)) ∧ z'.left = Spec.map γ := by
    simpa [Spec.map_surjective.exists, OverMorphism.ext_iff, ← Spec.map_comp, Spec.map_inj,
      CommRingCat.hom_ext_iff, RingHom.ext_iff] using homMk_surjective z'
  -- Now `z` is given by a ring map `γ : S → B`, and `o = π ∘ γ`.
  let o : S →ₐ[V] k := ⟨.comp π γ.hom, by simp [hγ, algebraMap_toAlgebra]⟩
  obtain ⟨T, hT⟩ :=
    exists_detecting_tangent_vectors y ho.baseHom_eq_comp hb h_coprime ι_ker ι_lift o
  let t : B := algebraMap k B (o T) - γ T
  refine ⟨t, by simp [t, o], fun J c c_inj c_mem ↦ ?_⟩
  -- The sections `e.torsionPoint (c i)` lie in `Spec S`; they are the distinct algebra maps `θ i`.
  have h_sections (i : J) :
      ∃ θ : S →ₐ[V] V, Spec.map (ofHom θ) ≫ ι.left = (e.torsionPoint (c i)).left := by
    have h_killed : (D.β - b) ^ (M + 1) • c i = 0 := by
      rw [pow_succ, mul_smul, (mem_torsionBySet_iff _ _).mp (c_mem i) ⟨_, hb⟩, smul_zero]
    exact exists_spec_map_comp_eq_torsionPoint_of_smul_eq_zero e ι_lift h_killed
  choose θ hθ using h_sections
  have θ_inj : θ.Injective := fun i j h_eq ↦
    c_inj (e.injective (by simp [← hθ, h_eq, OverMorphism.ext_iff]))
  -- there are finitely many, as `S` is finite and flat, so free, over the local ring `V`
  have hS_free : Module.Free V S := free_of_flat_of_isLocalRing
  have hJ_finite : Finite J := .of_injective θ θ_inj
  have h_count : sectionCount e c ((Over.map (specMap φ)).map (specOver.map π) ≫ z' ≫ ι) =
      Nat.card {i : J // ∀ a : S, φ (θ i a) = o a} := by
    -- `Spec.map_comp` is left out: with `← Spec.map_comp_assoc` it loops.
    simp [sectionCount, o, ← hθ, hz', specOver.map, OverMorphism.ext_iff, ← Spec.map_comp_assoc,
      cancel_mono, Spec.map_inj, CommRingCat.hom_ext_iff, RingHom.ext_iff, -Spec.map_comp]
  rw [h_count]
  have hπ_local : IsLocalHom (π : B →+* k) :=
    .of_surjective π fun r : k ↦ ⟨algebraMap k B r, π.commutes r⟩
  have γ_unit (a : S) (ha : o a ≠ 0) : IsUnit (γ.hom a) := hπ_local.map_nonunit (γ a) ha.isUnit
  have γ_t (i : J) (hi : ∀ a : S, φ (θ i a) = o a) : γ.hom (algebraMap V S (θ i T) - T) = t := by
    simp [t, hγ, hi]
  constructor
  · -- `map_eq_zero`: some `F` vanishes at all `θ i` and divides `t ^ N` on `z`; by density of
    -- the torsion sections in `ker ψ`, `G` kills it.
    intro A hA ψ hψ υ u hu h_sec B' hB' G h_van
    obtain ⟨F, hF_zero, hF_dvd⟩ :=
      exists_dvd_pow_card_of_sections θ γ_unit fun i hi ↦ (γ_t i hi).dvd
    have hF_kill : G (γ.hom F) = 0 :=
      map_eq_zero_of_vanishesAlong_of_sections e hθ ψ h_sec hz' hu h_van hF_zero
    exact zero_dvd_iff.mp (hF_kill.symm.dvd.trans (map_dvd G hF_dvd))
  · -- `vanishesAlong`: the equations of `ker ψ` are multiples of `t ^ N` on `z`.
    intro A hA ψ hψ h_ker B' hB' G h_pow
    exact vanishesAlong_of_map_pow_card_eq_zero e hθ θ_inj hT hz' γ_unit γ_t ψ h_ker h_pow

open _root_.Pointwise in
/-- Let `x` over `k` be the reduction of `y` (`ho`) and `w = ker x.baseHom` good for `D` (`hw`).
Some nonzero `w`-torsion vector `s` has section `e.torsionPoint s` equal to `0` read over `k` via
`φ`; some additive map `ν` from `w`-torsion vectors to `w`-torsion `k`-points of `x` is such that,
for a `w`-torsion point `z` over a local `k`-algebra `B` with `k`-point `π`, some `t ∈ ker π` has
`t ^ N = 0`, `N` the size of the fibre of `ν` over the closed point `placeTorsionMap π z` of `z`; if
that point is `0`, `z` vanishes along every algebra map that kills `t`. -/
lemma exists_param_pow_card_eq_zero (hw : D.IsGoodAt (ker x.baseHom))
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ho : x.IsPullbackAlong (specMap φ) y) :
    let T : Submodule (𝓞 E) (AdelicTorsion E D.Index) :=
      torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (ker x.baseHom)
    ∃ ν : T →+ placeTorsion x k,
      (∃ s ∈ T, s ≠ 0 ∧
        toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s = 0) ∧
      ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
        (π : B →ₐ[k] k), ∃ t : B,
        π t = 0 ∧
        t ^ Nat.card {s : T // ν s = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0) := by
  -- `ν` is reduction of torsion sections. The claims on the parameter `u` are those of
  -- `exists_isLocalEquation_pow_sectionCount` with `M = 1`; applied to the tangent vector `L 1`,
  -- they give the section that reduces to `0`. Goodness of `w = ker x.baseHom` gives `c ≠ 0` in
  -- `w`, `t ≡ 1` modulo `w` with `t w ⊆ (c)`, and `b` with `β - b ∈ w`.
  intro T
  obtain ⟨-, ⟨-, c, hc, hc₀, t, ht, h_dvd⟩, b, hb, h_coprime, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  have h_isog : IsIsogeny (c • 𝟙 y.groupScheme) := y.isIsogeny_smul_id hc₀
  have hq : IsGroupBaseChange (specMap φ) ho.schemeMap := ho.isGroupBaseChange
  let ν : T →+ placeTorsion x k := torsionReduction e ho
  have ν_eq (s : T) (w : placeTorsion x k) : ν s = w ↔
      toUnit ((Over.map (specMap φ)).obj (specOver k k)) ≫ e.torsionPoint s = hq.pointEquiv w.val :=
    torsionReduction_eq_iff e ho s w
  -- The claim on points over every `B`, proved second below, implies the first claim: a nonzero
  -- section that reduces to `0`.
  refine ⟨ν, (and_iff_right_of_imp fun h_main ↦ ?_).mpr ?_⟩
  · -- If only the section `0` reduced to `0`, then `u = u ^ 1 = 0` for `z = L 1`, so `L 1 = 0`.
    obtain ⟨L, hL⟩ := exists_isLieLine x rfl hb
    let z : placeTorsion x k[ε] := ⟨L 1, by simp +contextual [hL.smul_apply]⟩
    obtain ⟨u, -, h_pow, h_zero⟩ := h_main k[ε] z (fstHom k k k)
    by_contra h_none
    have h_card : Nat.card {s // ν s = 0} = 1 :=
      Nat.card_eq_one_iff_exists.mpr
        ⟨⟨0, map_zero ν⟩, by simpa [ν_eq, not_imp_not] using h_none⟩
    have h_fst : placeTorsionMap (fstHom k k k) z = 0 := Subtype.ext (hL.fstHom_comp 1)
    rw [h_fst, h_card, pow_one] at h_pow
    have h_L : L 1 = 0 := by
      simpa [placeTorsionMap, z] using h_zero h_fst k[ε] (.id k k[ε]) h_pow
    exact hL.apply_one_ne_zero h_L
  · rintro B hB_ring hB_local hB_alg ⟨z, hz⟩ π
    replace hz : ∀ a : 𝓞 E, x.baseHom a = 0 → a • z = 0 := by simpa using hz
    have hz_ker : (D.β - b) ^ 1 • hq.pointEquiv z = 0 := by simp [← map_smul, hz _ hb]
    obtain ⟨u, hu, h_ker⟩ := exists_isLocalEquation_pow_sectionCount e ho hb h_coprime 1
      (hq.pointEquiv z) hz_ker π
    refine ⟨u, hu, ?_, ?_⟩
    · -- `map_eq_zero` for `ψ = c`, the family of all `w`-torsion vectors, and `υ = t`: as
      -- `c ∣ t * a` for `a ∈ w`, multiplying by `t` carries `c`-torsion into `w`-torsion; it fixes
      -- `z` because `t - 1 ∈ w`.
      have h_fix : t • hq.pointEquiv z = hq.pointEquiv z := by
        simpa [sub_smul, ← map_smul, sub_eq_zero] using hz _ ht
      have h_van : VanishesAlong (hq.pointEquiv z ≫ (c • 𝟙 y.groupScheme)) (.id B) :=
        (vanishesAlong_iff (𝟙 _) (by simp [specMap])).mpr (by simp [← map_smul, hz c hc])
      have h_zero : RingHom.id B (u ^ sectionCount e (Subtype.val : T → AdelicTorsion E D.Index)
          ((Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z)) = 0 :=
        (h_ker (J := T) Subtype.val Subtype.val_injective Subtype.prop).map_eq_zero
          (c • 𝟙 y.groupScheme) h_fix
          (fun s hs ↦ ⟨⟨t • s, smul_mem_torsionBySet_of_comp_smul_eq_zero e h_dvd hs⟩, rfl⟩) h_van
      have h_point : hq.pointEquiv (specOver.map π ≫ z) =
          (Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z := by
        simp [hq.pointEquiv_apply]
      simpa [sectionCount, ν_eq, placeTorsionMap, h_point] using h_zero
    · -- `vanishesAlong` for `ψ = 𝟙` and the single section `0`, which passes through the closed
      -- point of `z`.
      intro h_pt C hC_ring hC_alg G hG
      replace h_pt : specOver.map π ≫ z = 0 := congrArg Subtype.val h_pt
      have h_count : G ((u ^ sectionCount e (fun _ : Unit ↦ 0)
          ((Over.map (specMap φ)).map (specOver.map π) ≫ hq.pointEquiv z))) = 0 := by
        simp [sectionCount, ← hq.linear.map_zero, IsGroupBaseChange.pointEquiv, ← h_pt, hG]
      have h_van : VanishesAlong (hq.pointEquiv z ≫ 𝟙 y.groupScheme) (G : B →+* C) :=
        (h_ker (fun _ : Unit ↦ 0) (Function.injective_of_subsingleton _)
          fun _ ↦ zero_mem _).vanishesAlong (𝟙 _) (by simp) h_count
      rw [vanishesAlong_iff ((Over.map (specMap φ)).map (specOver.map G)) rfl] at h_van
      exact Subtype.ext (hq.pointEquiv.map_eq_zero_iff.mp h_van)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Deformation.TangentCount
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.specOver end GRHReadable.New.specOver
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Counting w-torsion points bounds a space of natural semilinear functions by n − 1

`x` is a `k`-point of a family of abelian schemes with `𝓞 E`-action (`New.ThetaObject`).
`x.groupScheme` is its abelian variety, `x.baseHom : 𝓞 E → k` is the structure map and `w` its
kernel. A morphism `specOver k C ⟶ x.groupScheme` is a `C`-point, and `placeTorsion x C` is the
`𝓞 E`-module of the `C`-points killed by `w`; `placeTorsionMap ψ` carries such points along
`ψ : C → C'`, composing with `specOver.map ψ`. The main result is
`New.Variety.finrank_le_of_placeTorsion`; there `n = Fintype.card D.Index`.

## Relation to the literature

Known; see `Lib.Shimura.Deformation.TangentBound` for sources.
-/

namespace New.Variety

open _root_.Algebra _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AlgebraicGeometry _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fintype _root_.IsAlgClosed _root_.LinearMap _root_.minpoly _root_.GRHReadable.New.specOver _root_.Module _root_.Submodule _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.TrivSqZeroExt _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Module.Quotient _root_.Submodule.Quotient _root_.Ideal.Quotient _root_.FiniteField _root_.IsLocalRing _root_.Module.IsLocalRing _root_.CategoryTheory.CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

/-- Let `x` over `k` be the reduction, at a good place `w = ker x.baseHom` (which gives some `p ≠ 0`
in `w` and a tangent line at `0` on which `𝓞 E` acts through `x.baseHom`), of an object `y` over a
valuation subring of `ℂ` with a full structure. Let `f` attach to each `l ∈ W` a function
`y ↦ f C y l` from the `w`-torsion points over a local `k`-algebra `C` to `C`, semilinear in `y`
along `x.baseHom` and linear in `l`, such that (a) `f` is natural in `C`; (b) `f` vanishes on the
points over `k[ε]` that reduce to `0`; (c) only `l = 0` gives zero on all finite local `C`. Then
`dim W ≤ n - 1`, where `n = Fintype.card D.Index` is the number of indices of the PEL datum `D`. -/
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (RingHom.ker x.baseHom)) {V : ValuationSubring ℂ}
    {φ : V →+* k} {y : ThetaObject Y (Spec (CommRingCat.of V))}
    (hy : x.IsPullbackAlong (specMap φ) y) (h_full : y.FullLevelStructure) {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by
  -- The local ring `B` of `placeTorsion x` at the origin is `k[τ]` with `τ` nilpotent. The lowest
  -- term of `f B u l`, if any, has degree a power `q ^ j` of the norm `q` of `w = ker x.baseHom`,
  -- with `0 < j < n - dim (placeTorsion x k)`, where `n = card D.Index`. These coefficients and the
  -- values on `k`-points determine `l`, which bounds the dimension of `W`.
  obtain ⟨-, ⟨h_ker, p, hp, hp₀, -⟩, _, hβ, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  -- `ν` reduces `w`-torsion sections to `k`-points. For a `w`-torsion point over a local `B` with a
  -- `k`-point, `h_card` gives a local parameter `τ` whose nilpotency is bounded by a fibre of `ν`.
  obtain ⟨ν, -, h_card⟩ := exists_param_pow_card_eq_zero hw h_full hy
  -- `L` is a line of tangent vectors at `0` on which `𝓞 E` acts through `x.baseHom`.
  obtain ⟨L, hL_ne, hL_fst, hL_smul, hL_map, -⟩ := exists_isLieLine x rfl hβ
  obtain ⟨h_finite, -⟩ := exists_local_universal_point hp hp₀
  obtain ⟨B, _, _, _, u, s, τ, hT⟩ :=
    exists_isLocalParameter hp hp₀ hL_ne hL_fst hL_smul hL_map ν h_card
  -- For `τ ^ i ≠ 0` the functional `γ i` reads the coefficient of `τ ^ i` in a multiple of `τ ^ i`.
  have h_coeff (i : ℕ) (hi : τ ^ i ≠ 0) : ∃ γ : Dual k B, ∀ b : B, γ (τ ^ i * b) = (s b).fst :=
    exists_dual_mul_eq ((fstHom k k k).comp s) hi
  choose! γ hγ using h_coeff
  -- `F` is the residue field at `w`, with `q` elements.
  let F : Type := NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom
  have h_max : (ker x.baseHom).IsMaximal := (ker_isPrime x.baseHom).isMaximal h_ker
  let F_field : Field F := Quotient.field _
  algebraize [x.baseHom.kerLift]
  set q : ℕ := Nat.card F
  -- The `q ^ n` torsion sections map onto the `k`-points, so `q ^ (n - dim)` pass through `0`.
  have hν : Function.Surjective ν := by
    intro z
    -- `h_card` gives `t ^ N = 0` in `k`, so `N ≠ 0`: the fibre of `ν` over `z` is not empty.
    obtain ⟨t, -, ht, -⟩ := h_card k z (AlgHom.id k k)
    obtain ⟨-, h_card_ne⟩ := pow_eq_zero_iff'.mp ht
    obtain ⟨h_nonempty, -⟩ := Nat.card_ne_zero.mp h_card_ne
    simpa [placeTorsionMap] using h_nonempty
  have h_count : q ^ card D.Index = Nat.card ν.ker * q ^ finrank F (placeTorsion x k) := by
    have h_index : ν.ker.index = Nat.card (placeTorsion x k) := by
      rw [AddSubgroup.index_ker, ν.range_eq_top.mpr hν, AddSubgroup.card_top]
    rw [← natCard_eq_pow_finrank, ← h_index, ν.ker.card_mul_index]
    exact (card_torsionBySet_adelicTorsion h_ker).symm
  have h_lt {i : ℕ} (hi : τ ^ q ^ i ≠ 0) : i < card D.Index - finrank F (placeTorsion x k) := by
    have h_lt_card : q ^ i < Nat.card ν.ker := by
      simpa using (fun h_le ↦ pow_eq_zero_of_le h_le hT.pow_eq_zero).mt hi
    rw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (Finite.one_lt_card (α := F)), pow_add, h_count]
    exact Nat.mul_lt_mul_of_pos_right h_lt_card (pow_pos Nat.card_pos _)
  have h_pos : 0 < card D.Index - finrank F (placeTorsion x k) :=
    h_lt fun h_zero ↦ hT.snd_ne_zero (by rw [pow_zero, pow_one] at h_zero; simp [h_zero])
  -- `Φ l` lists the values of `l` on `k`-points and the coefficients of the `τ ^ q ^ j`, `j > 0`.
  let Φ : W →ₗ[k] (placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k) :=
    -- the `F`-linear map `z ↦ f k z`; semilinearity along `x.baseHom` is linearity over `F`
    (⟨(f k).toAddHom, Quot.ind fun a z ↦ (f k).map_smul' a z⟩ :
      placeTorsion x k →ₗ[F] W →ₗ[k] k).flip.prod
      (.pi fun j : Set.Ioi (Fin.mk 0 h_pos) ↦ γ (q ^ (j.val : ℕ)) ∘ₗ f B u)
  -- The target has dimension `d + (n - d - 1)`, with `d` the dimension of `placeTorsion x k`.
  have h_dim : finrank k ((placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k)) ≤
      card D.Index - 1 := calc
    _ = finrank F (placeTorsion x k) + (card D.Index - finrank F (placeTorsion x k) - 1) := by
      simp [finrank_linearMap]
    _ ≤ _ := by omega
  refine (Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_)).trans
    h_dim
  -- `Φ l = 0`: `l` gives `0` at every `k`-point, and the coefficients of the `τ ^ q ^ j` vanish.
  have h_const (y : placeTorsion x k) : f k y l = 0 := LinearMap.congr_fun (congrArg Prod.fst hl) y
  exact eq_zero_of_isLocalParameter h_ker hL_fst hL_smul hT hγ f hf hf_tangent h_sep h_const
    fun j hj hi ↦ congrFun (congrArg Prod.snd hl) ⟨⟨j, h_lt hi⟩, hj⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Deformation.TangentBound
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.IsGroupBaseChange end GRHReadable.New.IsGroupBaseChange
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Drinfeld lifting over k[ε] and a bound on the tangent space of the moduli scheme

In the first two sections, `x` and `x'` are first-order deformations over `k[ε]` of one object `x₀`
over a field `k`, in a family `New.ThetaFamily` of abelian schemes. In the third section, `x` is a
first-order deformation of `x₀` over `k ⊕ M*`. `New.Variety.sqZeroReduction k k` is
`Spec k ⟶ Spec k[ε]`, and `New.ThetaObject.IsPullbackAlong b x₀ x` exhibits `x₀` as the pull-back of
`x` along `b`. In the second section, `k` is algebraically closed of prime characteristic. There,
`f : x.groupScheme ⟶ x'.groupScheme` is a homomorphism that reduces to multiplication by `a` on
`x₀.groupScheme`. If `a ≠ 0`, a homomorphism `F` that reduces to `c * a` and kills the kernel of `f`
yields a homomorphism out of `x'.groupScheme` that reduces to `c`. These tools give the tangent
bound for deformations without constant directions.

## Main definitions and results

* `New.Variety.AgreeModEps`: points of `x.groupScheme` and `x'.groupScheme` with the same reduction
  modulo `ε`. The points that agree with `0` are those that vanish modulo `ε`.
  `New.Variety.AgreeModEps.ringChar_smul_and_smul_eq_zero` gives elements that kill them.
* `New.Variety.drinfeld_lift`: if `c` kills the points of `x'.groupScheme` that vanish modulo `ε`,
  then multiplication by `c` on `x₀.groupScheme` lifts to a homomorphism
  `x.groupScheme ⟶ x'.groupScheme`.
* `New.Variety.isLinear_and_pairing_eq_of_reduction`: such an `f` is linear, and `a` kills its
  kernel modulo `ε`. The lemma also describes its effect on the pairing.
* `New.Variety.finrank_tangent_le_card_index_sub_one`: under the hypotheses stated in its docstring,
  if a first-order deformation `x` over `k ⊕ M*` of `x₀` has no constant direction in `M`, then
  `finrank k M ≤ Fintype.card D.Index - 1`.

Notions from other files:
* `New.ThetaObject`: An object of the family X over a scheme T: a morphism from T to the base of X.
* `New.ThetaObject.groupScheme`: The group scheme with O_E-action of an object x over S: the
  pull-back of the abelian scheme of the family along x : S → base.
* `New.Pic.pairing`: For c in Pic A and T-points x, y of A, the class ⟨x,
  y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c in Pic T (`New.Pic.atPoint` is x ↦ x^*c).
* `New.IsGroupBaseChange.pointEquiv`: For an O-compatible base change p : A' → A and an S'-scheme T,
  the O-linear bijection x ↦ p∘x from T-points of A' over S' to T-points of A over S.

## Relation to the literature

Known result: Deformations of the PEL object have at most n - 1 parameters, where n is the size of
the index set `D.Index`. Only the upper bound for first-order deformations is proved here, at every
good place, working on the finite group scheme of w-torsion with Drinfeld's lifting lemma and
without p-divisible groups or crystals. Source: N. Katz, Serre–Tate local moduli, LNM 868 (1981), §1
(Drinfeld's lemma); J. Lubin, J. Tate, Formal moduli for one-parameter formal Lie groups, Bull. SMF
94 (1966); M. Harris, R. Taylor, The Geometry and Cohomology of Some Simple Shimura Varieties
(2001), III.4.1.
-/

noncomputable section

namespace New.Variety

/-! ## Drinfeld's lifting lemma for homomorphisms of deformations over k[ε] -/

/-! ## Homomorphisms of deformations that reduce to multiplication by `a` -/

section LiftedIsogenies

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Over _root_.AlgebraicGeometry _root_.NumberField _root_.CategoryTheory.Category _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.AlgebraicGeometry.Spec _root_.DualNumber _root_.GRHReadable.New.IsGroupBaseChange _root_.Algebra _root_.CategoryTheory.Algebra _root_.CategoryTheory.MorphismProperty _root_.IsArtinianRing _root_.AlgebraicGeometry.IsClosedImmersion

variable {E k : Type} [Field E] [CMBase E]
  {D : PEL E} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {Y : ThetaFamily D Z σ}
  {x₀ : ThetaObject Y (Spec (CommRingCat.of k))}
  {x x' : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
  {hq : IsPullbackAlong (sqZeroReduction k k) x₀ x}
  {hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x'}
  (f : x.groupScheme ⟶ x'.groupScheme) [IsAdditive f] {a : 𝓞 E}
  (hf : hq.schemeMap ≫ f = a • hq'.schemeMap) [Fact (ringChar k).Prime]

include hf

/-- Let `f : x.groupScheme ⟶ x'.groupScheme` and `F : x.groupScheme ⟶ x₁.groupScheme` be
homomorphisms of deformations of `x₀.groupScheme` over `k[ε]` (`k` algebraically closed of prime
characteristic) that reduce to multiplication by `a ≠ 0` (`hf`) and by `c a`. If `F` kills every
point `y` over a finite local noetherian `k[ε]`-algebra with `f y = 0` and `a² y = 0`, then some
homomorphism `x'.groupScheme ⟶ x₁.groupScheme` reduces to multiplication by `c`. -/
lemma exists_isAdditive_schemeMap_comp_eq_smul (ha : a ≠ 0)
    {x₁ : ThetaObject Y (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    (hq₁ : IsPullbackAlong (sqZeroReduction k k) x₀ x₁) (F : x.groupScheme ⟶ x₁.groupScheme)
    [IsAdditive F] (c : 𝓞 E) (hF : hq.schemeMap ≫ F = (c * a) • hq₁.schemeMap)
    (h_ker :
      ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra k[ε] S] [Module.Finite k[ε] S]
          [IsNoetherianRing S] (y : specOver (TrivSqZeroExt k k) S ⟶ x.groupScheme),
        y ≫ f = 0 → a • a • y = 0 →
        y ≫ F = 0) :
    ∃ μ : x'.groupScheme ⟶ x₁.groupScheme,
      IsAdditive μ ∧ hq'.schemeMap ≫ μ = c • hq₁.schemeMap := by
  -- `f` is an isogeny whose kernel is killed by `a ^ 2`, so `F` factors as `f ≫ μ`; then `μ`
  -- reduces to `c` because `f` reduces to `a`.
  obtain ⟨h_lin, h_ker_agree, -⟩ := isLinear_and_pairing_eq_of_reduction f hf
  have h_artinian : IsArtinianRing k[ε] := of_finite k k[ε]
  have h_isog_a : IsIsogeny (a • 𝟙 x₀.groupScheme) := x₀.isIsogeny_smul_id ha
  -- The reductions do not change the underlying spaces, so `f` is quasi-finite and onto as `a` is.
  have h_surj : Surjective hq.schemeMap.left :=
    of_isPullback hq.isGroupBaseChange.isPullback.flip isSqZeroExt_fstHom.surjective_specMap
  have h_surj' : Surjective hq'.schemeMap.left :=
    of_isPullback hq'.isGroupBaseChange.isPullback.flip isSqZeroExt_fstHom.surjective_specMap
  have h_closed' : IsClosedImmersion hq'.schemeMap.left :=
    of_isPullback hq'.isGroupBaseChange.isPullback.flip
      (spec_of_surjective _ isSqZeroExt_fstHom.coe_surjective)
  -- Multiplication by `a` commutes with the inclusion of the reduction.
  have h_sq : (a • 𝟙 x₀.groupScheme).left ≫ hq'.schemeMap.left = hq.schemeMap.left ≫ f.left := by
    simpa [← hf] using
      congr_arg CommaMorphism.left (hq'.isGroupBaseChange.linear.map_smul a (𝟙 x₀.groupScheme))
  have h_quasi : LocallyQuasiFinite f.left := by
    refine .of_finite_preimage_singleton _ fun z ↦ ?_
    have h_fin := ((a • 𝟙 x₀.groupScheme).left ≫ hq'.schemeMap.left).finite_preimage_singleton z
    rw [h_sq] at h_fin
    exact .of_preimage h_fin h_surj.surj
  have h_surj_comp : Surjective (hq.schemeMap.left ≫ f.left) := by
    rw [← h_sq]
    infer_instance
  have h_isog : IsIsogeny f := isIsogeny_of_locallyQuasiFinite f h_quasi
    (.of_comp hq.schemeMap.left _)
  -- The kernel of `f` is killed by `a ^ 2`.
  have h_kill {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme)
      (hy : y ≫ f = 0) : a • a • y = 0 := by
    -- The kernel of `f` is `Spec S`. On it, multiplication by `a` is a ring map `γ`, the zero
    -- section is `o`, and `γ ≡ o` modulo `ε` by `h_ker_agree`.
    obtain ⟨S, ι, -, -, hι_closed, hι, h_univ⟩ := exists_finite_kernel_ring h_isog.toIsFinite
    obtain ⟨z, rfl⟩ := h_univ y hy
    obtain ⟨γ, hγ⟩ : ∃ γ : S →ₐ[k[ε]] S, specOver.map γ ≫ ι = a • ι :=
      specOver.map_bijective.surjective.exists.mp (h_univ (a • ι) (by simp [hι]))
    obtain ⟨o, ho⟩ : ∃ o : S →ₐ[k[ε]] k[ε], specOver.map o ≫ ι = 0 :=
      specOver.map_bijective.surjective.exists.mp (h_univ 0 (by simp))
    -- `ψ` is the quotient map of `S` modulo `ε`, and `u` the closed immersion it defines.
    obtain ⟨B, ψ, b, hψ, -, hψ_ker, -⟩ := exists_isReductionModEps (specOver k[ε] S).hom
    let u : (map (sqZeroReduction k k)).obj (mk b) ⟶ specOver _ S := homMk _ hψ
    have hu : u ≫ specOver.map γ = u ≫ specOver.map (.comp (ofId ..) o) :=
      (mono_of_mono_left ι).right_cancellation _ _ <| by
        -- `map_smul` is left out: with it `simp` moves `a` out of `pointEquiv`, off the goal.
        simpa [← specOver.map_comp_assoc, -map_smul, hγ, ho] using h_ker_agree ι hι _ _ u
    have h_split (s : S) :
        ∃ d : S, γ s = preimage (specOver k[ε] S).hom ε * d + ofId _ S (o s) := by
      have h_eq : preimage (u ≫ specOver.map γ).left s =
          preimage (u ≫ specOver.map ((ofId _ S).comp o)).left s := by rw [hu]
      have h_dvd : preimage (specOver k[ε] S).hom ε ∣ γ s - ofId _ S (o s) :=
        (hψ_ker _).mp (by simpa [specOver.map, u, sub_eq_zero] using h_eq)
      exact Exists.imp (fun _ ↦ eq_add_of_sub_eq) h_dvd
    choose d hd using h_split
    -- With `γ s = ε * d s + o s` and `ε * ε = 0`, both sides below are `ε * o (d s) + o s`.
    -- On points: applying `a` twice factors through the zero section, so `a • a • ι = 0`.
    have hγγ : γ.comp γ = .comp (.comp (ofId ..) o) γ := by
      ext s
      simp [hd s, hd (d s), ← smul_def, smul_smul]
    have h_comp : z ≫ specOver.map (γ.comp γ) ≫ ι =
        z ≫ specOver.map (((ofId _ S).comp o).comp γ) ≫ ι := by rw [hγγ]
    simpa [← specOver.map_comp_assoc, hγ, ho] using h_comp
  -- Hence `F` kills the kernel of the isogeny `f`, and `F = f ≫ μ`.
  obtain ⟨μ, hμ_add, hμ⟩ := exists_isAdditive_comp_eq_of_isIsogeny f F
    fun S _ _ _ _ _ y hy ↦ h_ker S y hy (h_kill y hy)
  refine ⟨μ, hμ_add, ?_⟩
  -- Modulo `ε` this is the claim multiplied by `a`; cancel the isogeny `a` of `x₀.groupScheme`.
  have h_epi : Epi (a • 𝟙 x₀.groupScheme) := epi_of_epi_left _
  simp [← cancel_epi ((map (sqZeroReduction k k)).map (a • 𝟙 x₀.groupScheme)), ← assoc,
    (IsPullbackAlong.isGroupBaseChange _).linear.map_smul, smul_smul, ← hF, ← hμ, hf]

end LiftedIsogenies

end New.Variety

/-!
## The tangent bound for deformations with no constant direction

An object `x` has the abelian scheme `x.groupScheme` and the ring map `x.baseHom` from `𝓞 E`.

Idea: lift the `𝔭`-torsion points of `x₀.groupScheme` (`𝔭 = ker x₀.baseHom`) with values in a local
`k`-algebra `C` to points of `x.groupScheme` over `C ⊕ Hom(M, C)`, multiply by an element of `𝔭` and
take logarithms. These maps bound the dimension, and a direction that they all kill is constant.
-/

namespace New.Variety.TangentBound

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.IsGroupBaseChange _root_.CommRingCat _root_.DualNumber _root_.Module _root_.Dual _root_.Module.Dual _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra _root_.CategoryTheory.Algebra

variable {E k M : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z : Scheme}
  {σ : Z ⟶ Spec (of (NumberField.RingOfIntegers E))} [AddCommGroup M] [Module k M]
  {X : ThetaFamily D Z σ} {x₀ : ThetaObject X (Spec (of k))}
  {x : ThetaObject X (Spec (of (TrivSqZeroExt k (M →ₗ[k] k))))}
  (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k] k)) x₀ x) ⦃C : Type⦄ {C' : Type _} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

/-! ### The rings `C ⊕ Hom(M, C)` and lifts of points -/

/-- The reduction `Spec C ⟶ Spec (C ⊕ Hom(M, C))` induced by the first projection, as a morphism
over `Spec (k ⊕ M*)`. -/
def toSqZeroSpec (C : Type) [CommRing C] [Algebra k C] :
    Over.map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶
      Over.mk (specMap (sqZeroMap (ofId k C))) :=
  homMk (sqZeroReduction C (M →ₗ[k] C)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

/-- Every point `y` of `x₀.groupScheme` with values in a local `k`-algebra `C` lifts to a point `Z`
of `x.groupScheme` with values in `C ⊕ Hom(M, C)`: the reduction of `Z` is `y`, seen in
`x.groupScheme` through `hp.isGroupBaseChange.pointEquiv`. -/
lemma exists_point_lift [IsLocalRing C] (y : specOver k C ⟶ x₀.groupScheme) :
    ∃ Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme,
      toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y := by
  -- In a chart around the image of the closed point, lift the point along the square-zero
  -- extension, keeping its coordinates.
  let y' : Over.map (sqZeroReduction k (M →ₗ[k] k)) (specOver k C) ⟶ x.groupScheme :=
    hp.isGroupBaseChange.pointEquiv y
  obtain ⟨V, z, h_mem, h_chart⟩ :=
    exists_isEtaleChart (y'.left (IsLocalRing.closedPoint C)) x.smoothOfRelativeDimension
  obtain ⟨Z, ⟨hZ_red, -⟩, -⟩ := h_chart (t := specMap (sqZeroMap (ofId k C))) y'.left (inl ∘ _)
    (landsIn_iff_mem.2 h_mem) ((Over.w y').trans (toSqZeroSpec C).w.symm) rfl
  exact ⟨Z, ext hZ_red⟩

/-- For a k-algebra map φ: C → C', the induced morphism Spec(C' ⊕ Hom_k(M,C')) → Spec(C ⊕
Hom_k(M,C)) over Spec(k ⊕ M*), M* the dual of M. -/
def sqZeroSpecMap :
    Over.mk (specMap (sqZeroMap (ofId k C'))) ⟶ Over.mk (specMap (sqZeroMap (M := M) (ofId k C))) :=
  homMk (specMap (sqZeroMap φ)) <| by
    simp [← map_comp, ↓map_inj]
    cat_disch

/-- Lifts are natural in the algebra: if `Z` lifts the `C`-point `y`, then the image of `Z` along
`φ : C → C'` lifts the image of `y`. -/
lemma sqZeroSpecMap_point_lift {y : specOver k C ⟶ x₀.groupScheme}
    {Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme}
    (hZ : toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y) :
    toSqZeroSpec C' ≫ sqZeroSpecMap φ ≫ Z =
      hp.isGroupBaseChange.pointEquiv (specOver.map φ ≫ y) := by
  simp [pointEquiv_apply] at *
  ext
  simp [← hZ, toSqZeroSpec, sqZeroSpecMap, specOver.map, ← map_comp_assoc, ← ofHom_comp]
  -- on rings, `sqZeroMap φ` followed by the reduction `fstHom` is the reduction followed by `φ`
  congr 2
  aesop

/-- A point of `x.groupScheme` with values in `C ⊕ Hom(M, C)` whose reduction to `C` is zero is
infinitesimal for the first projection. -/
lemma isInfinitesimal_of_comp_eq_zero
    (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme) :
    toSqZeroSpec C ≫ Z = 0 → IsInfinitesimal (ofHom (fstHom C C (M →ₗ[k] C)).toRingHom) Z := by
  -- without `↓` this `simp` leaves a goal that `tauto` does not close
  simp [IsInfinitesimal, ↓eq_zero_iff_factors_zero_section]
  tauto

/-! ### The bound -/

open scoped _root_.Pointwise in
open _root_.NumberField in
/-- The data that the proof of the tangent bound fixes before its last step, for the lift `x` of
`x₀` given by `hp`, with `𝔭 = ker x₀.baseHom`: the elements `generator`, `localizer`, `residueInt`
with their conditions modulo `𝔭`, the `logarithm` of `New.ThetaObject.exists_tangent_log` (on points
`z` with `IsInfinitesimal ψ z`: `z` restricts to `0` over `Spec C'`, for `ψ : C ⟶ C'` onto with
square-zero kernel) with its properties, lifts `liftPoint y` of points of `x₀.groupScheme`
(`exists_point_lift`), and the fact that `logarithm (generator • Z)` does not depend on the lift `Z`
of a `𝔭`-torsion point. -/
structure TangentBoundData where
  /-- An element of `𝔭` that generates it locally. -/
  generator : 𝓞 E
  /-- `generator` lies in `𝔭`. -/
  map_generator : x₀.baseHom generator = 0
  /-- `generator` is not zero. -/
  generator_ne_zero : generator ≠ 0
  /-- An element congruent to `1` modulo `𝔭` that multiplies `𝔭` into `(generator)`. -/
  localizer : 𝓞 E
  /-- `localizer ≡ 1` modulo `𝔭`. -/
  sub_one_mem : localizer - 1 ∈ ker x₀.baseHom
  /-- `localizer • 𝔭 ⊆ (generator)`. -/
  smul_ker_le_span : localizer • ker x₀.baseHom ≤ Ideal.span {generator}
  /-- An integer congruent to `D.β` modulo `𝔭`. -/
  residueInt : ℤ
  /-- `D.β - residueInt` lies in `𝔭`. -/
  map_β_sub_int : x₀.baseHom (D.β - residueInt) = 0
  /-- `D.β - residueInt` and `star D.β - residueInt` are coprime. -/
  isCoprime : IsCoprime (D.β - residueInt) (star D.β - residueInt)
  /-- The level condition: `(𝔑) + 𝔭 (p, star D.β - residueInt) = 𝓞 E`, `p` the characteristic
  of `k`. -/
  level_eq_top : Ideal.span {D.level} ⊔
    ker x₀.baseHom * Ideal.span {↑(ringChar k), star D.β - residueInt} = ⊤
  /-- The logarithm of a point of `x.groupScheme` with values in `C`. -/
  logarithm : ∀ ⦃C : CommRingCat⦄ ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄,
    (Over.mk s ⟶ x.groupScheme) → C
  /-- On infinitesimal points, `a • z` has logarithm `x₀.baseHom a` times that of `z`. -/
  logarithm_smul : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ a : 𝓞 E, logarithm (a • z) = preimage s (inl (x₀.baseHom a)) * logarithm z
  /-- An infinitesimal point with logarithm `0` is killed by `star D.β - residueInt`. -/
  smul_eq_zero_of_logarithm : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    logarithm z = 0 → (star D.β - residueInt) • z = 0
  /-- The logarithm of an infinitesimal point lies in the kernel of `ψ`. -/
  map_logarithm_eq_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z → ψ (logarithm z) = 0
  /-- On infinitesimal points, the logarithm is natural in the ring of values. -/
  logarithm_comp : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [IsSqZeroExt ψ]
      ⦃s : Spec C ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄ ⦃z : Over.mk s ⟶ x.groupScheme⦄,
      IsInfinitesimal ψ z →
    ∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃s₁ : Spec C₁ ⟶ Spec (of (TrivSqZeroExt k (M →ₗ[k] k)))⦄
      (a : Over.mk s₁ ⟶ Over.mk s),
      a.left = Spec.map χ → logarithm (a ≫ z) = χ (logarithm z)
  /-- A lift of a point `y` of `x₀.groupScheme` to `x.groupScheme` over `C ⊕ Hom(M, C)`. -/
  liftPoint : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C],
    (specOver k C ⟶ x₀.groupScheme) →
      (Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme)
  /-- `liftPoint y` reduces to `y`. -/
  comp_liftPoint_eq : ∀ ⦃C : Type⦄ [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : specOver k C ⟶ x₀.groupScheme),
    toSqZeroSpec C ≫ liftPoint y = hp.isGroupBaseChange.pointEquiv y
  /-- For a `𝔭`-torsion point `y`, `logarithm (generator • Z)` is the same for every lift `Z`
  of `y`. -/
  logarithm_smul_liftPoint_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
      (y : placeTorsion x₀ C) (Z : Over.mk (specMap (sqZeroMap (ofId k C))) ⟶ x.groupScheme),
    toSqZeroSpec C ≫ Z = hp.isGroupBaseChange.pointEquiv y →
      logarithm (generator • liftPoint y.val) = logarithm (generator • Z)

end New.Variety.TangentBound

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Eigenspace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenquotients for Hecke eigensystems and the Galois representations they cut out

Let `ρ i` be finitely many finite-dimensional `ℚ_ℓ`-representations of `Γ`, with operators `T i s`
and scalars `θ s` in `ℚ̄_ℓ`. The eigenquotient is the largest quotient of `ℚ̄_ℓ ⊗ ⨁ V i` on which
each `T i s` acts by `θ s`. It is given in a basis by `r : Γ → GL_N(ℚ̄_ℓ)` and maps `F i`. If the
`ρ i` are crystalline, then it is crystalline, and a relation between `T` and Frobenius gives a
polynomial that kills Frobenius on it. Suppose moreover that the `T i s` commute with each other and
with `Γ`, and that `γ : ℚ̄_ℓ → ℂ_ℓ` agrees with `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`. If `u` is not a Hodge–Tate jump
of `r` at `γ`, then some polynomial in `T` that is `1` at the conjugate eigenvalues `a ∘ θ` kills
the vectors of weight `u`. These results are applied to the `ℓ`-adic cohomology of a
`New.Variety.Model` to obtain a Galois representation from a system `θ` of Hecke eigenvalues.

## Overview of this theory

Let `E` be a CM field strictly containing `K₀ = ℚ(√-d)`, with `d ≡ 3` mod 4. Let `v₀` be the base
infinite place of a CM type `Φ` of `E`, and let `𝔑` be a nonzero neat level in `𝓞_E`. A finite place
`w` of `E` over a place `u` of `K₀` is *safe* if `u` is split and prime to `d`, and `𝔑` is prime to
`w` and `ū`. The unitary similitude group, of rank `n ≥ 1`, has signature `(1, n - 1)` at `v₀` and
is definite at the other infinite places.

* `New.Variety.exists_model`: an integral model `Z` of Kuga–Sato type for this group, with level
  covers and the congruence relation at safe places. It lives over a localisation `R ⊆ E` of `𝓞_E`
  whose maximal ideals lie over primes good for the PEL data. The inputs are PEL data
  (`New.Variety.exists_pel`) and a family of abelian schemes over such `R`
  (`New.Variety.ThetaNull.nonempty_universalFamily`), for which no universal property is proved. If
  `E` contains a primitive root of unity of order `7! = 5040`, the PEL data exist for a suitable CM
  type and for every nonzero `𝔑` divisible by an integer `N ≠ 0`, which can be taken prime to any
  given finite set of places.
* `New.Variety.exists_isCoefficientSystem`: let `n` be odd, `κ` a weight, and `Φ` a CM type in which
  `Φ v₀` differs on `K₀` from every other `Φ v`. Take a Hecke eigenform of neat level on the
  definite side, with coefficients in an extension of the weight `κ` to `GL_n(E)` that the theorem
  supplies. At one split place it is of cuspidal type. At another split place it is spherical, and
  there the level is pro-`p` Iwahori, `p` being the residue characteristic of that place. Then its
  Hecke eigenvalues `θ` at safe places occur, in the sense of `New.Variety.OccursInWeight`, in
  weight `z + μ` for each jump `z` of `κ` at `Φ v₀`. The jumps are integers given by `New.jumps`.
  Here `μ ∈ ℕ` does not depend on the form or the level.
* `New.Variety.Model.exists_galois_rep`: let `ℓ` be a prime, `ιℓ : ℂ ≃ ℚ̄_ℓ`, and `θ` a system of
  Hecke eigenvalues at safe places. Let `R` be a localisation of `𝓞_E` at elements prime to the safe
  places. Take a model `Z` over `R` and weights `h ≥ 0` in which `θ` occurs. Then there is a
  continuous `ρ : Gal(Ē/E) → GL_m(ℚ̄_ℓ)` of undetermined dimension `m`; the proof cuts it out of the
  cohomology of `Z`. At safe places `ρ` is unramified or crystalline, and the Hecke polynomial of
  `ιℓ ∘ θ` kills geometric Frobenius. If the place over `ℓ` induced by `ιℓ` and the given embedding
  of `E` into `ℂ` is safe, the jumps (Hodge–Tate weights) of `ρ` at that embedding include the given
  weights. Other embeddings and multiplicities are not controlled.

This theory proves the cases that are used of PEL integral models (Kottwitz) and of the geometric
step in the Galois representations of cuspidal forms on `GL_n` (Shin). A direct comparison of two
finite counts replaces the description of automorphic forms on unitary groups via `GL_n` (Labesse).
No moduli functor is represented, nothing is transferred to `GL_n`, and no dimension is computed
here.

1. `ComplexTheta`, `AbelianScheme`, `ThetaGroup`, `Uniformisation`: theta functions and the complex
   uniformisation.
2. `GoodReduction`, `ThetaNormality`, `ArcExtension`: good reduction along a valuation ring of `ℂ`.
3. `ThetaModuli`, `Deformation`: the closure of the theta-null points of the PEL abelian varieties
   carries a family of abelian schemes and is smooth.
4. `HeckeTower` (the list of properties of a model), `CongruenceRelation`, `IntegralModel`: level
   covers, the congruence relation and the model.
5. `TraceFormula`, `Transfer`: the comparison with the definite unitary group. Last, `Eigenspace`:
   the Galois representation.

## Main definitions and results

* `New.Variety.IsEigenQuotient`, `New.Variety.exists_isEigenQuotient`: the definition; existence and
  continuity.
* `New.Variety.IsEigenQuotient.isCrystalline`: `r` is crystalline if the `ρ i` are.
* `New.Variety.IsEigenQuotient.isKilledBy`: a relation between `T` and Frobenius gives a polynomial
  that kills Frobenius on `r`.
* `New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`: let the `ρ i` be
  crystalline and the `T i s` commute with each other and with `Γ`. If `u` is not a Hodge–Tate jump
  of `r` at an embedding `γ` given by `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`, some polynomial in `T` that is `1` at
  `a ∘ θ` kills the vectors of weight `u`.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.HasHodgeTateWeight`: The element y of C_p⊗T (over Z_p) has Hodge–Tate weight u:
  (j(g)⊗ρ(g))y = χ(j(g))^(−u)·y for all g in Γ, with χ the cyclotomic character.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the space `New.Period.hodgeTateMaps` of forms of weight u: γ-semilinear f :
  T → C_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.IsKilledBy`: The polynomial P over R kills (s, m): T is potentially crystalline and
  P(β_{s,m}) = 0 on B⊗T, the coefficients acting through T.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Galois representation cut out of cohomology by a Hecke eigensystem, and the
Eichler-Shimura relation. Here the representation is a quotient of total cohomology rather than an
isotypic part. No dimension or semisimplicity is stated, only good reduction, annihilation by the
Hecke polynomial and the occurrence of given Hodge-Tate weights. Source: Deligne, Formes modulaires
et représentations l-adiques, Sém. Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and
cohomology of some simple Shimura varieties (2001), ch. VII; Wedhorn, Congruence relations on some
Shimura varieties, J. reine angew. Math. 524 (2000).
-/

/-!
## The largest quotient on which Hecke operators act by an eigensystem

In `New.Variety.IsEigenQuotient.isCrystalline`, `New.Variety.IsEigenQuotient.isKilledBy` and
`New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`, the instance
`[OverGp Γ ℓ]` gives a map `toGp : Γ → Gal(ℚ̄_ℓ/ℚ_ℓ)` with open image. B denotes the period ring
`New.Period.Bmax`. In the notions glossed in the head, `T` is the module (`V i` or `ℚ̄_ℓ ^ N`), `j`
is `toGp`, and `(s, m)` is `(g, f)`.
-/

section EigenQuotient

namespace New.Variety

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period _root_.Submodule _root_.Module _root_.LinearMap _root_.IsScalarTower _root_.LinearMap.IsScalarTower _root_.nonZeroDivisors _root_.ModuleCat.Algebra _root_.DFinsupp

variable {ℓ : ℕ} {Γ ι : Type*}
  {σ : Sort _} [ThePrime ℓ] [Group Γ] {V : ι → ModuleCat ℚ_[ℓ]}
  (ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)) (T : ∀ i : ι, σ → End ℚ_[ℓ] (V i))
  (θ : σ → PadicAlgCl ℓ) {N : ℕ} (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
  (F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ)

variable {ρ T}

/-- If the operators `T i s` commute with `Γ`, the largest quotient on which they act by `θ`
exists, and it is continuous if the `ρ i` are. Continuity of `ρ i` is assumed in the form in
which it is used: `g ↦ f (ρ i g x)` is continuous for every `x` and every `ℚ_ℓ`-linear
`f : V i → ℚ̄_ℓ ^ N`, so no topology on `V i` is needed. -/
lemma exists_isEigenQuotient [Fintype ι] [∀ i, Module.Finite ℚ_[ℓ] (V i)]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (h_comm : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hρ_cont : ∀ (i : ι) (x : V i) {N : ℕ} (f : V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      Continuous fun g : Γ ↦ f (ρ i g x)) :
    ∃ (N : ℕ) (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
        (F : (i : ι) → V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      IsEigenQuotient (N := N) ρ T θ r F ∧ Continuous r := by
  classical
  -- Take the quotient of `ℚ̄_ℓ ⊗ ⨁ V i` by the span `S` of the `G i (T i s x) - θ s • G i x`, in a
  -- basis. The universal property gives the action of `Γ`, because `Γ` commutes with `T`.
  let G (i : ι) : V i →ₗ[ℚ_[ℓ]] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i :=
    mk ℚ_[ℓ] (PadicAlgCl ℓ) (Π₀ i, V i) 1 ∘ₗ lsingle (M := fun j : ι ↦ V j) i
  let S : Submodule (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i) :=
    span (PadicAlgCl ℓ) {G i (T i s x) - θ s • G i x | (i) (s) (x)}
  let e := (finBasis (PadicAlgCl ℓ) ((PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i) ⧸ S)).equivFun
  let F (i : ι) : V i →ₗ[ℚ_[ℓ]] Fin _ → PadicAlgCl ℓ :=
    (e.toLinearMap ∘ₗ S.mkQ).restrictScalars ℚ_[ℓ] ∘ₗ G i
  -- All of `IsEigenQuotient` except equivariance, phrased with the trivial representations.
  obtain ⟨-, h_span, h_eig, h_univ⟩ : IsEigenQuotient (Γ := Γ) 1 T θ 1 F := by
    refine ⟨by simp, ?_, ?_, fun M instAddCommGroup instModule instModuleQ instTower f hf ↦ ?_⟩
    · -- The quotient map by the span of the values kills every `F i x`, so it is zero.
      rw [← ker_mkQ (span ..), ker_eq_top, ← cancel_right e.surjective]
      ext i x
      exact (Submodule.Quotient.mk_eq_zero _).2 (subset_span ⟨⟨i, x⟩, rfl⟩)
    · -- `F i` turns `T i s` into `θ s`, since each `G i (T i s x) - θ s • G i x` lies in `S`.
      have h_mem_S (i : ι) (s : σ) (x : V i) : G i (T i s x) - θ s • G i x ∈ S :=
        subset_span ⟨i, s, x, rfl⟩
      simp [F, ← map_smul, ← Quotient.mk_smul, Submodule.Quotient.eq, h_mem_S]
    · -- The map induced by `f` on `ℚ̄_ℓ ⊗ ⨁ V i` kills `S`.
      have h_S_le : S ≤ ker ((lsum ℕ f).liftBaseChange (PadicAlgCl ℓ)) := by
        refine span_le.2 ?_
        rintro _ ⟨i, s, x, rfl⟩
        simp [G, hf]
      exact ⟨S.liftQ ((lsum ℕ f).liftBaseChange _) h_S_le ∘ₗ e.symm, by simp [F, G]⟩
  clear_value F
  -- `R g` is the map that the universal property attaches to the family `F i ∘ ρ i g`.
  have h_eig_comp (g : Γ) (i : ι) (s : σ) (x : V i) :
      F i (ρ i g (T i s x)) = θ s • F i (ρ i g x) := by
    rw [← h_eig, ← End.mul_apply (T i s), (h_comm i s g).eq, End.mul_apply]
  have h_act (g : Γ) : ∃ R : End (PadicAlgCl ℓ) (Fin _ → PadicAlgCl ℓ),
      ∀ (i : ι) (x : V i), R (F i x) = F i (ρ i g x) :=
    h_univ _ (fun i ↦ F i ∘ₗ ρ i g) (h_eig_comp g)
  choose R hR using h_act
  -- `R` is multiplicative: both sides agree on the values `F i x`, which span.
  have h_R_one : R 1 = 1 := ext_on_range h_span (by simp [hR])
  have h_R_mul (g g' : Γ) : R (g * g') = R g * R g' := ext_on_range h_span (by simp [hR])
  let R' : Γ →* End (PadicAlgCl ℓ) (Fin _ → PadicAlgCl ℓ) := ⟨⟨R, h_R_one⟩, h_R_mul⟩
  refine ⟨finrank (PadicAlgCl ℓ) (_ ⧸ S), (toMatrixAlgEquiv'.toMonoidHom.comp R').toHomUnits, F,
    ⟨by simp [R', hR, toMatrixAlgEquiv'], h_span, h_eig, h_univ⟩, ?_⟩
  -- The vectors `y` with `g ↦ R g y` continuous form a subspace containing all `F i x`.
  have h_gen (x : Σ i : ι, V i) : Continuous fun g : Γ ↦ R g (F x.1 x.2) :=
    (hρ_cont x.1 x.2 (F x.1)).congr fun g ↦ (hR g x.1 x.2).symm
  have h_cont (y : Fin _ → PadicAlgCl ℓ) : Continuous fun g : Γ ↦ R g y := by
    have h_top : ⊤ ≤ (continuousSubmodule ..).comap (pi R) :=
      h_span.ge.trans (span_le.2 (Set.range_subset_iff.2 h_gen))
    exact h_top (mem_top (x := y))
  exact .of_coeHom_comp (.matrix_transpose (continuous_pi fun l ↦ h_cont _))

end New.Variety

end EigenQuotient

/-!
## The Galois representation attached to a Hecke eigensystem of a model

The result `New.Variety.Model.exists_galois_rep` builds a Galois representation from a system `θ` of
Hecke eigenvalues. In the proof, this representation is the largest quotient
(`New.Variety.IsEigenQuotient`) of the `ℓ`-adic cohomology of the base of a `New.Variety.Model` on
which the Hecke operators act by `θ`. The Hecke polynomial comes from the congruence relation of the
model. The jumps come from the Lefschetz formula and the Hodge–Tate map.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.TorusModel
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Objects modelled on complex tori and their homomorphisms as rational matrices

This file models the objects of a PEL family `X` (`New.ThetaFamily`) over a valuation ring with
fraction field ℂ on complex tori `V` modulo a lattice given by a polarised period map. It then
describes homomorphisms of modelled objects by matrices `z ∈ GL_n(E)`.

## Main definitions and results

* `New.ThetaObject.TorusModel`: `y.groupScheme` is uniformised by `V` modulo that lattice, with
  theta coordinates.
* `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`: a dense map given by theta
  functions is a uniformisation.
* `New.ThetaObject.TorusModel.fullStructure`: a model trivialises all torsion, compatibly with the
  Weil pairing. `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` supplies the unit of Ẑ
  through which a ring homomorphism `O → ℂ` acts on roots of unity.
* `New.ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice` (with its parts
  `New.ThetaObject.TorusModel.card_nsmul_mem_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice`),
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier`: translations by the dual lattice
  lift to `y.lineBundle`, and the multiplier of the theta coordinates is the canonical one.
* `New.ThetaObject.TorusModel.exists_matrix_of_hom`: a linear `ψ` of multiplier `μ ≠ 0` comes from a
  `z`.
* `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix`,
  `New.ThetaObject.TorusModel.exists_isogeny`: a `z` with `z ℓ z⁻¹ = ℓ'` and `g'⁻¹ z g` an integral
  similitude of multiplier `μ` gives an isogeny (`New.ThetaObject.TorusModel.IsIsogenyOfMatrix`);
  objects with models have the same map from `𝓞 E`
  (`New.ThetaObject.TorusModel.baseHom_eq_baseHom`).

Notions from other files:
* `New.ThetaTori.PeriodMap`: the linear part of a model: a real isomorphism Q from (E ⊗ ℝ)ⁿ onto V,
  a form β with frame g, and a form B on V whose Riemann form pulls back to
  `New.Variety.polarisationForm`.
* `New.Variety.frameCoords`: the map y ↦ g⁻¹y from Eⁿ to n-tuples of finite adeles.
* `New.Variety.realVecAction`: the action of a matrix A over E on (E ⊗ ℝ)ⁿ, through Φ_v(A) at the
  infinite place v.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

/-!
## Theta uniformisation, Weil pairing and canonical multiplier

Complex tori as models of the objects of a PEL family `X` (`New.ThetaFamily`). An object `y` over a
valuation ring `O` with fraction field ℂ (`New.ValuativeArc`) is an `O`-point of the base of `X`. It
carries an abelian scheme `y.groupScheme`, a linear system `y.lineBundle` and level points
`y.levelPoints`. A polarised period map (`New.ThetaTori.PeriodMap`) is an isomorphism
`Q : (E ⊗ ℝ)ⁿ ≃ V` with a form `B`. Its lattice consists of the `Q (toRealVectors z)` for `z ∈ Eⁿ`
with `g⁻¹ z` integral.
-/

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/

namespace New.ThetaObject.TorusModel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.CategoryTheory.Category _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Variety _root_.LinearMap _root_.GRHReadable.Function _root_.Function

variable {E : Type} [Field E] [CMBase E]
  {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {D : PEL E} {g g' : GL D.Index (𝔸f E)} {ℓ ℓ' : Matrix D.Index D.Index ℂ} {Z : Scheme}
  {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O]
  {x x' : ThetaObject X (Spec ⟨O⟩)} {Y : PeriodMap D g ℓ V} {Y' : PeriodMap D g' ℓ' V'}

/-- Let `x`, `x'` be objects over `O` with torus models `m`, `m'` on the polarised period maps `Y`
(frame `g`, matrix `ℓ`) and `Y'` (frame `g'`, matrix `ℓ'`), with period maps `m.π`, `m'.π` from
`(E ⊗ ℝ)ⁿ`. Let `ψ : x.groupScheme ⟶ x'.groupScheme` be an `𝓞 E`-linear homomorphism that pulls the
Picard class of `x'.lineBundle` back to `μ ≠ 0` times that of `x.lineBundle`. Then `ψ` comes from
some `z ∈ GL_n(E)`: (a) `m.π w ≫ ψ = m'.π (z·w)` for all `w`; (b) with `Y.formMatrix` the matrix of
the form β of `Y` (not the element `D.β` of `𝓞 E`), `μ` times the polarisation form of
`Y.formMatrix` is the polarisation form of `zᴴ Y'.formMatrix z`; (c) `z ℓ z⁻¹ = ℓ'` (conjugation
through `Φ v₀`). -/
lemma exists_matrix_of_hom (m : x.TorusModel Y) (m' : x'.TorusModel Y')
    (ψ : x.groupScheme ⟶ x'.groupScheme) [hψ : IsLinear ψ] {μ : ℕ} (hμ : μ ≠ 0)
    (hψ_cls : x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass) :
    ∃ z : GL D.Index E,
      -- (a) `ψ` acts on periods by `z`
      (∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z w)) ∧
      -- (b) `z` pulls the form of `Y'` back to `μ` times the form of `Y`
      (∀ y w : RealVectors E D.Index,
        μ * polarisationForm D Y.formMatrix y w = polarisationForm D (z.valᴴ * Y'.formMatrix * z) y
          w) ∧
      -- (c) `z` carries `ℓ` to `ℓ'`
      ratConj z ℓ = ℓ' := by
  -- `ψ` lifts to a complex linear map `F` of the universal covers. `F` keeps rational points and
  -- commutes with `𝓞 E`, so it is given by a matrix `z` over `E`; the theta data give the forms.
  obtain ⟨F, hF : ∀ w : V, m'.uniformisation.expMap (F w) = m.uniformisation.expMap w ≫ ψ⟩ :=
    m'.uniformisation.universal ((IsAddMonHom.addMonoidHom ψ _).comp _)
      ((m.uniformisation.immersive 0).1.comp_hom _)
  -- Isomorphic bundles with theta coordinates have the same Riemann form
  -- (`riemannForm_eq_of_isFrame`); here `x.lineBundle ^ μ` and `ψ^* x'.lineBundle`.
  have hF_mem : ∀ l ∈ m.uniformisation.lattice, F l ∈ m'.uniformisation.lattice := by simp_all
  have h_cls : (x.lineBundle.pow μ).picClass = (x'.lineBundle.pull ψ.left).picClass := by
    simp [← Pic.pull_picClass, hψ_cls]
  have h_generic (w : V) :
      atGeneric m'.uniformisation.expMap (F w) = atGeneric m.uniformisation.expMap w ≫ ψ.left := by
    simp [atGeneric, hF, ← Over.comp_left]
  obtain ⟨_, h_frame⟩ := picClass_eq_iff.mp h_cls
  obtain ⟨h_riem, -⟩ :
      RealComplexForm.riemannForm (μ • Y.automorphyForm) = RealComplexForm.riemannForm
        (Y'.automorphyForm.pullForm F) ∧ _ :=
    (m.hasThetaCoords.pow μ).riemannForm_eq_of_isFrame (m'.hasThetaCoords.pull F h_generic hF_mem)
      h_frame m.uniformisation.holomorphicAt m.uniformisation.atGeneric_add_of_mem
  -- A rational point maps to a torsion point of `x'`, which is again a rational point.
  have h_rat (y : D.Index → E) :
      ∃ y', toRealVectors y' = Y'.realEquiv.symm (F (Y.realEquiv (toRealVectors y))) := by
    obtain ⟨k, hk, hky⟩ := exists_nsmul_adelicTorsion_eq_zero (frameTorsionClass g y)
    have h_ker : k • F (Y.realEquiv (toRealVectors y)) ∈ Y'.latticeOver ⊥ := by
      simp [← m'.lattice_eq, ← torsionPoint_frameTorsionClass, ← nsmul_comp,
        ← map_nsmul m.fullStructure.torsionPoint, hky, hF]
    obtain ⟨y', -, hy'⟩ := (Y'.nsmul_mem_latticeOver hk).mp h_ker
    exact ⟨y', Y'.realEquiv.eq_symm_apply.mpr hy'⟩
  choose f hf using h_rat
  have h_lin (c : 𝓞 E) (w : RealVectors E D.Index) :
      F (Y.realEquiv (cmEmbedding (algebraMap (𝓞 E) E c) • w)) =
        Y'.realEquiv (cmEmbedding (algebraMap (𝓞 E) E c) • Y'.realEquiv.symm
          (F (Y.realEquiv w))) := by
    have h_comp : F ∘L Y.intAction c = Y'.intAction c ∘L F :=
      m'.uniformisation.linear_ext (by simp [equivariant, hF, PeriodMap.intAction])
    simpa [PeriodMap.intAction] using DFunLike.congr_fun h_comp (Y.realEquiv w)
  -- `f` is `𝓞 E`-linear, hence `E`-linear; rational points are dense, so its matrix gives `F`.
  obtain ⟨z, hz⟩ : ∃ z : Matrix D.Index D.Index E, ∀ w,
    F (Y.realEquiv w) = Y'.realEquiv (realVecAction z w) := by
    let f₀ : (D.Index → E) →ₗ[𝓞 E] D.Index → E :=
      { toFun := f
        map_add' := by simp [hf, ← toRealVectors_injective.eq_iff]
        map_smul' := by simp [hf, h_lin, ← toRealVectors_injective.eq_iff] }
    refine ⟨toMatrix' (f₀.extendScalarsOfIsLocalization (nonZeroDivisors (𝓞 E)) E),
      denseRange_toRealVectors.eq fun y ↦ ?_⟩
    simp [f₀, hf, realVecAction_toRealVectors]
  -- `z` is invertible because it pulls a form back to the nondegenerate form of
  -- `μ • Y.automorphyForm`.
  have hz_inj : Injective z.mulVec := by
    intro a b hab
    obtain ⟨h_left_nondeg, -⟩ : (RealComplexForm.riemannForm
      (Y'.automorphyForm.pullForm F)).Nondegenerate := by
      simpa only [← h_riem] using (Y.isPosRiemann.nsmul hμ).nondegenerate (L := Y.periodLattice)
    -- `F (Y.realEquiv (a - b)) = 0` pairs to zero with everything.
    have h_pair_zero (v : V) :
        RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F)
          (Y.realEquiv (toRealVectors a) - Y.realEquiv (toRealVectors b)) v = 0 := by
      simp [hz, hab, riemannForm_pullForm]
    exact toRealVectors_injective (Y.realEquiv.injective
      (sub_eq_zero.mp (h_left_nondeg _ h_pair_zero)))
  lift z to GL D.Index E using mulVec_injective_iff_isUnit.mp hz_inj
  -- `z` conjugates `ℓ` to `ℓ'` as `F` is complex linear.
  have h_periods (w : RealVectors E D.Index) : m.π w ≫ ψ = m'.π (realVecAction z w) := by
    simp [← hF, hz, π]
  refine ⟨z, h_periods, ?_, Y.isPeriodMap.ratConj_eq Y'.isPeriodMap F hz⟩
  -- (b) is `h_riem` read through `Y.riemannForm_eq` and `Y'.riemannForm_eq`.
  intro y w
  calc
    _ = RealComplexForm.riemannForm (μ • Y.automorphyForm) (Y.realEquiv y) (Y.realEquiv w) := by
      simp [Y.riemannForm_eq]
    _ = RealComplexForm.riemannForm (Y'.automorphyForm.pullForm F) (Y.realEquiv y)
      (Y.realEquiv w) := by rw [h_riem]
    _ = _ := by
      rw [riemannForm_pullForm, hz, hz, Y'.riemannForm_eq]
      -- `↓`: the map of the product `zᴴ β' z` is split before `simp` distributes it entrywise.
      simp [polarisationForm, ↓map_conjTranspose_mul_mul, dotProduct_mulVec, star_mulVec]

end New.ThetaObject.TorusModel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.ThetaFamily end GRHReadable.New.ThetaFamily
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaObject.TorusModel end GRHReadable.New.ThetaObject.TorusModel
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The universal family: models along arcs, rigid fibres and points of linear data

This file studies the universal abelian scheme 𝒜 → S of PEL data D and describes its complex points
by linear algebra. Over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction field `ℂ`), a
description of the generic fibre as a complex torus (`New.ThetaObject.TorusModel`) is also a
description of the object over `O`. The geometric fibres of such a modelled object are rigid
(`New.ThetaObject.HasSpanningCoords`): on each of their pull-backs to a noetherian local ring `B`,
global functions come from the base (`New.HasConstFunctions`), and the coordinates span the sections
of the line bundle `N` of the object over `B`. A linear datum a = (x, ℓ, P)
(`New.Variety.ModuliPoint`) consists of an adelic frame x, a reflection ℓ of ℂⁿ (1 on a line, −1 on
a complement), and vectors P_i.

## Main definitions and results

* `New.Variety.UniversalFamily`: the universal object, with the standing hypotheses.
* `New.ThetaFamily.IsPointOf`, `New.Variety.UniversalFamily.datumPoint`: the point of a fibre power
  of 𝒜 given by a fibre modelled on a, its non-zero 𝔪-torsion points and the images of the P_i.
* `New.ThetaFamily.IsPointOf.eq_iff`, `New.Variety.UniversalFamily.datumPoint_eq_iff`: two such
  points are equal exactly when the data are isomorphic (`New.Variety.ModuliPoint.IsLevelIso`) at
  level K(𝔑) ∩ K(𝔪), where K is the principal level `New.Variety.levelGU` and 𝔑 the level of D. Here
  a ≅ b via z in GL_n(E) means: b.x⁻¹ z a.x lies in the level group, z conjugates a's reflection to
  b's, and z P_i − b.P_i lies in the lattice of b.x.
* `New.Variety.UniversalFamily.GraphClosure`: the closure of the graph of finitely many translations
  a ↦ a·(g_j, 1).
* `New.Variety.UniversalFamily.smooth_and_isDenseFamily_and_exists_comp_eq_act`: at level 1 the
  fibre power is smooth over R, and the points of linear data are dense in it.

Notions from other files:
* `New.ThetaObject`: an object of the family X over a scheme T: a morphism from T to the base of X;
  `x.IsPullbackAlong f y` means x = f ≫ y, the pull-back of y along f.
* `New.Variety.ModuliPoint.act`: a·(g, α) = (x g, ℓ, α_i P_i) for a = (x, ℓ, P), an adelic
  similitude g and integers α_i of E.
* `New.ThetaObject.TorusModel.π`: for a model m, the map from (E ⊗ ℝ)ⁿ to the sections of the
  object; `m.fullStructure.torsionPoint` labels the torsion sections by `New.AdelicTorsion`.
* `New.Variety.NonzeroTorsion`: for a non-zero element 𝔪 of O_E, the set of non-zero elements of
  (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ killed by 𝔪.

## Relation to the literature

Known result: the sections of an ample line bundle on an abelian variety are spanned by theta
functions. Here it is stated for the coordinates of an object with a torus model, on the pull-backs
of its geometric fibres to noetherian local rings (`hasSpanningCoords_of_specMap_comp_eq`). Spanning
of the sections is proved by reduction from the complex numbers rather than by Riemann–Roch, and the
only consequence drawn is that a map of such objects respecting the pairing and the level points
lies over the family, which gives the criterion for equal points (`IsPointOf.eq_iff`). Source: D.
Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W. Shin,
Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

See also `Lib.Shimura.ArcExtension` and `Lib.Shimura.IntegralModel.TowerExistence`.
-/

noncomputable section

/-! ## Models of the generic fibre as models along the arc -/

/-!
## Rigidity of the geometric fibres of a modelled object

The idea: Serre's theorem `New.Variety.eventually_span_coordSection` gives the sections of
`[c]^* N ≅ N ^ (c ^ 2)` for large `c`, and the trace over the `c`-torsion brings them down to `N`.
-/

/-! ## The universal family, its fibre powers and points of linear data -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaFamily _root_.Submodule _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.CategoryTheory.Over _root_.Fintype _root_.nonZeroDivisors _root_.GRHReadable.New.ThetaObject.TorusModel _root_.GRHReadable.New.ValuativeArc _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Variety.ModuliPoint _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-! ### Fibre powers and the points of linear data -/

/-- For every point a at infinite level there is a complex point t over R of the fibre power of the
family that is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`). -/
lemma Variety.UniversalFamily.exists_isPointOf (U : UniversalFamily D R) (𝔪 : (𝓞 E)⁰)
    (a : ModuliPoint E D.Index ν) :
    ∃ t :
          specOver R ℂ ⟶
            (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)),
      U.family.IsPointOf 𝔪 a t.left := by
  -- The point a is the member at the parameter 0 of some analytic family f, and the universal
  -- family carries a model of the fibre at (f, 0).
  obtain ⟨f, hf⟩ := exists_isBallFamily a
  rw [← hf.ballPoint_zero]
  exact ⟨homMk _, U.model (f, 0), rfl⟩

/-- For a point a = (x, ℓ, P) at infinite level, a chosen complex point over R of the fibre power of
the family that is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`): an object
modelled on (x, ℓ), with its non-zero 𝔪-torsion points and the images of the vectors P i. -/
def Variety.UniversalFamily.datumPoint (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν) :
    specOver R ℂ ⟶ (Over.map U.base.hom) (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)) :=
  (U.exists_isPointOf 𝔪 a).choose

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

/-- Let t be an O-point of the fibre power of `X.total` over the arc O. If its generic point
`genericPt ≫ t` is the point of a with its 𝔪-torsion (`New.ThetaFamily.IsPointOf`), then so is t. -/
lemma ThetaFamily.IsPointOf.of_generic (h_generic : IsPointOf 𝔪 a (genericPt ≫ t)) :
    IsPointOf 𝔪 a t := by
  -- The object `x` behind the generic point is the generic fibre of the object `t ≫ hom _` over
  -- the arc, so its model extends.
  obtain @⟨x, V, hV, Y, m, h_pt⟩ := h_generic
  have h_gen : x.IsPullbackAlong genericPt (t ≫ hom _) := ((reassoc_of% h_pt) _).trans pointOf_hom
  obtain ⟨m', hm'⟩ : ∃ m' : TorusModel (t ≫ hom _) Y, ∀ w : RealVectors E D.Index,
      genericPt ≫ (m'.π w).left = (m.π w).left ≫ h_gen.schemeMap.left :=
    m.exists_torusModel_of_isPullbackAlong h_gen
  -- Two maps from the arc over the base into a separated scheme that agree at the generic
  -- point are equal.
  refine ⟨m', ext_of_isDominant_of_isSeparated (hom _) (by simp) genericPt ?_⟩
  -- Compare the base points and then each factor; torsion sections are values of `π` by
  -- definition, so `hm'` covers both kinds of factor.
  refine fibrePower_ext_iff.mpr ⟨by simp, ?_⟩
  rintro (s | i) <;> simp [h_pt, reassoc_of% hm', h_gen.comp_toFamily, fullStructure, ← π.eq_1]

/-- Let s and u be complex points of the fibre power of `X.total` that are the points of a and of b
with their 𝔪-torsion (`New.ThetaFamily.IsPointOf`). Then s = u exactly when some z in GL_n(E) is an
isomorphism from a to b at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma ThetaFamily.IsPointOf.eq_iff
    {u : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
    (hs : X.IsPointOf 𝔪 a s) (hu : X.IsPointOf 𝔪 b u) :
    s = u ↔ ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b := by
  classical
  -- Both directions translate between maps of modelled objects and rational matrices: a matrix z
  -- comes from the identity map (`exists_matrix_of_hom`), and conversely z gives a map that lies
  -- over the family (`eq_and_comp_toFamily_eq_of_mem_levelGU`).
  -- The level of z is read off from the action of `b.frame⁻¹ * toFinGL z * a.frame` on torsion
  -- classes.
  obtain @⟨x, V, hV, Y, m, rfl⟩ := hs
  obtain @⟨x', V', hV', Y', m', rfl⟩ := hu
  have h_lat (w : RealVectors E D.Index) :
    w ∈ frameLattice b.frame ↔ Y'.realEquiv w ∈ m'.uniformisation.lattice := by
    simp [m'.lattice_eq, mem_classLattice, frameLattice]
  -- s = u says: same base point, same points at the non-zero 𝔪-torsion classes, same marked
  -- points; the level condition says: two level groups, the reflection, the marked points.
  suffices h_iff :
      (x = x' ∧
        (∀ s : AdelicTorsion E D.Index, (𝔪 : 𝓞 E) • s = 0 → s ≠ 0 →
          (m.fullStructure.torsionPoint s).left ≫ x.toFamily.left =
            (m'.fullStructure.torsionPoint s).left ≫ x'.toFamily.left) ∧
        ∀ i : Fin ν,
          (m.π (a.markedPoint i)).left ≫ x.toFamily.left = (m'.π (b.markedPoint i)).left ≫
            x'.toFamily.left) ↔
      ∃ z : GL D.Index E,
        (b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index D.level ∧
          b.frame⁻¹ * toFinGL z * a.frame ∈ levelGU D.Index 𝔪) ∧
        ratConj z a.reflection = b.reflection ∧
        ∀ i : Fin ν, m'.π (realVecAction z (a.markedPoint i)) = m'.π (b.markedPoint i) by
    simpa [h_lat, ← π.eq_1, fibrePower_ext_iff, isLevelIso_iff, sub_eq_zero] using h_iff
  constructor
  · rintro ⟨rfl, h_tor, hP⟩
    -- A section of the object is determined by its image in the family.
    have p_inj : Injective fun s : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme ↦
        s.left ≫ x.toFamily.left :=
      (Over.forget _).map_injective.comp
        (x.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).injective
    -- The identity of the object is induced by a rational matrix z.
    obtain ⟨z, hz_π, hz_form, hz⟩ :=
      m.exists_matrix_of_hom m' (𝟙 x.groupScheme) (hψ := ⟨by simp⟩) one_ne_zero (by simp)
    set k : GL D.Index (𝔸f E) := b.frame⁻¹ * toFinGL z * a.frame
    have hz_tor (y : D.Index → 𝔸f E) :
        m.fullStructure.torsionPoint (torsionClass y) =
          m'.fullStructure.torsionPoint (torsionClass (k.val *ᵥ y)) := by
      simpa [k] using m.torsionPoint_comp m' hz_π y
    -- Equal forms have equal matrices, so k is a similitude: `a.frame` is a frame for
    -- `Y.formMatrix = zᴴ Y'.formMatrix z`, and `b.frame` one for `Y'.formMatrix`.
    have hβ : Y.formMatrix = z.valᴴ * Y'.formMatrix * z :=
      eq_of_polarisationForm_eq fun y w ↦ by simpa using hz_form y w
    have h_sim : k ∈ GU E D.Index := by
      refine ⟨(1 : ℚ), one_pos, ?_⟩
      have h_bx_k : b.frame * k = toFinGL z * a.frame := by simp [k, mul_assoc]
      rw [Rat.cast_one, ← Y'.isFrameFor.mul_iff, one_smul, h_bx_k, ← IsFrameFor.conj_iff, ← hβ]
      exact Y.isFrameFor
    -- `k` and its inverse send integral vectors to integral vectors, so they are integral.
    have h_int : k ∈ intGL D.Index (Ô E) := mem_intGL.mpr
      ⟨mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m'.fullStructure.injective (by simp [← hz_tor, hy]),
      mem_Ô_of_torsionClass_mulVec_eq_zero fun y hy ↦
        m.fullStructure.injective (by simp [hz_tor, hy])⟩
    -- If the two models agree on the 𝔞-torsion, k fixes every class killed by 𝔞, so it is
    -- congruent to 1 modulo 𝔞.
    have h_level {𝔞 : 𝓞 E} (h𝔞 : 𝔞 ≠ 0)
        (h_ev : ∀ s : AdelicTorsion E D.Index, 𝔞 • s = 0 →
          m.fullStructure.torsionPoint s = m'.fullStructure.torsionPoint s) :
        k ∈ levelGU D.Index 𝔞 :=
      mem_levelGU_of_torsionClass_mulVec_eq h𝔞 h_sim h_int fun y hy ↦
        m'.fullStructure.injective ((hz_tor y).symm.trans (h_ev _ hy))
    refine ⟨z, ⟨h_level D.level_ne_zero fun s hs ↦ ?_, h_level (by simp) fun s hs ↦ ?_⟩, hz,
      fun i ↦ ?_⟩
    -- On the 𝔑-torsion both models extend the level points of x.
    · exact (m.fullStructure.levelPoints_eq ⟨s, hs⟩).symm.trans
        (m'.fullStructure.levelPoints_eq ⟨s, hs⟩)
    -- They agree on the 𝔪-torsion: at 0 trivially, elsewhere by `h_tor`.
    · by_cases hs_zero : s = 0
      · simp [hs_zero]
      · exact p_inj (h_tor s hs hs_zero)
    -- `m.π (a.markedPoint i)` is `m'.π (z (a.markedPoint i))` by `hz_π`, and has the image of
    -- `m'.π (b.markedPoint i)` by `hP`.
    · rw [← hz_π, Category.comp_id]
      exact p_inj (hP i)
  · rintro ⟨z, ⟨h𝔑, h𝔪⟩, hz, hP⟩
    obtain ⟨hx, h_tors, h_marked⟩ := m.eq_and_comp_toFamily_eq_of_mem_levelGU m' h𝔑 h𝔪 hz hP
    exact ⟨hx, fun s hs _ ↦ h_tors s hs, h_marked⟩

namespace Variety.UniversalFamily

/-! ### Closures of graphs, smoothness and density -/

/-- For a finite family γ of pairs (𝔪_j, g_j) of a non-zero integer and a similitude whose inverse
has entries in Ô (`GUPlus`), the reduced closure, in a product of fibre powers of the family, of the
tuples (over j) of the points `datumPoint 𝔪_j (a.act g_j)` of the translates of the points a at
infinite level. -/
abbrev GraphClosure (γ : J → (𝓞 E)⁰ × GUPlus E D.Index) (ν : ℕ) : Type 1 :=
  ReducedClosure fun j a ↦ U.datumPoint (ν := ν) (γ j).1 (ModuliPoint.act a (γ j).2)


/-- The chosen point `datumPoint 𝔪 a` is the point of a with its 𝔪-torsion. -/
lemma isPointOf_datumPoint : U.family.IsPointOf 𝔪 a (datumPoint 𝔪 a).left :=
  (U.exists_isPointOf 𝔪 a).choose_spec

/-- The points attached to a and b with their 𝔪-torsion are equal if and only if a and b are
isomorphic at level K(𝔑) ∩ K(𝔪), where 𝔑 is the level of D. -/
lemma datumPoint_eq_iff :
    U.datumPoint 𝔪 a = datumPoint 𝔪 b ↔
      ∃ z : GL D.Index E, a.IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index 𝔪) z b :=
  OverMorphism.ext_iff.trans (isPointOf_datumPoint.eq_iff isPointOf_datumPoint)

/-- There is a level m such that the point of the closure C attached to a depends only on the
isomorphism class of a at level K(m). -/
lemma GraphClosure.exists_level_point_eq (C : U.GraphClosure γ ν) :
    ∃ m : (𝓞 E)⁰, ∀ {a b : ModuliPoint E D.Index ν} {z : GL D.Index E},
      ModuliPoint.IsLevelIso (levelGU D.Index m) z a b → C.point a = C.point b := by
  classical
  -- Take a level `m` so deep that every `γ j` conjugates `K(m)` into `K(𝔑) ⊓ K((γ j).1)`.
  obtain ⟨m, hm⟩ := exists_level_conj_mem D.level_ne_zero (Finset.image γ Finset.univ)
  refine ⟨m, fun {a b z} h_iso ↦ C.hom_ext fun j ↦ ?_⟩
  -- Then `z` is also an isomorphism of the translates by `γ j` at that level.
  have h_iso_γ : IsLevelIso (levelGU D.Index D.level ⊓ levelGU D.Index (γ j).1) z (a.act (γ j).2)
      (b.act (γ j).2) := by
    constructor
    · simpa [mul_assoc, act] using hm (γ j) (by simp) _ h_iso.mem_level
    · exact h_iso.reflection_eq
    · intro i
      -- the inverse of `(γ j).2` is integral, so `(γ j).2` enlarges the lattice
      obtain ⟨-, (h_int : ∀ k l : D.Index, ((γ j).2 : GL D.Index (𝔸f E))⁻¹ k l ∈ Ô E)⟩ :=
        (γ j).2.prop
      simpa [act] using
        realVecAction_mem_frameLattice (A := 1) (by simpa using h_int) (h_iso.sub_mem_lattice i)
  rw [C.point_comp_proj, C.point_comp_proj]
  exact datumPoint_eq_iff.mpr ⟨z, h_iso_γ⟩

end Variety.UniversalFamily


end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of the universal theta family over a smooth projective base

`New.Variety.ThetaNull.nonempty_universalFamily` shows, when `R` is a localization of `𝓞 E` at a
submonoid of non-zero-divisors and every maximal ideal of `R` lies over a good prime for `D`
(`IsGoodOver D R`), that the type `New.Variety.UniversalFamily D R` of universal objects is
nonempty. A universal object is a family of theta-embedded abelian schemes for the PEL data `D`
(`New.ThetaFamily`) over a projective `R`-scheme that is smooth of relative dimension
`card D.Index - 1`. Its fibres at a dense set of complex points are the theta tori
(`New.ThetaTori.ThetaTorus`) of all analytic families (`New.Variety.AnalyticFamily`). Its
uniformisations are holomorphic in the parameter and in the fibre.

The base is the reduced closure of the theta coordinates of the level points in a product of
projective spaces. `New.Variety.exists_thetaFamily_of_points` puts a family on it, using good
reduction at the level points. Smoothness comes from the immersion of the balls and the tangent
bound.

Notions from other files:
* `New.ThetaObject.TorusModel`: a model of a fibre of the family on the complex torus of a polarised
  period map, with its uniformisation and its theta functions `θ`.
* `LineBundle.IsHomogeneousCoords L t v`: `v` are homogeneous coordinates of the point `t` for `L`:
  `t` lies in the chart `j` of `L` exactly when `v j` is a unit, and there the transition function
  to the chart `k` is `v k / v j`. For a linear system (`IsLinearSystem`), the transition functions
  are regular on the charts and give homogeneous coordinates.
* `ReducedClosure`: the reduced Zariski closure `W` of a family of tuples of complex points in a
  product of schemes, with its complex points `point a`, which are dense.
* `PEL.IsGoodAt D w`: the prime `w` of `𝓞 E` is good for the data `D`: it contains neither
  `D.paddedNorm` nor the order of `D.dualTorsion`, and it contains a prime number `p` and `D.β - b`
  for an integer `b` with `D.β - b` coprime to `star D.β - b`, and two further conditions hold
  (see its definition).

## Relation to the literature

Known result: Moduli of abelian varieties by theta values via theta-null embedding and universal
family. Here the base is the closure of the theta values at the level points of PEL tori, not a
locus cut out by quartic relations; the family on it comes from
`New.Variety.exists_thetaFamily_of_points`. Source: D. Mumford, On the equations defining abelian
varieties II, Invent. Math. 3 (1967) 75-135; theta groups in part I, Invent. Math. 1 (1966) 287-354.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.CategoryTheory.Over _root_.GRHReadable.New.ProjSpace _root_.FaithfulSMul _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.And

noncomputable section

namespace New.Variety.ThetaNull

/-- If the maximal ideals of the `𝓞 E`-subalgebra `R` of `E` lie over good primes, then `β̄ - β`
and the order of `D.dualTorsion` are units of `R`. -/
lemma isUnit_star_sub_and_card_of_isGoodOver {E : Type} [Field E] [CMBase E] {D : PEL E}
    {R : Subalgebra (𝓞 E) E} (hR_good : IsGoodOver D R) :
    IsUnit (algebraMap (𝓞 E) R (star D.β - D.β)) ∧ IsUnit (Nat.card D.dualTorsion : R) := by
  -- Otherwise the product lies in a maximal ideal `m`, whose contraction `w` to `𝓞 E` is good.
  refine IsUnit.mul_iff.mp (by_contra fun h_nonunit ↦ ?_)
  obtain ⟨m, hm, h_mem⟩ := exists_max_ideal_of_mem_nonunits h_nonunit
  obtain ⟨⟨-, hT⟩, p, b, -, -, hβ, h_coprime, -⟩ := hR_good m hm
  -- As `#T ∉ w`, the factor `β̄ - β` is in `m`; adding `β - b` puts `β̄ - b` in `w`, against
  -- coprimality.
  have h_diff : algebraMap (𝓞 E) R (star D.β - D.β) ∈ m :=
    (hm.isPrime.mem_or_mem h_mem).resolve_right (by simpa using hT)
  have h_conj : star D.β - b ∈ m.comap (algebraMap (𝓞 E) R) := by
    simpa using add_mem h_diff hβ
  exact notMem_of_isCoprime_of_mem h_coprime hβ h_conj

/-- The peak pattern at the closed point of an arc. Let `x` have good reduction for `v`, with
`v (#T) = 1`. Let `p ω` be the theta coordinates of the level point `ω` of `x`, taken at its lift
`x.torsionLift ω` to `V`, divided by the nonzero coordinate `i ω`, and let their residues be
homogeneous coordinates, for `c ω`, of the closed point of `α`. Then the charts of the `c ω` cover
that point in the pattern of the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`). -/
lemma hasPeakCharts_of_hasGoodReduction {E V : Type} [Field E] [CMBase E]
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
      (hvT : v (Nat.card D.dualTorsion) = 1) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (i : D.levelTorsion → D.dualTorsion) (p : D.levelTorsion → D.dualTorsion → v.valuationSubring)
    (h_ne : ∀ ω : D.levelTorsion, x.thetaCoord (i ω) (x.torsionLift ω) ≠ 0)
    (hp : ∀ (ω : D.levelTorsion) (j : D.dualTorsion),
      (p ω j : ℂ) = x.thetaCoord j (x.torsionLift ω) / x.thetaCoord (i ω) (x.torsionLift ω))
    (h_red : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j : D.dualTorsion ↦ residue v.valuationSubring (p ω j)) :
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  intro s
  -- The theta constants at `o`, `-o` and `s - o` have the largest valuation.
  obtain ⟨o, ho⟩ := x.exists_forall_valuation_thetaCoord_zero_le h_good hvT s
  refine ⟨o, fun l k hk ↦ ?_⟩
  set ω : D.levelTorsion := ⟨l, D.dualTorsion_le_levelTorsion l.property⟩
  -- Up to a factor `e` that does not depend on `j`, the coordinate `j` of the level point `ω = l`
  -- has the size of the theta constant at `l + j`: the shift formula, evaluated at `0`, under `v`.
  let e : ℂ := Complex.exp (-(x.automorphyForm (x.torsionLift ω) (x.torsionLift ω) / 2))
  have h_law (j : D.dualTorsion) :
      v e * v (x.thetaCoord j (x.torsionLift ω)) = v (x.thetaCoord (l + j) 0) := by
    simpa [e, ω, thetaShift, valuation_multiplier_mul_bicharacter_eq_one, PeriodMap.torsionLift]
      using
      congrArg (fun f ↦ v (f 0)) (x.thetaShift_thetaCoord (frameTorsionClass_ratLift l.val) j)
  -- Hence the coordinate `k` is at least as large as the coordinate `i ω`, so that their quotient
  -- `p ω k` is a unit of the valuation ring.
  have h_le :
      v (x.thetaCoord (i ω) (x.torsionLift ω)) ≤ v (x.thetaCoord k (x.torsionLift ω)) := by
    rw [← mul_le_mul_iff_right₀ (a := v e) (by simp [e, pos_iff_ne_zero]), h_law, h_law]
    exact ho (l + k) hk (l + i ω)
  refine (h_red ω k).left.mpr ?_
  simpa [v.mem_maximalIdeal_iff, hp, one_le_div₀, h_ne, pos_iff_ne_zero] using h_le

/-- Good reduction along an arc. Let `α` be a map to `S` from the spectrum of the valuation ring of
`v`, where `ρ : 𝓞 E → v.valuationSubring` agrees with the complex embedding `Φ v₀` of `E` and the
prime of `𝓞 E` below the maximal ideal is good for `D`. Let each bundle `c ω` be a linear system,
and let the theta coordinates of the level point `ω` of `x` be homogeneous coordinates of the
generic point of `α` for `c ω`. Then at the closed point of `α` the bundles `c` cut out some set `Z`
(`New.Variety.ThetaNull.IsCutOutAt`): in each chart, the ideal of `Z` is cut out by the affine
coordinates there, with ranks `thetaRanks`. Also, their charts cover that point in the pattern of
the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`): for each `s` some `o` puts it
in chart `k` of `c l` whenever `l + k` is `o`, `-o` or `s - o`. -/
lemma exists_isCutOutAt_and_hasPeakCharts {E V : Type} [Field E] [CMBase E] [FinComplexSpace V]
    {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} (x : ThetaTorus D g ℓ V)
    {v : Valuation ℂ NNReal} {ρ : 𝓞 E →+* v.valuationSubring} (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (h_goodAt : D.IsGoodAt (comap ρ (maximalIdeal v.valuationSubring))) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ ω : D.levelTorsion, (c ω).IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α)
      fun j : D.dualTorsion ↦ x.thetaCoord j (x.torsionLift ω)) :
    (∃ Z : Set (D.dualTorsion → ResidueField v.valuationSubring),
      IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) c
        (specMap (residue v.valuationSubring) ≫ α) Z) ∧
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  -- Over the local ring each level point lies in one chart `i ω`. Its transition functions `p ω`
  -- are integral coordinates of the theta vector and reduce to coordinates of the closed point.
  obtain ⟨h_good, hvT⟩ := x.hasGoodReduction_and_val_card_eq_one hρ h_goodAt
  choose i hi using fun ω : D.levelTorsion ↦ (c ω).exists_landsIn α
  let p (ω : D.levelTorsion) (j : D.dualTorsion) : v.valuationSubring :=
    (c ω).transition (i ω) j (.of _) α
  -- the complex point of the arc lands in the chart `i ω`, so its coordinate `i ω` is a unit
  have h_ne (ω : D.levelTorsion) : x.thetaCoord (i ω) (x.torsionLift ω) ≠ 0 :=
    ((hx ω (i ω)).left.mp ((hi ω).comp _)).ne_zero
  have hp (ω : D.levelTorsion) (j : D.dualTorsion) :
      (p ω j : ℂ) = x.thetaCoord j (x.torsionLift ω) / x.thetaCoord (i ω) (x.torsionLift ω) := by
    -- `p ω j`, seen in `ℂ`, is the transition function at the complex point of the arc
    have h_value :
        (c ω).transition (i ω) j (.of ℂ) (specMap v.valuationSubring.subtype ≫ α) = (p ω j : ℂ) :=
      (hc ω).isRegularOn_transition (i ω) j (CommRingCat.ofHom v.valuationSubring.subtype) α (hi ω)
    simp [← h_value, (hx ω (i ω)).right j (h_ne ω).isUnit, div_eq_mul_inv]
  have h_red (ω : D.levelTorsion) :
      (c ω).IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j ↦ residue v.valuationSubring (p ω j) := by
    -- at the closed point the transition functions are the residues of `p ω`
    have h_value (j : D.dualTorsion) : residue v.valuationSubring (p ω j) =
        (c ω).transition (i ω) j (.of _) (specMap (residue v.valuationSubring) ≫ α) :=
      ((hc ω).isRegularOn_transition (i ω) j (CommRingCat.ofHom (residue _)) α (hi ω)).symm
    rw [funext h_value]
    exact (hc ω).isHomogeneousCoords_transition ((hi ω).comp _)
  -- Any theta vector is made integral by dividing by a coordinate `m z` of largest valuation.
  have h_max (z : V) : ∃ m : D.dualTorsion, ∀ t : D.dualTorsion,
    v (x.thetaCoord t z) ≤ v (x.thetaCoord m z) :=
    Finite.exists_max _
  choose m hm using h_max
  -- otherwise every coordinate has valuation at most `v 0 = 0`, so the theta vector is zero
  have hm_ne (z : V) : x.thetaCoord (m z) z ≠ 0 := fun h_zero ↦
    x.thetaCoord_vector_ne_zero z (by simpa [h_zero, funext_iff] using hm z)
  let q (z : V) (j : D.dualTorsion) : v.valuationSubring :=
    ⟨x.thetaCoord j z / x.thetaCoord (m z) z, by simp [div_le_one_of_le₀, hm]⟩
  have hq (z : V) : IsIntegralCoords (fun t : D.dualTorsion ↦ x.thetaCoord t z) (q z) :=
    ⟨x.thetaCoord (m z) z, fun j ↦ rfl, m z, by simp [q, hm_ne]⟩
  have hp_integral (ω : D.levelTorsion) :
      IsIntegralCoords (fun t : D.dualTorsion ↦ x.thetaCoord t (x.torsionLift ω)) (p ω) :=
    ⟨x.thetaCoord (i ω) (x.torsionLift ω), hp ω, i ω, by simp [hp, h_ne]⟩
  exact ⟨⟨_, x.isCutOutAt_reduction residue_surjective h_good hq hp_integral h_red⟩,
    hasPeakCharts_of_hasGoodReduction x h_good hvT i p h_ne hp h_red⟩

end New.Variety.ThetaNull

end
end GRHReadable
end


