-- Prove2me | solution 1 for GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:47.978354+00:00
-- url     : https://prove2.me/submissions/08c0d202-ba1b-4cbb-9a30-080fe7a3531a

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176
import Theorems.hex_7f.hex_ba.Thm_GRHReadable_New_Selmer_exists_traceIdeal_multiplier_eq_sum_det
import Theorems.hex_dd.hex_12.Thm_GRHReadable_New_Selmer_nonempty_characterRows

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

/-- The length of `S` is the sum of its length modulo `T` and the length of `S ⊓ T`. -/
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  -- Additivity of length in `0 → S ⊓ T → S → S ⧸ T → 0`.
  have h_exact : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [exact_iff, ker_mkQ, range_inclusion]
    simp [submoduleOf]
  rw [length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) h_exact, add_comm,
    relLength]
@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

variable [DVR O]

/-! ### Length bounds over a discrete valuation ring -/

/-- Let O be a discrete valuation ring and aO^n ⊆ L ⊆ O^n, a ≠ 0. There are a square matrix M with
rows in L and a submodule S of (O/a)^n whose annihilator in O^n is exactly L, with the valuation of
det M at most the length of S.

It is a consequence of the theorem on elementary divisors. -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      -- (a) the rows of `M` lie in `L`
      (∀ i : n, M i ∈ L) ∧
      -- (b) `L` is the orthogonal of `S`
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      -- (c) the determinant bound
      addVal O (det M) ≤ length O S := by
  -- `L` is free of full rank, so it is the column span of a matrix `M`, and `N * M = a • 1` for
  -- some `N`. Take the matrix `Mᵀ`, and for `S` the image of `Nᵀ` on `n → O ⧸ a`.
  let g : (n → O) →ₗ[O] L := (lsmul O _ a).codRestrict L h_smul
  have hg : Function.Injective g := (lsmul_injective ha).codRestrict h_smul
  have b : (n → O) ≃ₗ[O] L :=
    ofFinrankEq _ _ (L.finrank_le.antisymm' (g.finrank_le_finrank_of_injective hg))
  obtain ⟨M, N, rfl, hNM⟩ : ∃ M N : Matrix n n O, L = M.toLin'.range ∧ N * M = a • 1 := by
    refine ⟨(L.subtype ∘ₗ b).toMatrix', (b.symm ∘ₗ g).toMatrix', by simp [LinearMap.range_comp],
      ext_iff_mulVec.2 fun v ↦ ?_⟩
    -- `g` is multiplication by `a`, with values in `L`.
    have hgb : g (b v : n → O) = a • b v := rfl
    simpa [← toLin'_apply, symm_apply_eq] using hgb
  have hN : N.det ≠ 0 := fun h_zero ↦ by simpa [h_zero, ha, eq_comm] using congrArg det hNM
  let Nt : End O (n → QuotSpan a) := Nᵀ • 1
  have h_pair (v : n → O) (x : n → QuotSpan a) :
      ∑ j, v j • Nt x j = ∑ i, (N *ᵥ v) i • x i := by
    simpa [Nt, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm] using
      Finset.sum_comm
  have h_orth (v : n → O) : v ∈ M.toLin'.range ↔
      ∀ w ∈ Submodule.map Nt ⊤, ∑ j : n, v j • w j = 0 := by
    constructor
    · -- For `v = M *ᵥ t` we get `N *ᵥ v = a • t`, which pairs to zero modulo `a`.
      rintro ⟨t, rfl⟩ _ ⟨x, -, rfl⟩
      simp [h_pair, hNM, smul_mulVec, smul_quot_eq_zero_of_dvd]
    · -- Conversely `a` divides `N *ᵥ v`, say `N *ᵥ v = a • t = N *ᵥ M *ᵥ t`, and `N` is injective.
      intro hv
      have h_dvd : ∀ i : n, a ∣ (N *ᵥ v) i := fun i ↦ by
        have h_sum : ∑ j, (N *ᵥ v) j • (Pi.single i 1 : n → QuotSpan a) j = 0 :=
          (h_pair v _).symm.trans (hv _ (Submodule.mem_map_of_mem mem_top))
        simpa [← Ideal.Quotient.eq_zero_iff_dvd, Algebra.smul_def, Pi.single_apply] using h_sum
      choose t ht using h_dvd
      have h_eq : N *ᵥ (M *ᵥ t) = N *ᵥ v := by simp [funext_iff, ht, hNM, smul_mulVec]
      exact ⟨t, mulVec_injective_of_det_ne_zero hN h_eq⟩
  -- Split the length of `n → O ⧸ a` into image and kernel of `Nᵀ`, then cancel the valuation
  -- of `det N`, which is finite.
  have h_add : addVal O (det Mᵀ) + addVal O N.det ≤
      length O (Submodule.map Nt ⊤) + addVal O N.det :=
    calc addVal O (det Mᵀ) + addVal O N.det = addVal O (det (N * M)) := by simp [add_comm]
      _ = length O (⊤ : Submodule O (n → QuotSpan a)) := by simp [hNM]
      _ = relLength ⊤ Nt.ker + length O ↥(⊤ ⊓ Nt.ker) := (relLength_add_length_inf ⊤ Nt.ker).symm
      _ ≤ length O (Submodule.map Nt ⊤) + addVal O N.det := by
        grw [relLength_ker, length_mono inf_le_right, length_ker_le_addVal_det, det_transpose]
  have h_rows (i : n) : Mᵀ i ∈ M.toLin'.range := ⟨Pi.single i 1, M.mulVec_single_one i⟩
  have h_val : addVal O N.det ≠ ⊤ := mt addVal_eq_top_iff.1 hN
  exact ⟨Mᵀ, Submodule.map Nt ⊤, h_rows, h_orth, (ENat.add_le_add_iff_right h_val).1 h_add⟩

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.BlockFittingBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A matrix of relations with small block determinant valuation

Linear algebra over a discrete valuation ring O (written `DVR O`) with normalized valuation
v = `addVal O` and fraction field K. The valuation of a determinant of relations is bounded by the
length of a module of solutions, taken modulo an element p or in K/O.

* `New.Selmer.exists_rows_addVal_det_le`: let ψ : A → M_d(O) be onto, N an A-submodule of A^ι, p ≠ 0
  and b < v(p). If the vectors modulo p killed by ψ(N) lie in a module of length at most b, then
  some square matrix B with rows in N has v(det ψ(B)) ≤ b, with ψ(B) read as a block matrix.
* `New.Selmer.divQuot`: the map x ↦ x/p from O/p to K/O (`New.Selmer.DivisibleQuot`). For p ≠ 0 it
  is injective with image the p-torsion.
* `New.Selmer.exists_rows_addVal_det_le_of_divisible`: the same bound when the vectors with entries
  in K/O killed by ψ(N) lie in a module of length at most b. It follows from the form modulo p and
  is the form that Ribet's lemma uses.

The idea: as ψ is onto, any d linear forms in the span of the rows of the ψ(t), t ∈ N, are the rows
of one ψ(t). So a basis of this span, divided into groups of d forms, gives B. The length of the
solutions bounds the determinant of such a basis by the duality lemma
`New.exists_matrix_addVal_det_le_length` for lattices in O^n.

## Relation to the literature

General linear algebra over a discrete valuation ring (elementary divisors).
-/

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal _root_.LinearMap

/-- Let O be a discrete valuation ring (`DVR O`) with normalized valuation v = `addVal O`, let
ψ : A → M_d(O) be onto, N an A-submodule of A^ι, p ≠ 0 and b < v(p). Write `QuotSpan p` for O/p,
on whose vectors indexed by d the matrices act by multiplication. If all w in ((O/p)^d)^ι with
∑ j, ψ(t j) • w_j = 0 for every t ∈ N lie in a submodule Z of length at most b, then some square
matrix B with rows in N has v(det ψ(B)) ≤ b, where ψ(B) is read as a block matrix. -/
lemma New.Selmer.exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [DVR O] [Fintype ι]
    [DecidableEq ι] [Ring A] [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {p : O} (hp : p ≠ 0) {b : ℕ∞}
    (hb : b < addVal O p) {Z : Submodule O (ι → d → QuotSpan p)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → QuotSpan p, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  -- Let σ(t) ∈ O^(ι × d) be the sum of the rows of the d × (ι × d) matrix ψ(t). As ψ is onto, σ(N)
  -- is the span of all rows of the ψ(t), t ∈ N. Apply duality to the lattice
  -- L = p·O^(ι × d) + σ(N): there are a matrix M with rows in L and an S with annihilator L and
  -- v(det M) ≤ length S. This S embeds in Z, so v(det M) ≤ b. Modulo p the rows of M, in groups of
  -- d, are the rows of some ψ(B), and b < v(p), so det ψ(B) has the valuation of det M.
  obtain ⟨E, hE : ∀ X : Matrix d d O, ψ (E X) = X⟩ := hψ.hasRightInverse
  let σ : (ι → A) →ₗ[O] (ι × d → O) :=
    .pi fun x : ι × d ↦ ∑ c : d, entryLinearMap O O c x.2 ∘ₗ ψ.toLinearMap ∘ₗ proj x.1
  have σ_apply (s : ι → A) (j : ι) (l : d) : σ s (j, l) = ∑ c : d, ψ (s j) c l := by simp [σ]
  let L : Submodule O (ι × d → O) := range (p • .id) ⊔ (N.restrictScalars O).map σ
  -- The rows of M lie in L, and L is the annihilator of S in O^(ι × d).
  obtain ⟨M, S, M_mem, mem_L, det_le⟩ :=
    exists_matrix_addVal_det_le_length L hp fun v ↦ mem_sup_left ⟨v, rfl⟩
  have S_le : S ≤ Z.map (LinearEquiv.curry O (QuotSpan p) ι d).symm.toLinearMap := by
    refine fun w hw ↦ ⟨fun j l ↦ w (j, l), hZ_mem _ fun s hs ↦ funext fun i ↦ ?_, rfl⟩
    -- Row i of ψ(s) is σ(e • s), with e a preimage of the matrix unit at (i, i).
    let e : A := E (.single i i 1)
    have h_orth : ∑ x : ι × d, σ (e • s) x • w x = 0 :=
      (mem_L _).1 (mem_sup_right (mem_map_of_mem (N.smul_mem e hs))) w hw
    have σ_row (j : ι) (l : d) : σ (e • s) (j, l) = ψ (s j) i l := by
      simp [e, σ_apply, hE, mul_apply, Matrix.single_apply, ite_and]
    simpa [σ_row, sum_prod_type] using h_orth
  have det_M : addVal O M.det ≤ b := by grw [det_le, length_le_of_le_map _ Z S_le, hZ]
  have M_row (k : ι) (c : d) : ∃ u : ι × d → O, ∃ s ∈ N, p • u + σ s = M (k, c) := by
    simpa [L, mem_sup] using M_mem (k, c)
  choose u t t_mem M_eq using M_row
  -- The matrix with ones in row c puts σ(t k c) into row c, so row (k, c) of ψ(B) is σ(t k c).
  let B : Matrix ι ι A := of fun k : ι ↦ ∑ c : d, E (updateRow 0 c 1) • t k c
  refine ⟨B, fun k ↦ N.sum_mem fun c _ ↦ N.smul_mem _ (t_mem k c), ?_⟩
  set ψB : Matrix (ι × d) (ι × d) O := comp ι ι d d O (B.map ψ)
  have B_apply (k j : ι) (c l : d) : ψB (k, c) (j, l) = σ (t k c) (j, l) := by
    simp [ψB, B, σ_apply, hE, mul_apply, Matrix.sum_apply, updateRow_apply]
  have congr_p : p ∣ ψB.det - M.det := by
    rw [← Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero, RingHom.map_det, RingHom.map_det]
    congr 1
    ext ⟨k, c⟩ ⟨j, l⟩
    simp [B_apply, ← M_eq]
  have h_lt : addVal O M.det < addVal O (ψB.det - M.det) :=
    det_M.trans_lt (hb.trans_le (addVal_le_iff_dvd.2 congr_p))
  rwa [AddValuation.map_eq_of_lt_sub _ h_lt]

namespace New.Selmer

variable {O : Type} [CommRing O] [DVR O]

lemma divQuot_mk (a t : O) : divQuot a (Ideal.Quotient.mk _ t) =
    Submodule.Quotient.mk (t • (algebraMap O (FractionRing O) a)⁻¹) := rfl

lemma divQuot_injective {a : O} (ha : a ≠ 0) : Function.Injective (divQuot a) := by
  rw [injective_iff_map_eq_zero, Ideal.Quotient.mk_surjective.forall]
  intro t ht
  rw [divQuot_mk, Submodule.Quotient.mk_eq_zero, mem_one] at ht
  obtain ⟨s, hs⟩ := ht -- s = t/a in K
  refine (Ideal.Quotient.eq_zero_iff_dvd ..).2 ⟨s, IsFractionRing.injective O (FractionRing O) ?_⟩
  simp [map_mul, hs, ha, Algebra.smul_def, mul_left_comm (algebraMap O (FractionRing O) a)]

/-- Let O be a discrete valuation ring with normalized valuation v = `addVal O` and fraction field
K, and write `DivisibleQuot O` for K/O. Let ψ : A → M_d(O) be onto and N an A-submodule of A^ι.
If all w in ((K/O)^d)^ι with ∑ j, ψ(t j) • w_j = 0 for every t ∈ N lie in a submodule Z of length
at most b, then some square matrix B with rows in N has v(det ψ(B)) ≤ b, where ψ(B) is read as a
block matrix. A matrix acts on (K/O)^d by multiplication. -/
lemma exists_rows_addVal_det_le_of_divisible {ι A d : Type} [Fintype ι] [DecidableEq ι] [Ring A]
    [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → DivisibleQuot O)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → DivisibleQuot O, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  -- Take `p = ϖ ^ (b + 1)`. Division by `p` embeds the vectors modulo `p` killed by `N` in `Z`.
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  let p : O := ϖ ^ (b + 1)
  have hp : p ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have hb : (b : ℕ∞) < addVal O p := by simp [p, hϖ, ENat.lt_natCast_add_one_iff]
  let E : (ι → d → QuotSpan p) →ₗ[O] (ι → d → DivisibleQuot O) :=
    ((divQuot p).compLeft d).compLeft ι
  have hE : Function.Injective E := (divQuot_injective hp).comp_left.comp_left
  have h_length : length O (Z.comap E) ≤ length O Z :=
    length_le_of_injective (E.restrict fun _ hw ↦ hw) fun _ _ h ↦
      Subtype.ext (hE (congrArg Subtype.val h))
  refine exists_rows_addVal_det_le ψ hψ N hp hb (h_length.trans hZ) fun w hw ↦
    hZ_mem (E w) fun t ht ↦ ?_
  have h_comm (j : ι) : ψ (t j) • E w j = (divQuot p).compLeft d (ψ (t j) • w j) :=
    funext fun l ↦ by simp [E, map_sum, map_smul]
  simp only [h_comm, ← map_sum, hw t ht, map_zero]

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.Eigenvalues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenvalues: traces of powers, common eigenvectors, Amitsur's theorem, Sylvester's law

This file collects linear algebra on eigenvalues and characteristic polynomials. It expresses traces
of powers and determinants such as `det (1 - c N)` through the roots of the characteristic
polynomial.

## Main definitions and results

* `New.exists_eigenvector_of_commute`: common eigenvectors of endomorphisms that preserve a
  finite-dimensional subspace `S` and commute on it, over an algebraically closed field.
* `New.exists_eigenvector_of_trace_mul_eq`: if twisted traces of a commuting family `A'` are
  proportional to traces of a commuting family `A`, a generalised eigensystem of `A` on which one
  operator has non-zero trace extends to an eigensystem of `A'` that is invariant under the twist.
* `New.amitsur_charpoly_mem_of_span` (Amitsur): for an algebra map to matrices, it suffices to check
  on a spanning set that the coefficients of the characteristic polynomials lie in the base ring.
  The proof works with det (1 - t ρ(w)) modulo a power of t and factors 1 - t ρ(w) step by step.
* `New.isConj_diagonal_of_isRoot_charpoly`: a complex square matrix whose characteristic polynomial
  vanishes at pairwise distinct numbers x_i, one for each index i, is conjugate to the diagonal
  matrix with entries x_i.
* `New.sylvester_law_of_inertia`: Sylvester's law of inertia for sign matrices.

## Relation to the literature

Known result: Amitsur's theorem that integral characteristic polynomials on a spanning set give them
on the whole algebra. It is a consequence of Amitsur's formula for the characteristic polynomial of
a sum of matrices. Source: S. A. Amitsur, On the characteristic polynomial of a sum of matrices,
Linear and Multilinear Algebra 8 (1980), no. 3, 177-182; G. Chenevier, The p-adic analytic space of
pseudocharacters of a profinite group and pseudorepresentations over arbitrary rings, LMS Lecture
Note Ser. 414 (2014), (1.5).
-/

/-! ## Traces of powers as power sums of eigenvalues -/

/-! ## The trace of an idempotent matrix -/

/-! ## Sorting by adjacent swaps and common eigenvectors -/

/-! ## Eigensystems from a twisted trace identity -/

/-!
## Amitsur's theorem on integral characteristic polynomials

Let ρ be a B-algebra map from a ring Λ to n × n matrices over a commutative B-algebra A. The
question is when the characteristic polynomials of the ρ(w) have coefficients in the image of B, the
range of `algebraMap B A`.
-/

namespace New

variable {B A n Λ : Type*} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A]
  [Ring Λ] [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A)

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Submodule _root_.AdjoinRoot _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Algebra _root_.GRHReadable.Function _root_.Function

/-- Let ρ be a B-algebra map from Λ to square matrices over a commutative B-algebra A. If all
characteristic polynomials of the ρ(w) have coefficients in the image of B, then for each w there
are F in B with det ρ(w) = F and v in Λ with ρ(v) ρ(w) = ρ(w) ρ(v) = F • 1.

This is a consequence of the Cayley–Hamilton theorem for ρ(w): when the characteristic polynomial
has coefficients from B, the determinant of ρ(w) is ρ(v) ρ(w) with v in Λ. -/
lemma exists_adjugate_of_charpoly_mem
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) (w : Λ) :
    ∃ (v : Λ) (F : B), (ρ w).det = algebraMap B A F ∧ ρ v * ρ w = F • 1 ∧ ρ w * ρ v = F • 1 := by
  -- Let `Q` over `B` lift the characteristic polynomial of `ρ (-w)`, and write
  -- `Q = divX Q * X + C (Q.coeff 0)`. Then `Q.coeff 0` maps to `det (ρ w)`, and by Cayley–Hamilton
  -- `divX Q` at `-w` is the required adjugate.
  obtain ⟨Q, hQ⟩ : ∃ Q : B[X], Q.map (algebraMap B A) = (ρ (-w)).charpoly :=
    (lifts_iff_coeff_lifts _).2 (h_coeff (-w))
  let v : Λ := Q.divX.aeval (-w)
  have det_eq : (ρ w).det = algebraMap B A (Q.coeff 0) := by
    simpa [eval_charpoly, eval_map] using congrArg (Polynomial.eval 0) hQ.symm
  have cayley_hamilton : ρ v * ρ w = Q.coeff 0 • 1 := by
    have vanish : aeval (ρ (-w)) ((Q.divX * X + C (Q.coeff 0)).map (algebraMap B A)) = 0 := by
      rw [Q.divX_mul_X_add, hQ, aeval_self_charpoly]
    simpa [v, ← aeval_algHom_apply, neg_add_eq_zero, algebraMap_eq_smul_one] using vanish
  have comm : ρ w * ρ v = ρ v * ρ w := by
    simpa [v, ← aeval_algHom_apply] using congrArg (aeval (-ρ w)) (X_mul (p := Q.divX))
  exact ⟨v, Q.coeff 0, det_eq, cayley_hamilton, comm.trans cayley_hamilton⟩

/-- Amitsur's theorem. Let ρ be a B-algebra map from Λ to square matrices over a commutative
B-algebra A. If Λ is spanned over B by the elements s for which the characteristic polynomial of
ρ(s) has all coefficients in the image of B in A, then every w in Λ has this property. -/
lemma amitsur_charpoly_mem_of_span
    (hρ : span B {s : Λ | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range} = ⊤) (w : Λ)
    (k : ℕ) : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by
  -- Work modulo `t ^ e = 0` over `R = B[t]`, the image of `B[X]` in `A[X] / X ^ e`. By descending
  -- induction on `j`, adding `t ^ j • γ` to `β` keeps `det (1 - t • f β)` in `R`. So
  -- `det (1 - t • ρ w)`, the reversed characteristic polynomial at `t`, lies in `R`.
  -- The `k`-th coefficient sits in degree `e - 1` of the reversed polynomial.
  let e : ℕ := revAt (ρ w).charpoly.natDegree k + 1
  let R : Subalgebra B (AdjoinRoot (X ^ e : A[X])) := (aeval (root (X ^ e : A[X]))).range
  let t : R := ⟨aeval (root (X ^ e : A[X])) (X : B[X]), X, rfl⟩
  -- `f` is the extension of `ρ` to `R ⊗ Λ`.
  let f : TensorProduct B R Λ →ₐ[R] Matrix n n (AdjoinRoot (X ^ e : A[X])) :=
    ((ofAlgHom B (X ^ e : A[X])).mapMatrix.comp ρ).liftEquiv B R _ _
  have det_eq (s : Λ) (c : R) :
      det (1 - c • f (1 ⊗ₜ s)) = (ρ s).charpoly.reverse.aeval (c : AdjoinRoot (X ^ e : A[X])) := by
    simp [f, reverse_charpoly, charpolyRev, AlgHom.map_det, R.smul_def, map_sub, Matrix.map_smul',
      comp_def]
  let S : Set Λ := {s | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range}
  have det_mem (s : Λ) (hs : s ∈ S) (c : R) : det (1 - c • f (1 ⊗ₜ s)) ∈ R := by
    obtain ⟨y, hy⟩ : ∃ y : B[X], y.map (algebraMap B A) = (ρ s).charpoly :=
      (lifts_iff_coeff_lifts _).2 hs
    simp [det_eq, reverse, ← hy, reflect_map]
  -- The tensors `1 ⊗ₜ s`, `s ∈ S`, span `R ⊗ Λ` over `R`.
  have mem_span (γ : TensorProduct B R Λ) : γ ∈ span R (TensorProduct.mk B R Λ 1 '' S) := by
    simp [← baseChange_span, show span B S = ⊤ from hρ]
  have stable (j : ℕ) (hj : j ≤ e) (γ β : TensorProduct B R Λ) :
      det (1 - t • f β) ∈ R → det (1 - t • f (β + t ^ j • γ)) ∈ R := by
    induction hj using Nat.decreasingInduction generalizing γ β with
    | self =>
      have t_pow : t ^ e = 0 := Subtype.ext (by simp [t, ← mk_X, ← map_pow])
      simp [t_pow]
    | of_succ j _ ih =>
      induction mem_span γ using closure_induction generalizing β with
      | zero => simp
      | add γ γ' _ _ ih_γ ih_γ' =>
        intro hβ
        simpa [smul_add, ← add_assoc] using ih_γ' _ (ih_γ β hβ)
      | smul_mem c x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        intro hβ
        -- Multiplying by `1 - t ^ (j + 1) • c • s` adds `t ^ j • c • s` to `β`, up to the error
        -- `t ^ (j + 1) • δ`, which the induction hypothesis removes.
        let δ : TensorProduct B R Λ := c • β * 1 ⊗ₜ s
        let β' : TensorProduct B R Λ := β + t ^ j • c • (1 : R) ⊗ₜ[B] s - t ^ (j + 1) • δ
        have factor : 1 - t • f β' = (1 - t • f β) * (1 - (t ^ (j + 1) * c) • f (1 ⊗ₜ s)) := by
          simp only [β', δ, map_sub, map_add, map_smul, map_mul, sub_mul, mul_sub, mul_one, one_mul,
            smul_mul_assoc, mul_smul_comm]
          module
        have h_mem : det (1 - t • f β') ∈ R := by
          rw [factor, det_mul]
          exact mul_mem hβ (det_mem s hs _)
        simpa [β'] using ih δ β' h_mem
  -- The case `j = 0`, `β = 0`: `det (1 - t • ρ w)` is the value at `t` of some `q : B[X]`.
  obtain ⟨q, hq⟩ : det (1 - t • f (0 + t ^ 0 • (1 : R) ⊗ₜ[B] w)) ∈ R :=
    stable 0 e.zero_le (1 ⊗ₜ w) 0 (by simp)
  -- `q` agrees with the reversed characteristic polynomial in all degrees below `e`.
  have h_agree : ∀ d < e,
      algebraMap B A (q.coeff d) = (ρ w).charpoly.coeff (revAt (ρ w).charpoly.natDegree d) := by
    simpa [aeval_eq_of_algebra, det_eq, t, X_pow_dvd_iff, sub_eq_zero, coeff_reverse] using hq
  exact ⟨q.coeff (e - 1), by simpa [e] using h_agree (e - 1) (Nat.lt_succ_self _)⟩

end New

/-!
## Diagonalisation and Sylvester's law of inertia

Linear algebra over ℂ for square matrices indexed by a finite type n.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.FittingBlock
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Modules of functions, Fitting ideals and trace ideals for Ribet's method

This file bounds Fitting ideals of modules `R^s / N` over `R = O[X j]`, `O` a discrete valuation
ring, through modules of functions, and states the conditions on traces and on common Ribet
elements. Each index `j : J` carries two pairs `τ j`, `τ' j` and `φ j`, `φ' j` of elements of `G`.
In the application `τ' j` is the inverse of the conjugate of `τ j`, so that `c (τ j) - c (τ' j)`
is the value at `τ j` of the sum of a cocycle `c` and its conjugate, an even class; likewise for
`φ`. The file also gives the linear algebra for several characters and for the main summand.

## Main definitions and results

* `New.Selmer.HasTriangleCost`, `New.Selmer.exists_mul_prod_X_mem_fittingIdeal`: if the module of
  functions `New.Selmer.formsMod` attached to `N ⊆ R^s`, `R = O[X j]`, satisfies a triangular
  condition along a finite set `I` of indices and a bound on lengths, then the Fitting ideal of
  `R^s / N` contains `∏ j ∈ I, X j` times a polynomial whose constant coefficient has bounded
  valuation.
* `New.Selmer.IsTraceIdeal`: an algebra `S` of families of polynomials in variables `X j` holds the
  characteristic polynomials, and an `S`-submodule `𝒥` holds the traces of given relations.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.formsMod Φ z N p`: the functions `g ↦ Ψ (z g)` on `G`, where `Ψ : O^n → O / p` runs
  over the `O`-linear maps that vanish on `Φ⁻¹ N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice
open _root_.Finsupp (linearCombination)
open _root_.MvPolynomial hiding X C aeval eval funext comap ext

section Definitions

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  {S : Subalgebra O (Y → MvPolynomial J L)}

variable [Group G] (u : Y → G →* Matrix σ σ O) (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Membership in `ribetCocyclesVanishingOn`, clause by clause: `c` lies in
`ribetCocyclesVanishingOn u ρ B T γ` iff `c` lies in `ribetCocyclesIn u ρ B`, `c g = 0` for all
`g ∈ T`, and `c γ = 0`. -/
lemma mem_ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r] {ρ : G →* Matrix r r O}
    {B : Type} [AddCommGroup B] [Module O B] {T : Set G} {γ : G} {c : G → r → B} :
    c ∈ ribetCocyclesVanishingOn u ρ B T γ ↔
      c ∈ ribetCocyclesIn u ρ B ∧ (∀ g ∈ T, c g = 0) ∧ c γ = 0 :=
  by simp only [ribetCocyclesVanishingOn, Submodule.mem_inf, Submodule.mem_pi, Pi.bot_apply,
    Submodule.mem_bot, LinearMap.mem_ker, LinearMap.proj_apply, and_assoc]

end Definitions

-- The coefficientwise map makes `MvPolynomial J L` an algebra over `MvPolynomial J O`.
attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- If each of finitely many `ψ x` kills an element on which all characters `η e` are `1`, then one
such element is killed by all `ψ x`. -/
lemma exists_forall_eq_one_and_forall_eq_zero {Λ A B E I : Type} [CommRing Λ] [Ring A] [Ring B]
    [Algebra Λ A] [Algebra Λ B] [Fintype I] (η : E → A →ₐ[Λ] Λ) (ψ : I → A →ₐ[Λ] B)
    (h_each : ∀ x : I, ∃ k : A, (∀ e : E, η e k = 1) ∧ ψ x k = 0) :
    ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x : I, ψ x k = 0 := by
  classical
  suffices ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x ∈ univ, ψ x k = 0 by simpa
  -- Multiply the given elements.
  induction (univ : Finset I) using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s _ ih =>
    obtain ⟨k, hkη, hkψ⟩ : ∃ k : A, (∀ e : E, η e k = 1) ∧ ∀ x' ∈ s, ψ x' k = 0 := ih
    obtain ⟨k', hk'η, hk'ψ⟩ : ∃ k' : A, (∀ e : E, η e k' = 1) ∧ ψ x k' = 0 := h_each x
    exact ⟨k * k', by simp [hkη, hk'η], by simp +contextual [hkψ, hk'ψ]⟩

/-- Let `η k` be finitely many characters of `A` and `a : A`. If `c` is a multiple of the product of
the differences `η e a - η k a` over `k ≠ e`, then some element of `A` is `c` on the character `η e`
and `0` on the other characters. -/
lemma exists_apply_eq_ite_of_prod_dvd {Λ A E : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype E] [DecidableEq E] (η : E → A →ₐ[Λ] Λ) (a : A) {e : E} {c : Λ}
    (hc : ∏ k ∈ ({e}ᶜ : Finset E), (η e a - η k a) ∣ c) :
    ∃ q : A, ∀ e' : E, η e' q = if e' = e then c else 0 := by
  obtain ⟨w, rfl⟩ : ∃ w : Λ, c = (∏ k ∈ {e}ᶜ, (η e a - η k a)) * w := hc
  let P : Λ[X] := ∏ k ∈ {e}ᶜ, (X - Polynomial.C (η k a))
  refine ⟨w • aeval a P, fun e' ↦ ?_⟩
  have h_value : η e' (w • aeval a P) = w * ∏ k ∈ {e}ᶜ, (η e' a - η k a) := by
    rw [map_smul, ← aeval_algHom_apply]
    simp [P]
  rw [h_value]
  split_ifs with he
  · rw [he, mul_comm]
  · rw [prod_eq_zero (i := e') (by simpa using he) (sub_self _), mul_zero]

/-- A polynomial lies in `nonDivisorIdeal O J` if and only if none of its monomials divides
`∏ X j`. -/
lemma mem_nonDivisorIdeal [Fintype J] {f : MvPolynomial J O} :
    f ∈ nonDivisorIdeal O J ↔ ∀ d ∈ f.support, ¬d ≤ ∑ j : J, Finsupp.single j 1 :=
  Iff.rfl

/-- Let the variables `X j` of polynomials over the commutative ring `O` be indexed by a finite
linear order `J`, and let `ty : J →o Fin t` be a monotone map that gives each variable a type.
Suppose that `d e` is `Γ e * ∏ j with ty j = e, X j` up to an error `ζ e` that
`∏ j with ty j < e, X j` multiplies into `nonDivisorIdeal O J`, the ideal spanned by the monomials
that do not divide `∏ X j`. Then `F * ∏ d e` has no monomial properly dividing `∏ X j`, and the
coefficient of `∏ X j` is the constant term of `F * ∏ Γ e`. -/
lemma coeff_mul_prod_of_mem_colon [Fintype J] [LinearOrder J] {t : ℕ} (ty : J →o Fin t)
    {d ζ Γ : Fin t → MvPolynomial J O}
    (hζ : ∀ e : Fin t, ζ e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j})
    (hdζ : ∀ e : Fin t, d e + ζ e = Γ e * ∏ j : J with ty j = e, MvPolynomial.X j)
    (F : MvPolynomial J O) {i : J →₀ ℕ} (hi : i ≤ ∑ j : J, Finsupp.single j 1) :
    (F * ∏ e : Fin t, d e).coeff i =
      if ∑ j : J, Finsupp.single j 1 = i then constantCoeff (F * ∏ e : Fin t, Γ e) else 0 := by
  set 𝔫 : Ideal (MvPolynomial J O) := nonDivisorIdeal O J
  let error : MvPolynomial J O :=
    ∑ e : Fin t, ζ e * (∏ k : Fin t with k < e, (d k + ζ k)) * ∏ k : Fin t with e < k, d k
  -- The factor `∏ k < e, (d k + ζ k)` is a multiple of `∏ j with ty j < e, X j`, which
  -- multiplies `ζ e` into `𝔫`.
  have h_dvd (e : Fin t) :
      ∏ j : J with ty j < e, MvPolynomial.X j ∣ ∏ k : Fin t with k < e, (d k + ζ k) := by
    simp [hdζ, prod_fiberwise_eq_prod_filter, prod_mul_distrib]
  have h_error : error ∈ 𝔫 := by
    refine sum_mem fun e _ ↦ 𝔫.mem_of_dvd ?_ (mem_colon_singleton.1 (hζ e))
    exact (mul_dvd_mul_left (ζ e) (h_dvd e)).mul_right _
  have h_prod : ∏ e : Fin t, d e = ∏ e : Fin t, (d e + ζ e) - error :=
    eq_sub_of_add_eq (prod_add_ordered univ d ζ).symm
  have h_zero : (F * error).coeff i = 0 :=
    notMem_support_iff.1 fun h ↦ mem_nonDivisorIdeal.1 (𝔫.mul_mem_left F h_error) i h hi
  have h_main : F * ∏ e : Fin t, (d e + ζ e) =
      (F * ∏ e : Fin t, Γ e) * monomial (∑ j : J, Finsupp.single j 1) 1 := by
    simp [hdζ, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one, prod_mul_distrib]
  rw [h_prod, mul_sub, MvPolynomial.coeff_sub, h_zero, sub_zero, h_main, coeff_mul_monomial']
  simp +contextual [hi.ge_iff_eq', ← constantCoeff_eq]

/-- Rows with a determinant of bounded valuation under a representation `ρ` whose matrices span. Let
`O` be a discrete valuation ring and `u x` (`x : Y`) matrix representations of `G` over `O`. Let
`ψ₀` be a representation of `A` by matrices over `O` that is `ρ` on the group elements `ofGroup g`,
and let `v` send vectors over `O` to rows over `A`, with `ψ₀ (v m j) = m j • 1`. Let `N` be a module
of rows that holds, for the vectors `z g`, the cocycle rule, the equations `z (gen i) = eᵢ`, the
linear relations among the families `(u x g - 1)_x`, and, through `ψ₀`, the equations `z (τ k) = 0`
and `z γ = 0`. If the cocycles of `ρ` with values in `DivisibleQuot O = Frac(O) / O` that obey those
linear relations and vanish at the `τ k` and at `γ` have length at most `b₀`, then for some square
matrix `B₀` with rows in `N` the determinant of the block matrix `ψ₀(B₀)` has valuation at most
`b₀`. -/
lemma exists_block_rows (u : Y → G →* Matrix σ σ O) [DVR O] {r ι A K : Type} [Fintype r]
    [DecidableEq r] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A]
    (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤) (ψ₀ : A →ₐ[O] Matrix r r O)
    (ofGroup : G →* A) (hψ₀ : ∀ g : G, ψ₀ (ofGroup g) = ρ g) (v : (ι → O) →ₗ[O] ι → A)
    (hψ₀v : ∀ (m : ι → O) (j : ι), ψ₀ (v m j) = m j • 1) (gen : ι → G) (z : G → ι → O)
    (N : Submodule A (ι → A)) (τ : K → G) (γ : G) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀)
    (h_cocycle : ∀ g h : G, v (z (g * h) - z g) - ofGroup g • v (z h) ∈ N)
    (h_gen : ∀ i : ι, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      v (linearCombination O z θ) ∈ N)
    (h_τ : ∀ k : K, ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z (τ k)) j))
    (h_γ : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z γ) j)) :
    ∃ B₀ : Matrix ι ι A,
      (∀ i : ι, B₀ i ∈ N) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map ψ₀)).det ≤ b₀ := by
  -- A vector `w` with entries in `Frac(O) / O` that `ψ₀ N` kills is `Ψ ∘ z` on the generators, for
  -- the form `Ψ` that `w` defines, and `Ψ ∘ z` is a cocycle in the module `V` of `hb₀`.
  let V : Submodule O (G → r → DivisibleQuot O) :=
    ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ
  have h_span_le : span O (Set.range ρ) ≤ LinearMap.range ψ₀.toLinearMap := by
    simp [span_le, ← hψ₀, Set.subset_def]
  have h_surj : Function.Surjective ψ₀ :=
    ψ₀.toLinearMap.range_eq_top.1 (eq_top_mono h_span_le hρ_span)
  have h_length : length O (V.map (LinearMap.funLeft O (r → DivisibleQuot O) gen)) ≤ b₀ :=
    (length_le_of_le_map _ V le_rfl).trans hb₀
  refine exists_rows_addVal_det_le_of_divisible ψ₀ h_surj N h_length fun w hw ↦ ?_
  let Ψ : (ι → O) →ₗ[O] r → DivisibleQuot O := Fintype.linearCombination O w
  have hΨ (m : ι → O) : ∑ j : ι, ψ₀ (v m j) • w j = Ψ m := by
    simp [Ψ, hψ₀v, Fintype.linearCombination]
  -- A row in `N` with the image of `v m` under `ψ₀` gives `Ψ m = 0`.
  have h_zero (m : ι → O) (h_row : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v m j)) : Ψ m = 0 := by
    obtain ⟨t, ht, ht_eq⟩ := h_row
    simpa [ht_eq, hΨ] using hw t ht
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + ρ g • Ψ (z h) := by
    simpa [hΨ, hψ₀, mul_smul, ← smul_sum, sub_smul, sub_eq_iff_eq_add'] using hw _ (h_cocycle g h)
  have h_gen_eq (i : ι) : Ψ (z (gen i)) = w i := by
    simpa [hΨ, sub_smul, Pi.single_apply, sub_eq_iff_eq_add'] using hw _ (h_gen i)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination, ← hΨ]
    exact hw _ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocyclesIn u ρ (DivisibleQuot O) :=
    ⟨mem_obeying_cocycleRelations.2 h_coc, h_rel_eq⟩
  have h_mem : Ψ ∘ z ∈ V :=
    (mem_ribetCocyclesVanishingOn u).2
      ⟨h_obey, Set.forall_mem_range.2 fun k ↦ h_zero _ (h_τ k), h_zero _ h_γ⟩
  exact mem_map.2 ⟨Ψ ∘ z, h_mem, funext h_gen_eq⟩

end SmallLemmas

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMatrices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied rows and the matrices of Ribet's method to first order

This file sets up Ribet's method to first order: the action of `O[X j][G]` through representations
and characters, the tie ideal and the tied rows. It then finds matrices of tied rows with bounded
determinant on the main summand, and matrices of tied rows that serve all characters at once
through Fitting ideals.

## Main definitions and results

* `New.Selmer.tieIdeal`, `New.Selmer.tiedRows`: the left ideal of `O[X j][G]` spanned by what every
  `u x` kills, `p I`, the relations that tie `τ k` to `φ k`, and `I ρ₀`, with `I` the augmentation
  ideal; and the rows whose element lies in it. The actions are `polyAction` and `polyChar`; the
  relations are `coordRows_cocycle_mem_tiedRows` and the lemmas after it.
* `New.Selmer.exists_tiedRows_addVal_det_le`: the main summand, for the tied rows: matrices of
  tied rows whose determinant on the block is bounded by the length of a module of cocycles.
* `New.Selmer.nonempty_characterRows`: matrices of tied rows that serve all characters at once.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.IsCharacterCocycle` (`FittingBlock`): a cocycle `c : G → O / p` for the character
  `χ` that obeys the linear relations among the `(u x g - 1)_x` and vanishes at the `δ v`; if
  `c γ = 0`, then every `χ g - 1` kills `c a`.
* `New.Selmer.IsDetectedBy` (`FittingBlock`): an element of the module that vanishes on `s` is zero.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

/-! ### The set-up of Ribet's method to first order

The group algebra `Λ[G]`, `Λ = O[X j]`, acts through every representation and character over `O`
(`polyAction`, `polyChar`). -/

section SetUp

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The element `c g` of `O[X j][G]` acts by `c` times the matrix `ρ g`. -/
lemma polyAction_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O) (g : G)
    (c : MvPolynomial J O) :
    polyAction J ρ (MonoidAlgebra.single g c) =
      c • (Algebra.ofId O (MvPolynomial J O)).mapMatrix (ρ g) := by
  simp [polyAction]

/-- The element `c g` of `O[X j][G]` acts by `c * ξ g`. -/
lemma polyChar_single (ξ : G →* O) (g : G) (c : MvPolynomial J O) :
    polyChar J ξ (MonoidAlgebra.single g c) = c * .C (ξ g) := by
  simp [polyChar]

/-- The entry `i` of the row of `m` is `m i` times the unit of `O[X j][G]`. -/
lemma coordRows_apply {ι : Type} (m : ι → O) (i : ι) :
    coordRows J ι m i = m i • (1 : (MvPolynomial J O)[G]) :=
  rfl

/-- At `X j = 0` the group element `g` acts as the matrix `ρ g`. -/
lemma polyActionAtZero_single {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (g : G) :
    polyActionAtZero J ρ (MonoidAlgebra.single g 1) = ρ g := by
  ext i j
  simp [polyActionAtZero, polyAction_single]

/-- At `X j = 0` every multiple of a variable `X j` acts as zero. -/
lemma polyActionAtZero_X_smul {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (j : J) (c : (MvPolynomial J O)[G]) :
    polyActionAtZero J ρ ((MvPolynomial.X j : MvPolynomial J O) • c) = 0 := by
  simp [polyActionAtZero, Matrix.map_smul']

/-- With all variables set to `0`, the entry `j` of the row of `m` acts as the scalar matrix
`m j`. -/
lemma polyActionAtZero_coordRows {n ι : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n O)
    (m : ι → O) (j : ι) :
    polyActionAtZero J ρ (coordRows J ι m j) = m j • 1 := by
  rw [coordRows_apply, map_smul, map_one]

lemma rowValue_apply {ι : Type} [Fintype ι] (gen : ι → G) (r : ι → (MvPolynomial J O)[G]) :
    rowValue J gen r = ∑ i : ι, r i * (MonoidAlgebra.single (gen i) 1 - 1) :=
  rfl

/-- What every `u x` kills lies in the tie ideal. -/
lemma ker_le_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} :
    (⨅ x : Y, RingHom.ker (polyAction J (u x))) ≤ tieIdeal u p τ φ ε ρ₀ :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

/-- The tie `τ k - 1 - X j * (ε j)(φ k) * (φ k - 1)` of index `k = (j, b)` lies in the tie
ideal. -/
lemma tie_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    (k : J × Bool) :
    MonoidAlgebra.single (τ k) 1 - 1 - (MvPolynomial.X k.1 : MvPolynomial J O) •
      (aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) *
        (MonoidAlgebra.single (φ k) 1 - 1)) ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_left (mem_sup_right (subset_span ⟨k, rfl⟩))

/-- For `r` in the augmentation ideal, `r ρ₀` lies in the tie ideal. -/
lemma mul_mem_tieIdeal {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}
    {r : (MvPolynomial J O)[G]} (hr : r ∈ augmentationIdeal (O := O) (G := G) J) :
    r * ρ₀ ∈ tieIdeal u p τ φ ε ρ₀ :=
  mem_sup_right (mem_map_of_mem hr)

lemma mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {p : O} {τ φ : J × Bool → G}
    {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]} {r : ι → (MvPolynomial J O)[G]} :
    r ∈ tiedRows u gen p τ φ ε ρ₀ ↔ rowValue J gen r ∈ tieIdeal u p τ φ ε ρ₀ :=
  Iff.rfl

end SetUp

section TiedRows

variable {O Y G J σ : Type} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G]
  (u : Y → G →* Matrix σ σ O)

variable {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} {p : O} {τ φ : J × Bool → G}
  {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- Under `u x`, the element `∑ m i (gen i - 1)` of the row of a vector `m` over `O` acts as the
combination of the matrices `u x (gen i) - 1` with coefficients `m i`. -/
lemma polyAction_rowValue_coordRows (x : Y) (m : ι → O) :
    polyAction J (u x) (rowValue J gen (coordRows J ι m)) =
      (Algebra.ofId O (MvPolynomial J O)).mapMatrix
        (Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1) m x) := by
  rw [rowValue_apply, Fintype.linearCombination_apply, Finset.sum_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coordRows_apply, smul_one_mul, AlgHom.map_smul_of_tower, Pi.smul_apply, map_smul,
    map_sub, map_one, polyAction_single, one_smul]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1`, then the element of the
row of `z g` acts under `u x` as `g - 1`. -/
lemma polyAction_rowValue_coordRows_of_areCoordinates (hz : AreCoordinates u gen z) (x : Y)
    (g : G) :
    polyAction J (u x) (rowValue J gen (coordRows J ι (z g))) =
      polyAction J (u x) (MonoidAlgebra.single g 1) - 1 := by
  simp only [polyAction_rowValue_coordRows, hz g, polyAction_single, one_smul, map_sub, map_one]

/-- A row whose element `∑ r i (gen i - 1)` is killed by every `u x` is tied, that is, its element
lies in the tie ideal. -/
lemma mem_tiedRows_of_forall_eq_zero {r : ι → (MvPolynomial J O)[G]}
    (h_zero : ∀ x : Y, polyAction J (u x) (rowValue J gen r) = 0) :
    r ∈ tiedRows u gen p τ φ ε ρ₀ :=
  (mem_tiedRows u).2
    (ker_le_tieIdeal u ((Submodule.mem_iInf _).2 fun x ↦ RingHom.mem_ker.2 (h_zero x)))

/-- The cocycle rule. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Then the row of
`z (g h) - z g` minus `g` times the row of `z h` is tied, as every `u x` kills its element. -/
lemma coordRows_cocycle_mem_tiedRows (hz : AreCoordinates u gen z) (g h : G) :
    coordRows J ι (z (g * h) - z g) -
      MonoidAlgebra.single g (1 : MvPolynomial J O) • coordRows J ι (z h) ∈
      tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  -- The element acts as `(g h - 1) - (g - 1) - g (h - 1) = 0`.
  have h_mul : polyAction J (u x) (MonoidAlgebra.single (g * h) 1) =
      polyAction J (u x) (MonoidAlgebra.single g 1) *
        polyAction J (u x) (MonoidAlgebra.single h 1) := by
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_mul, mul_sub]

/-- If the `z g` are coordinates of the `u · g - 1` (`hz`), then the row `coordRows J ι (z (gen i))`
minus the unit vector `i` is tied: it lies in `tiedRows u gen p τ φ ε ρ₀`, so its element
`∑ r i (gen i - 1)` lies in the tie ideal. -/
lemma coordRows_gen_sub_single_mem_tiedRows [DecidableEq ι] (hz : AreCoordinates u gen z) (i : ι) :
    coordRows J ι (z (gen i)) - Pi.single i 1 ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_unit : rowValue (O := O) J gen (Pi.single i 1) = MonoidAlgebra.single (gen i) 1 - 1 := by
    simp [rowValue]
  simp [polyAction_rowValue_coordRows_of_areCoordinates u hz, h_unit]

/-- If the `z g` are coordinates of the `u · g - 1` in the `u · gen i - 1` (`AreCoordinates`) and
`∑ θ g (u · g - 1) = 0`, then the row `coordRows` of `∑ θ g z g` lies in
`tiedRows u gen p τ φ ε ρ₀`. -/
lemma coordRows_linearCombination_mem_tiedRows (hz : AreCoordinates u gen z) (θ : G →₀ O)
    (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
    coordRows J ι (linearCombination O z θ) ∈ tiedRows u gen p τ φ ε ρ₀ := by
  refine mem_tiedRows_of_forall_eq_zero u fun x ↦ ?_
  have h_comb : Fintype.linearCombination O (fun (i : ι) (y : Y) ↦ u y (gen i) - 1)
      (linearCombination O z θ) = linearCombination O (fun (g : G) (y : Y) ↦ u y g - 1) θ := by
    simp only [Finsupp.apply_linearCombination, Function.comp_def, hz]
  rw [polyAction_rowValue_coordRows, h_comb, hθ, Pi.zero_apply, map_zero]

end TiedRows

section TiedRelations

variable {O L Y G J σ : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} {ρ₀ : (MvPolynomial J O)[G]}

/-- The ties. Let `u x` (`x : Y`) be representations of `G` over `O`, let the `z g` be coordinates
of the families `(u x g - 1)_x` in the `(u x (gen l) - 1)_x`, and let `i = (j, b)`. For every `p`
and `ρ₀`, the row of `z (τ i)` minus `X j * (ε j)(φ i)` times the row of `z (φ i)` is tied: its
element is the tie `τ i - 1 - X j * (ε j)(φ i) * (φ i - 1)` plus elements that every `u x` kills. -/
lemma coordRows_tau_sub_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (i : J × Bool) :
    coordRows J ι (z (τ i)) - (MvPolynomial.X i.1 : MvPolynomial J O) •
      aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1) • coordRows J ι (z (φ i)) ∈
        tiedRows u gen p τ φ ε ρ₀ := by
  have h_ker (g : G) : rowValue J gen (coordRows J ι (z g)) - (MonoidAlgebra.single g 1 - 1) ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_coordRows_of_areCoordinates u hz]
  set c : (MvPolynomial J O)[G] := aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ i)) (ε i.1)
  have h_val : rowValue J gen (coordRows J ι (z (τ i)) -
      (MvPolynomial.X i.1 : MvPolynomial J O) • c • coordRows J ι (z (φ i))) =
      (MonoidAlgebra.single (τ i) 1 - 1 -
        (MvPolynomial.X i.1 : MvPolynomial J O) • (c * (MonoidAlgebra.single (φ i) 1 - 1))) +
      ((rowValue J gen (coordRows J ι (z (τ i))) - (MonoidAlgebra.single (τ i) 1 - 1)) -
        (MvPolynomial.X i.1 : MvPolynomial J O) • (c *
          (rowValue J gen (coordRows J ι (z (φ i))) - (MonoidAlgebra.single (φ i) 1 - 1)))) := by
    simp only [map_sub, LinearMap.map_smul_of_tower, map_smul, smul_eq_mul, mul_sub, smul_sub]
    abel
  rw [mem_tiedRows, h_val]
  refine add_mem (tie_mem_tieIdeal u i) (ker_le_tieIdeal u ?_)
  exact sub_mem (h_ker (τ i))
    (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ c (h_ker (φ i))))

/-- If the `z g` are coordinates of the `u · g - 1`, then the element of the row `normaliserRow`
acts under every `u x` as `ρ₀ = e + (1 - e) (a - 1)`, `e = c₁ (γ - 1)` (`tiedNormaliser`). -/
lemma polyAction_rowValue_normaliserRow {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (x : Y) :
    polyAction J (u x) (rowValue J gen (normaliserRow z γ a c₁)) =
      polyAction J (u x) (tiedNormaliser J γ a c₁) := by
  simp [normaliserRow, tiedNormaliser, polyAction_rowValue_coordRows_of_areCoordinates u hz,
    AlgHom.map_smul_of_tower]

/-- The multiples of `ρ₀`. Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`,
with `u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Put
`ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`) in `O[X j][G]`, the variables
`X j` being indexed by `J`, and let `c₁ z γ + (1 - n) z a` be its row (`normaliserRow`). Then
`g - 1` times this row is tied. -/
lemma sub_one_smul_normaliserRow_mem_tiedRows {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (γ a : G) (c₁ : O) (g : G) :
    (MonoidAlgebra.single g (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁ ∈
      tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁) := by
  -- The row value is `(g - 1) ρ₀` plus `g - 1` times an element that every `u x` kills.
  set g₁ : (MvPolynomial J O)[G] := MonoidAlgebra.single g 1 - 1 with hg₁
  have h_diff : rowValue J gen (g₁ • normaliserRow z γ a c₁) = g₁ * tiedNormaliser J γ a c₁ +
      g₁ * (rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁) := by
    rw [map_smul, smul_eq_mul, mul_sub, add_sub_cancel]
  have h_aug : g₁ ∈ augmentationIdeal (O := O) (G := G) J := by
    simp [hg₁, RingHom.mem_ker, polyChar_single]
  have h_ker : rowValue J gen (normaliserRow z γ a c₁) - tiedNormaliser J γ a c₁ ∈
      ⨅ x : Y, RingHom.ker (polyAction J (u x)) := by
    simp [RingHom.mem_ker, polyAction_rowValue_normaliserRow u hz]
  rw [mem_tiedRows, h_diff]
  exact add_mem (mul_mem_tieIdeal u h_aug) (ker_le_tieIdeal u (Ideal.mul_mem_left _ g₁ h_ker))

end TiedRelations

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The matrix on the main summand -/

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Let `γ` act through
`ρ` as the scalar `y`, with `c₁ (y - 1) = 1`, and put `ρ₀ = n + (1 - n) (a - 1)` with
`n = c₁ (γ - 1)` (`tiedNormaliser`). Through `ρ` at `X j = 0` (`polyActionAtZero`), the row of `z γ`
has the same image as a tied row. -/
lemma exists_mem_tiedRows_polyActionAtZero_eq {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] (ρ : G →* Matrix r r O) {γ : G} {y : O} (hργ : ρ γ = y • 1) {c₁ : O}
    (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) :
    ∃ t ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁), ∀ j : ι,
      polyActionAtZero J ρ (t j) = polyActionAtZero J ρ (coordRows J ι (z γ) j) := by
  have h_one (A : Matrix r r O) : c₁ • (y • A - A) = A :=
    calc c₁ • (y • A - A) = (c₁ * (y - 1)) • A := by rw [mul_smul, sub_smul, one_smul]
      _ = A := by rw [hc₁, one_smul]
  refine ⟨(MonoidAlgebra.single γ (1 : MvPolynomial J O) - 1) • normaliserRow z γ a c₁,
    sub_one_smul_normaliserRow_mem_tiedRows u hz γ a c₁ γ, fun j ↦ ?_⟩
  simp [normaliserRow, polyActionAtZero_single, hργ, h_one, mul_add, sub_mul, map_smul, sub_smul]

/-- Let `u x` (`x : Y`) be matrix representations of the group `G` over `O`, with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`). Let the matrices
`ρ g` span, and let `γ` act through `ρ` as the scalar `y` with `c₁ (y - 1) = 1`. Let `b₀` bound the
length of the module of cocycles of `ρ` with values in `K/O` (`K` the fraction field) that obey the
linear relations among the families `(u x g - 1)_x` and vanish at the `τ k` and at `γ`. Then some
square matrix of tied rows, for `ρ₀ = n + (1 - n) (a - 1)` with `n = c₁ (γ - 1)` (`tiedNormaliser`),
has through `ρ` at `X j = 0` a determinant of valuation at most `b₀`. -/
lemma exists_tiedRows_addVal_det_le [DVR O] [Fintype J] {r ι : Type} [Fintype r] [DecidableEq r]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤)
    {γ : G} {y : O}
    (hργ : ρ γ = y • 1) {c₁ : O} (hc₁ : c₁ * (y - 1) = 1) (a : G) {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀) :
    ∃ B₀ : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i : ι, B₀ i ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map (polyActionAtZero J ρ))).det ≤ b₀ := by
  -- At `X j = 0` the tie of index `k` is the row of `z (τ k)`.
  have h_τ (k : J × Bool) : ∃ t ∈ tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁), ∀ j : ι,
      polyActionAtZero J ρ (t j) = polyActionAtZero J ρ (coordRows J ι (z (τ k)) j) := by
    refine ⟨coordRows J ι (z (τ k)) - (MvPolynomial.X k.1 : MvPolynomial J O) •
        aeval (MonoidAlgebra.of (MvPolynomial J O) G (φ k)) (ε k.1) • coordRows J ι (z (φ k)),
      coordRows_tau_sub_mem_tiedRows u hz k, fun j ↦ ?_⟩
    rw [Pi.sub_apply, map_sub, Pi.smul_apply, polyActionAtZero_X_smul, sub_zero]
  exact exists_block_rows u ρ hρ_span (polyActionAtZero J ρ) (MonoidAlgebra.of (MvPolynomial J O) G)
    (polyActionAtZero_single ρ) (coordRows J ι) (polyActionAtZero_coordRows ρ) gen z
    (tiedRows u gen p τ φ ε (tiedNormaliser J γ a c₁)) τ γ hb₀
    (coordRows_cocycle_mem_tiedRows u hz) (coordRows_gen_sub_single_mem_tiedRows u hz)
      (coordRows_linearCombination_mem_tiedRows u hz) h_τ
    (exists_mem_tiedRows_polyActionAtZero_eq u ρ hργ hc₁ a hz)

/-! ### The matrix on the characters -/

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMethod
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

This file proves Amitsur's formula for block matrices and derives Ribet's method from the
Cayley–Hamilton theorem. Here `u x` (`x : Y`) is a family of matrix representations of `G`. The
coefficients of their characteristic polynomials, as functions of `x`, lie in an algebra `S` of
functions `Y → L`. 'In the image of `R`' is written `∈ (algebraMap R L).range`. The file ends with
Ribet's element for a square matrix of tied rows, a matrix whose rows give relations modulo a left
ideal whose traces are controlled.

## Main definitions and results

* `New.Selmer.exists_ribet_polynomial`: Ribet's method. Let `ρ` represent an `R`-algebra `Λ` with
  characteristic polynomials over `R`, let `𝔞` be a two-sided ideal containing its kernel, and let
  `I` be the left ideal spanned by a vector `y`. If `B y` has entries in `𝔞 + I ρ₀`, then some
  polynomial `P` has constant term `det B`, read through `ρ`, and `I P(ρ₀) ⊆ 𝔞`.
* `New.amitsur_charpoly_comp_coeff_mem_range`: Amitsur's formula for block matrices. If all
  characteristic polynomials of the `ρ w` have their coefficients in the image of `R`, the same
  holds for every square matrix `P` over `Λ`, read as the block matrix with blocks `ρ (P i j)`.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows, for
  representations `u x` (`x : Y`) of `O[G]` and an algebra `S` of functions `Y → L` that contains
  the constants from `O` and, as functions of `x`, the coefficients of the characteristic
  polynomials of the group elements.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

/-- Let `u x` (`x : Y`) be representations of `O[G]` such that the coefficients of the
characteristic polynomials of the group elements, as functions `Y → L` of `x`, lie in the subalgebra
`S`, and let `κ : O → S` send an element of `O` to the constant function. Then the family lifts to
an `S`-algebra map `ρ` from `S[G]` to matrices over `Y → L` which (a) is `u x` at the point `x` on
elements coming from `O[G]`, and (b) has all its characteristic polynomials with coefficients in
`S` (Amitsur's formula passes from the group elements to their span). -/
lemma exists_family_algHom_charpoly_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O)
    (κ : O →+* S) (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S) :
    ∃ ρ : S[G] →ₐ[S] Matrix σ σ (Y → L),
      -- (a)
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧
      -- (b)
      ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range := by
  let uL (x : Y) : G →* Matrix σ σ L :=
    (lift O (Matrix σ σ L) G).symm ((ofId O L).mapMatrix.comp (u x))
  let ρ : S[G] →ₐ[S] Matrix σ σ (Y → L) :=
    lift S (Matrix σ σ (Y → L)) G (piRingEquiv.symm.toMonoidHom.comp (.pi uL))
  have hρ (x : Y) (g : G) (i j : σ) :
      ρ (.single g 1) i j x = algebraMap O L (u x (.single g 1) i j) := by
    simp [ρ, uL]
  have hκ_apply (c : O) (x : Y) : (κ c : Y → L) x = algebraMap O L c :=
    congrFun (RingHom.congr_fun hκ c) x
  refine ⟨ρ, fun x r i j ↦ ?_, amitsur_charpoly_mem_of_span ρ ?_⟩
  · induction r using induction_on with
    | of g => simpa using hρ x g i j
    | add r r' hr hr' => simp [hr, hr']
    | smul c r hr =>
      have h_smul : mapRingHom G κ (c • r) = κ c • mapRingHom G κ r := by
        ext g
        simp
      simp [h_smul, S.smul_def, hκ_apply, hr]
  · -- The group elements span `S[G]`.
    refine eq_top_mono (span_mono ?_) (basis G S).span_eq
    rintro _ ⟨g, rfl⟩ k
    refine ⟨⟨_, h_coeff g k⟩, funext fun x ↦ ?_⟩
    have h_eval : (u x (.single g 1)).map (algebraMap O L) =
        (ρ (.single g 1)).map (Pi.evalRingHom (fun _ ↦ L) x) := by
      ext i j
      exact (hρ x g i j).symm
    change ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k =
      (ρ (.single g 1)).charpoly.coeff k x
    rw [h_eval, charpoly_map, Polynomial.coeff_map, Pi.evalRingHom_apply]

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `κ : O → S` send an element of `O` to
the constant function. If the coefficients of the characteristic polynomials of the group elements,
as functions `Y → L` of `x`, lie in the subalgebra `S`, then so does the determinant of every
`w : O[G]`. -/
lemma Selmer.det_mem_of_coeff_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ S := by
  -- The determinant of the lift `ρ` to `S[G]` lies in `S`, like its characteristic polynomials.
  obtain ⟨ρ, hρ, h_charpoly⟩ : ∃ ρ : S[G] →ₐ[S] Matrix σ σ (Y → L),
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧
      ∀ (a : S[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap S (Y → L)).range :=
    exists_family_algHom_charpoly_mem u κ hκ h_coeff
  have h_det : (fun x : Y ↦ algebraMap O L (u x w).det) = (ρ (mapRingHom G κ w)).det := by
    ext x
    simp [hρ, det_apply']
  obtain ⟨-, D, hD, -, -⟩ := exists_adjugate_of_charpoly_mem ρ h_charpoly (mapRingHom G κ w)
  rw [h_det, hD, S.algebraMap_apply]
  exact D.property

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetLemma
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ribet's method to first order over a discrete valuation ring

This file proves an algebraic form of Ribet's method to first order that does not involve Galois
groups. Here `u x` (`x : Y`) is a finite family of representations of a group `G` over a discrete
valuation ring `O`; at certain `x`, `u x` is the sum of a main summand (the block) and of
characters. The file glues the matrices of tied rows for the block and for the characters, so that
one element serves the determinants of all combinations `∑ ω g (u x g - 1)`, and passes from
coefficients modulo powers of `p` to coefficients in `K/O`. The result is applied to Galois
representations in `New.Selmer.ribet_columns`.

In that application the data of `New.Selmer.exists_isCommonRibetElement_addVal_le` are as follows.
The elements `τ (j, true)` and `φ (j, true)` are a tame generator and a Frobenius element at the new
place `j`, and `τ (j, false)`, `φ (j, false)` are the inverses of their conjugates. The `δ v` are
tame generators at the old places, `γ x` acts on the summand by a scalar `y x` with `y x - 1` a
unit, `a` generates the cyclotomic quotient, `p` is `ℓ ^ ν`, and `C : O` is the cost of telling the
characters apart. The `X j` are free variables; only the coefficients of the monomials that divide
`∏ X j` are read.

## Main definitions and results

* `New.Selmer.exists_isCommonRibetElement_addVal_le`: the determinants of all combinations
  `∑ ω g (u x g - 1)` have one Ribet element whose coefficient comes from `O` and has bounded
  valuation. The proof finds matrices of tied rows with bounded determinant on the block
  (`exists_tiedRows_addVal_det_le`) and on the characters (`nonempty_characterRows`), and glues them
  (`exists_traceIdeal_multiplier_eq_sum_det`).
* `New.Selmer.exists_traceIdeal_multiplier_eq_sum_det`: the gluing, on the set where `u x` is the
  block `ρ x` plus the characters `ξ e`, with `ξ 0 = 1`.

Notions from other files:
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsCommonRibetElement` (`FittingBlock`): one `f : S` that serves as Ribet element for
  a family `β` of functions `β i : Y → L`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.tiedRows` (`RibetMatrices`): the rows whose element `∑ r i (gen i - 1)` lies in the
  tie ideal.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The gluing -/

/-- If the `z g` are coordinates of the `u · g - 1` (`AreCoordinates`), then under every `u x` the
value of the row `∑ ω g z g` (`rowValue`, `coordRows`) has the determinant of
`∑ ω g (u x g - 1)`, read in `L[X j]`. -/
lemma det_polyAction_rowValue {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O}
    (hz : AreCoordinates u gen z) (ω : G →₀ O) :
    (fun x : Y ↦ algebraMap (MvPolynomial J O) (MvPolynomial J L) (polyAction J (u x)
      (rowValue J gen (coordRows J ι (linearCombination O z ω)))).det) =
      fun x : Y ↦
        MvPolynomial.C (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det) := by
  funext x
  have h_comb : Fintype.linearCombination O (fun i x ↦ u x (gen i) - 1)
      (linearCombination O z ω) x = linearCombination O (fun g : G ↦ u x g - 1) ω := by
    simp [hz, linearCombination, Finsupp.sum]
  rw [polyAction_rowValue_coordRows, h_comb]
  simp [det_apply']

/-- If `S` holds the variables `X j`, the map from `O[X j]` to the constant families factors through
`S`. -/
lemma exists_ringHom_comp_eq_algebraMap (hS_X : ∀ j : J, (fun _ : Y ↦ MvPolynomial.X j) ∈ S) :
    ∃ κ : MvPolynomial J O →+* S, (algebraMap S (Y → MvPolynomial J L)).comp κ =
      algebraMap (MvPolynomial J O) (Y → MvPolynomial J L) := by
  let X' : J → S := fun j ↦ ⟨fun _ ↦ MvPolynomial.X j, hS_X j⟩
  refine ⟨(MvPolynomial.aeval X').toRingHom, MvPolynomial.ringHom_ext (fun c ↦ ?_) fun j ↦ ?_⟩
  · ext
    simp
  · ext
    simp [X']

/-- The characteristic polynomial of a group element `g` acting through `polyAction J ρ`, read over
`L[X j]`, has the constant coefficients given by the characteristic polynomial of `ρ g`. -/
lemma coeff_charpoly_map_polyAction_single (ρ : G →* Matrix σ σ O) (g : G) (k : ℕ) :
    ((polyAction J ρ (.single g 1)).map
        (algebraMap (MvPolynomial J O) (MvPolynomial J L))).charpoly.coeff k =
      MvPolynomial.C (algebraMap O L ((ρ g).charpoly.coeff k)) := by
  have h_map : (polyAction J ρ (.single g 1)).map
      (algebraMap (MvPolynomial J O) (MvPolynomial J L)) =
        (ρ g).map (MvPolynomial.C.comp (algebraMap O L)) := by
    ext1
    simp [polyAction_single]
  rw [h_map, charpoly_map, Polynomial.coeff_map, RingHom.comp_apply]

/-- The determinants of all combinations `∑ ω g (u x g - 1)`, as families of constant polynomials,
lie in `S` when `S` holds the variables and the coefficients of the characteristic polynomials of
the `u x g`. Here `z g` are coordinates of `u · g - 1` in the `u · (gen i) - 1`
(`AreCoordinates`). -/
lemma C_det_linearCombination_mem [Fintype J]
    (hS_X : ∀ j : J, (fun _ : Y ↦ MvPolynomial.X j) ∈ S)
    (hS_charpoly : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ MvPolynomial.C (algebraMap O L ((u x g).charpoly.coeff k))) ∈ S)
    {ι : Type} [Fintype ι] {gen : ι → G} {z : G → ι → O} (hz : AreCoordinates u gen z)
    (ω : G →₀ O) :
    (fun x : Y ↦ MvPolynomial.C
      (algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)) ∈ S := by
  obtain ⟨κ, hκ⟩ : ∃ κ : MvPolynomial J O →+* S, (algebraMap S (Y → MvPolynomial J L)).comp κ =
      algebraMap (MvPolynomial J O) (Y → MvPolynomial J L) :=
    exists_ringHom_comp_eq_algebraMap hS_X
  rw [← det_polyAction_rowValue u hz]
  refine Selmer.det_mem_of_coeff_mem (fun x ↦ polyAction J (u x)) κ hκ (fun g k ↦ ?_) _
  simpa only [coeff_charpoly_map_polyAction_single] using hS_charpoly g k

/-- If `u x` is a block `ρ` plus characters `ξ e` with `ξ 0 = 1`, every combination
`∑ ω g (u x g - 1)` has determinant zero: its column at `ξ 0` is zero. -/
lemma det_linearCombination_sub_one_eq_zero {r : Type} {t : ℕ} [NeZero t]
    (blockEquiv : r ⊕ Fin t ≃ σ) {x : Y} {ρ : G → Matrix r r O} {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu : ∀ g : G, u x g = reindex blockEquiv blockEquiv
      (fromBlocks (ρ g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (ω : G →₀ O) : (linearCombination O (fun g : G ↦ u x g - 1) ω).det = 0 := by
  have h_column (g : G) (i : σ) :
      u x g i (blockEquiv (inr 0)) = (1 : Matrix σ σ O) i (blockEquiv (inr 0)) := by
    obtain ⟨i | i, rfl⟩ := blockEquiv.surjective i
    · simp [hu, one_apply]
    · simp +contextual [hu, hξ₀, one_apply, diagonal_apply]
  refine det_eq_zero_of_column_eq_zero (blockEquiv (inr 0)) fun i ↦ ?_
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, h_column]

/-- The projector to the characters: if every block `ρ x` has an element `γ x` acting by a scalar
`y x` with `y x - 1` a unit, on which every character is `1`, then some element of `O[X j][G]` is
`1` on every character and `0` on every block. -/
lemma exists_character_projector [Fintype J] {r : Type} [Fintype r] [DecidableEq r] {t : ℕ}
    {𝓧 : Type} [Fintype 𝓧] (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} {γ : 𝓧 → G} {y : 𝓧 → O}
    (hργ : ∀ x : 𝓧, ρ x (γ x) = y x • 1) (hy_unit : ∀ x : 𝓧, IsUnit (y x - 1))
    (hξγ : ∀ (x : 𝓧) (e : Fin t), ξ e (γ x) = 1) :
    ∃ k : (MvPolynomial J O)[G],
      (∀ e : Fin t, polyChar J (ξ e) k = 1) ∧
      ∀ x : 𝓧, polyAction J (ρ x) k = 0 := by
  refine exists_forall_eq_one_and_forall_eq_zero (fun e ↦ polyChar J (ξ e))
    (fun x ↦ polyAction J (ρ x))
    fun x ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : O, c * (y x - 1) = 1 := (hy_unit x).exists_left_inv
  let w : (MvPolynomial J O)[G] :=
    (MvPolynomial.C (y x) : MvPolynomial J O) • 1 - MonoidAlgebra.single (γ x) 1
  have h_char (e : Fin t) : polyChar J (ξ e) w = MvPolynomial.C (y x - 1) := by
    simp [w, polyChar_single, hξγ]
  have h_block : polyAction J (ρ x) w = 0 := by
    simp [w, polyAction_single, hργ, smul_one_eq_diagonal]
  refine ⟨(MvPolynomial.C c : MvPolynomial J O) • w, fun e ↦ ?_, ?_⟩
  · rw [map_smul, h_char, smul_eq_mul, ← map_mul, hc, map_one]
  · rw [map_smul, h_block, smul_zero]

/-- Finitely many generators. Let `u x` (`x : Y`) be finitely many matrix representations of `G`
over the discrete valuation ring `O`. There are a finite `s₀ ⊆ G` and vectors `z g` over `O` with
`u x g - 1 = ∑ z g i (u x (gen i) - 1)` for all `g` and `x` (`AreCoordinates`), where `gen` lists
the `δ w`, the members of `s₀` and those of `s` (`ribetGenerators`). -/
lemma exists_areCoordinates_ribetGenerators (u : Y → G →* Matrix σ σ O) [DVR O] [Fintype Y]
    [Fintype W] (δ : W → G) (s : Finset G) :
    ∃ (s₀ : Finset G) (z : G → W ⊕ s₀ ⊕ s → O),
      AreCoordinates u (ribetGenerators δ s₀ s) z := by
  classical
  let v (g : G) : Y → Matrix σ σ O := fun x ↦ u x g - 1
  have h_compact : IsCompactElement (⨆ g : G, O ∙ v g) := (fg_iff_compact _).1 .of_finite
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Finset G, ⨆ g : G, (O ∙ v g) ≤ ⨆ g ∈ s₀, (O ∙ v g) :=
    IsCompactElement.exists_finset_of_le_iSup _ h_compact _ le_rfl
  let gen : W ⊕ s₀ ⊕ s → G := ribetGenerators δ s₀ s
  let T : (W ⊕ s₀ ⊕ s → O) →ₗ[O] Y → Matrix σ σ O :=
    Fintype.linearCombination O fun i ↦ v (gen i)
  have h_range : ⨆ g ∈ s₀, (O ∙ v g) ≤ T.range := by
    refine iSup₂_le fun g hg ↦ ?_
    rw [span_singleton_le_iff_mem]
    exact ⟨Pi.single (inr (inl ⟨g, hg⟩)) 1, by simp [T, gen]⟩
  have exists_z (g : G) : ∃ m : W ⊕ s₀ ⊕ s → O, T m = v g :=
    LinearMap.mem_range.1 (hs₀.trans h_range (mem_iSup_of_mem g (mem_span_singleton_self _)))
  choose z hz using exists_z
  exact ⟨s₀, z, hz⟩

section CharacterRows

variable {u : Y → G →* Matrix σ σ O}
variable [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ} {ξ : Fin t → G →* O}
  [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]} {s₀ s : Finset G} {γ a : G} {c₁ C : O}
  {ty : J →o Fin t} {b : Fin t → ℕ∞}

/-- Let `R` be a system of matrices for the characters `ξ e`, `e : Fin t` (`CharacterRows`). For
each `e` it has `R.count e` matrices `R.charMatrix e j` over `O[X j]` and weights `R.coeff e j` with
`∑ j, R.coeff e j det (R.charMatrix e j) = R.detSum e`. For each choice `i` of one index `i e` for
every `e`, it has a matrix `R.tiedMatrix i` over `O[X j][G]` whose determinant on `ξ e` is
`c₀ det (R.charMatrix e (i e))`, where `c₀ = (∏ o v (1)) C ^ #s`. Then the products over `e` of the
determinants of `R.tiedMatrix i` on the `ξ e`, summed with the weights `∏ R.coeff e (i e)`, give
`c₀ ^ t ∏ R.detSum e`. -/
lemma CharacterRows.sum_prod_coeff_mul_prod_det_tiedMatrix
    (R : CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) :
    ∑ i : ∀ e : Fin t, Fin (R.count e),
        (∏ e : Fin t, R.coeff e (i e)) * ∏ e : Fin t,
          ((R.tiedMatrix i).map (polyChar J (ξ e))).det =
      MvPolynomial.C ((∏ v : W, (o v).eval 1) * C ^ #s) ^ t * ∏ e : Fin t, R.detSum e := by
  set c₀ : MvPolynomial J O := MvPolynomial.C ((∏ v : W, (o v).eval 1) * C ^ #s) with hc₀
  calc _ = ∑ i : ∀ e : Fin t, Fin (R.count e), c₀ ^ t * ∏ e,
         R.coeff e (i e) * (R.charMatrix e (i e)).det := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [R.det_map, ← hc₀, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        ring
    _ = c₀ ^ t * ∏ e, ∑ j, R.coeff e j * (R.charMatrix e j).det := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = c₀ ^ t * ∏ e, R.detSum e := by simp only [R.sum_det]

/-- Let `O` be a discrete valuation ring with additive valuation `v = addVal O`, and let `R` be a
system of matrices for the characters `ξ e`, `e : Fin t` (`CharacterRows`). It has polynomials
`R.multiplier e` in the variables `X j` with
`R.detSum e + R.correction e = R.multiplier e * ∏ j with ty j = e, X j`, and the constant term of
`R.multiplier e` has valuation at most `b e + (#{j | ty j = e} + #s) v(C)`. As the sets
`{j | ty j = e}` partition `J`, the constant term of `∏ R.multiplier e` has valuation at most
`∑ b e + (#J + t #s) v(C)`. -/
lemma CharacterRows.addVal_constantCoeff_prod_le
    (R : CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) :
    addVal O (constantCoeff (∏ e : Fin t, R.multiplier e)) ≤
      ∑ e : Fin t, b e + (Fintype.card J + t * #s) * addVal O C := by
  have h_card : ∑ e : Fin t, (#{j : J | ty j = e} : ℕ∞) = Fintype.card J := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _, card_univ]
  rw [map_prod, addVal_prod]
  calc _ ≤ ∑ e : Fin t, (b e + (#{j : J | ty j = e} + #s) * addVal O C) :=
        sum_le_sum fun e _ ↦ R.addVal_constantCoeff_le e
    _ = _ := by simp [sum_add_distrib, ← sum_mul, h_card]

end CharacterRows
end Steps

section Lemma

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Ribet's lemma to first order, for any group and any discrete valuation ring. Let `u x` (`x : Y`)
be a finite family of matrix representations of `G` over `O` and `L` an `O`-algebra; let `S` be an
algebra of families `Y → L[X j]`, where `L[X j]` is `MvPolynomial J L`, and `𝒥` an `S`-module of
such families. (1) On `𝓧`, `u x` is, after reindexing along `blockEquiv`, a block `ρ x` plus
characters `ξ e` with `ξ 0 = 1`, and `ρ π` spans all matrices. (2) An element `γ x` acts on the
block by a scalar `y x` with `y x - 1` a unit, and trivially on the characters. (3) For `p ≠ 0` in
`O`, elements `τ k`, `φ k` of `G` (`k : J × Bool`) and polynomials `ε j` over `O`, `S` contains the
`X j` and the coefficients of the characteristic polynomials of the `u x g`, and `𝒥` contains the
families over `x` of the traces under `u x` of `p g` and of
`(τ k - 1 - X j * (φ k - 1) * (ε j)(φ k)) * g` for `g : G` and `k = (j, b)` (`IsTraceIdeal`); `ε j`
is `1` modulo `p` at the `ξ e (φ k)`. (4) For an element `a` of `G` and each `e`, the product of the
`ξ e a - ξ k a` over `k ≠ e` divides `C`; each `j` has a type `ty j`, monotone in `j`. (5) The
cocycles `c` of `ρ π` with values in `Frac(O) / O` that have `∑ θ g • c g = 0` whenever
`∑ θ g • (u x g - 1) = 0` for all `x` and vanish at the `τ k` and at `γ π` form a module of length
at most `b₀`. (6) The `δ v` are trivial on the characters and `o v * (X - 1)` kills every
`u x (δ v)`. (7) Every module `Z` of character cocycles for `ξ e` satisfies `HasTriangleCost` along
the `j` of type `e`, and a member of `Z` that vanishes on the finite set `s ⊆ G` is zero
(`IsDetectedBy`). Then the determinants of all combinations `∑ ω g (u x g - 1)` lie in `S` and
vanish on `𝓧`, one `f : S` multiplies them into `𝒥`, `f` has on `𝓧` no monomial properly dividing
`∏ X j`, and the coefficient of `∏ X j` in `f π` comes from some `c : O` of valuation at most
`b₀ + ∑ b e + t (∑ val (o v (1)) + 2 #s val C) + (#J + 1) val C`, with `val = addVal O` and `t` the
number of characters. A character cocycle for `ξ e` is a cocycle `c : G → O / p` for `ξ e` that has
`∑ θ g • c g = 0` whenever `∑ θ g • (u x g - 1) = 0` for all `x`, vanishes at the `δ v`, and, if it
vanishes at `γ π`, has `(ξ e g - 1) • c a = 0` for all `g`. `HasTriangleCost` asks for a set `A ⊆ G`
such that, with `Z₀` the part of `Z` vanishing on `A`: for `j` of type `e` and `c ∈ Z₀`, `C` kills
`c (τ (j, true)) - c (τ (j, false))` as soon as `c (τ (i, true)) = c (τ (i, false))` for all `i < j`
and `c (φ (i, true)) = c (φ (i, false))` for the `i < j` of type `e`; and the length of `Z / Z₀`
plus the length of `Z₁` modulo its `C`-torsion is at most `b e`, for every submodule `Z₁ ≤ Z₀` whose
members vanish at all `τ k` and have `c (φ (j, true)) = c (φ (j, false))` for `j` of type `e`. -/
lemma exists_isCommonRibetElement_addVal_le_oai (u : Y → G →* Matrix σ σ O)
    {S : Subalgebra O (Y → MvPolynomial J L)} (𝒥 : Submodule S (Y → MvPolynomial J L))
    [DVR O] [Fintype Y] [Fintype J] [LinearOrder J] {r : Type}
    [Fintype r] [DecidableEq r] {t : ℕ} [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ)
    -- (1) on `𝓧`, `u x` is the block `ρ x` plus the characters `ξ e`
    {𝓧 : Set Y} (π : 𝓧) (ρ : 𝓧 → G →* Matrix r r O) {ξ : Fin t → G →* O} (hξ₀ : ξ 0 = 1)
    (hu_block : ∀ (x : 𝓧) (g : G),
      u x g = reindex blockEquiv blockEquiv
        (fromBlocks (ρ x g) 0 0 (diagonal fun e : Fin t ↦ ξ e g)))
    (hρ_span : span O (Set.range (ρ π)) = ⊤)
    -- (2) `γ x` is a scalar `y x` on the block, `y x - 1` a unit, and trivial on the characters
    {γ : 𝓧 → G} {y : 𝓧 → O} (hργ : ∀ x : 𝓧, ρ x (γ x) = y x • 1)
    (hy_unit : ∀ x : 𝓧, IsUnit (y x - 1)) (hξγ : ∀ (x : 𝓧) (e : Fin t), ξ e (γ x) = 1)
    -- (3) two relations in `𝒥` for each `j : J`, indexed by `(j, true)` and `(j, false)`, whose
    -- factors `ε` are `1` modulo `p` on the characters
    {p : O} {τ φ : J × Bool → G} {ε : J → O[X]} (hp : p ≠ 0)
    (h𝒥 : IsTraceIdeal 𝒥 (fun x : Y ↦ u x) p τ φ Prod.fst ε)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1)
    -- (4) `a` separates the characters up to `C`; `ty j` is the character that `j` belongs to
    (a : G) {C : O}
    (hC_dvd : ∀ e : Fin t, ∏ k ∈ ({e}ᶜ : Finset (Fin t)), (ξ e a - ξ k a) ∣ C) (ty : J →o Fin t)
    -- (5) the bound `b₀` for cocycles of the block with values in `K/O` that vanish at the `τ k`
    -- and at `γ π`
    {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u (ρ π) (DivisibleQuot O) (Set.range τ) (γ π)) ≤ b₀)
    -- (6) elements `δ v`, trivial on the characters, with `u x (δ v)` killed by `o v * (X - 1)`
    [Fintype W] {δ : W → G} {o : W → O[X]} (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0)
    -- (7) a module `Z` of cocycles of `ξ e` modulo `p` costs at most `b e` and is detected by `s`
    {s : Finset G} {b : Fin t → ℕ∞}
    (hb : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ (γ π) a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
          (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e) ∧
        IsDetectedBy Z s) :
    ∃ c : O,
      -- (a) `c` is the coefficient of `∏ X j` at `π` in one Ribet element for every `ω`
      IsCommonRibetElement 𝒥
        (fun (ω : G →₀ O) (x : Y) ↦
          algebraMap O L (linearCombination O (fun g : G ↦ u x g - 1) ω).det)
        π (algebraMap O L c) ∧
      -- (b) its valuation is at most the bounds `b₀`, `b e` plus the loss
      addVal O c ≤ b₀ + (∑ e : Fin t, b e +
        t * (∑ v : W, addVal O (eval 1 (o v)) + 2 * #s * addVal O C) +
        (Fintype.card J + 1) * addVal O C) := by
  classical
  -- Over `O[X j][G]`: a matrix `B₀` of tied rows whose determinant on the summand `ρ π` has bounded
  -- valuation at `X j = 0`, and matrices of tied rows giving a multiple of `∏ X j` on the
  -- characters, up to monomials that are not read, are glued by a projector `k` into one element.
  obtain ⟨k, hkξ, hkρ⟩ : ∃ k : (MvPolynomial J O)[G], (∀ e : Fin t, polyChar J (ξ e) k = 1) ∧
      ∀ x : 𝓧, polyAction J (ρ x) k = 0 := exists_character_projector ρ hργ hy_unit hξγ
  -- Elements `q e` that are `C` on the character `ξ e` and `0` on the other characters.
  have exists_q (e : Fin t) : ∃ q : (MvPolynomial J O)[G],
      ∀ e' : Fin t, polyChar J (ξ e') q = if e' = e then .C C else 0 := by
    refine exists_apply_eq_ite_of_prod_dvd (fun e' ↦ polyChar J (ξ e')) (.single a 1) ?_
    simpa [polyChar_single] using map_dvd (MvPolynomial.C (σ := J)) (hC_dvd e)
  choose q hq using exists_q
  -- Generators: the `δ v`, a finite `s₀` whose `u · g - 1` span all the others, and `s`.
  obtain ⟨s₀, z, hz⟩ : ∃ (s₀ : Finset G) (z : G → W ⊕ s₀ ⊕ s → O),
      AreCoordinates u (ribetGenerators δ s₀ s) z := exists_areCoordinates_ribetGenerators u δ s
  -- With `c₁ = 1 / (y π - 1)`, the element `c₁ (γ π - 1)` of `tiedNormaliser` is `1` on `ρ π`.
  obtain ⟨c₁, hc₁⟩ : ∃ c : O, c * (y π - 1) = 1 := (hy_unit π).exists_left_inv
  -- The block: tied rows `B₀` whose determinant on `ρ π`, at `X j = 0`, has valuation at most `b₀`.
  obtain ⟨B₀, hB₀, hB₀_val⟩ : ∃ B₀ : Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) (MvPolynomial J O)[G],
      (∀ i, B₀ i ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J (γ π) a c₁)) ∧
      addVal O (Matrix.comp _ _ r r O (B₀.map (polyActionAtZero J (ρ π)))).det ≤ b₀ :=
    exists_tiedRows_addVal_det_le u (ρ π) hρ_span (hργ π) hc₁ a hz hb₀
  -- The characters: matrices `R.tiedMatrix i` of tied rows for all characters.
  obtain ⟨R⟩ : Nonempty (CharacterRows u ξ δ o s₀ s (γ π) a c₁ C p τ φ ε ty b) :=
    nonempty_characterRows u hξδ hδ_poly hz (hξγ π) c₁ hp hε hq ty (fun e Z hZ ↦ (hb e Z hZ).1)
      fun e Z hZ ↦ (hb e Z hZ).2
  -- The gluing, with the weights `∏ R.coeff e (i e)`. At `x ∈ 𝓧` the value is `F x * ∏ R.detSum e`.
  let c₀ : O := (∏ v, (o v).eval 1) * C ^ #s
  let D (x : 𝓧) : MvPolynomial J O :=
    (Matrix.comp _ _ r r (MvPolynomial J O) (B₀.map (polyAction J (ρ x)))).det
  let F (x : 𝓧) : MvPolynomial J O := D x * .C (C * c₀ ^ t)
  obtain ⟨f, hf_mem, hf_val⟩ : ∃ f : S,
      (∀ ω : G →₀ O, f.1 * (fun x : Y ↦ MvPolynomial.C
        (algebraMap O L (linearCombination O (fun g ↦ u x g - 1) ω).det)) ∈ 𝒥) ∧
      ∀ x : 𝓧, f.1 x = algebraMap (MvPolynomial J O) (MvPolynomial J L) (∑ i : ∀ e, Fin (R.count e),
        (∏ e, R.coeff e (i e)) * (.C C * D x * ∏ e,
          ((R.tiedMatrix i).map (polyChar J (ξ e))).det)) :=
    exists_traceIdeal_multiplier_eq_sum_det u 𝒥 blockEquiv ρ hξ₀ hu_block h𝒥 hz (γ := γ π) (a := a)
      (c₁ := c₁)
      hkξ hkρ (μ₀ := .C C) (hq 0) B₀ hB₀ (fun i : ∀ e, Fin (R.count e) ↦ ∏ e, R.coeff e (i e))
        R.tiedMatrix R.tied
  have hf_eq (x : 𝓧) :
      f.1 x = algebraMap (MvPolynomial J O) (MvPolynomial J L) (F x * ∏ e, R.detSum e) := by
    rw [hf_val x]
    congr 1
    calc ∑ i : ∀ e, Fin (R.count e), (∏ e, R.coeff e (i e)) *
          (.C C * D x * ∏ e, ((R.tiedMatrix i).map (polyChar J (ξ e))).det)
        = .C C * D x * ∑ i : ∀ e, Fin (R.count e),
          (∏ e, R.coeff e (i e)) * ∏ e, ((R.tiedMatrix i).map (polyChar J (ξ e))).det := by
          simp only [Finset.mul_sum, mul_left_comm (∏ e, R.coeff e _)]
      _ = .C C * D x * (.C c₀ ^ t * ∏ e, R.detSum e) := by
        rw [R.sum_prod_coeff_mul_prod_det_tiedMatrix]
      _ = F x * ∏ e, R.detSum e := by
          simp only [F, map_mul, map_pow]
          ring
  have hf_coeff (x : 𝓧) (i : J →₀ ℕ) (hi : i ≤ ∑ j : J, .single j 1) :
      (f.1 x).coeff i = algebraMap O L
        (if ∑ j, .single j 1 = i then constantCoeff (F x * ∏ e, R.multiplier e) else 0) := by
    rw [hf_eq, ← coeff_mul_prod_of_mem_colon ty R.correction_mem_colon R.add_eq_mul_prod (F x) hi]
    exact MvPolynomial.coeff_map (algebraMap O L) (F x * ∏ e, R.detSum e) i
  refine ⟨constantCoeff (F π * ∏ e, R.multiplier e),
    ⟨C_det_linearCombination_mem u h𝒥.X_mem h𝒥.charpoly_coeff_mem hz, fun ω x ↦ ?_,
      f, hf_mem, fun x i hi ↦ ?_, ?_⟩, ?_⟩
  · simp only [det_linearCombination_sub_one_eq_zero u blockEquiv hξ₀ (hu_block x), map_zero]
  · rw [hf_coeff x i hi.le, ite_eq_right hi.ne', map_zero]
  · rw [hf_coeff π _ le_rfl, ite_eq_left rfl]
  · -- Add up the valuations.
    have hD_eq : constantCoeff (D π) =
        (Matrix.comp _ _ r r O (B₀.map (polyActionAtZero J (ρ π)))).det := by
      simp [D, polyActionAtZero, det_apply']
    have hD : addVal O (constantCoeff (D π)) ≤ b₀ := by rwa [hD_eq]
    have hc₀ : addVal O c₀ = ∑ v, addVal O (eval 1 (o v)) + #s * addVal O C := by
      simp [c₀, addVal_prod]
    calc addVal O (constantCoeff (F π * ∏ e, R.multiplier e))
        = addVal O (constantCoeff (D π)) + (addVal O C + t * addVal O c₀) +
            addVal O (constantCoeff (∏ e, R.multiplier e)) := by
          simp only [F, map_mul, MvPolynomial.constantCoeff_C, addVal_mul, addVal_pow, nsmul_eq_mul]
      _ ≤ b₀ + (addVal O C + t * addVal O c₀) +
            (∑ e, b e + (Fintype.card J + t * #s) * addVal O C) :=
          add_le_add (add_le_add hD le_rfl) R.addVal_constantCoeff_prod_le
      _ = b₀ + (∑ e, b e + t * (∑ v, addVal O (eval 1 (o v)) + 2 * #s * addVal O C) +
            (Fintype.card J + 1) * addVal O C) := by
          rw [hc₀]
          ring

end Lemma

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le_oai := @GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le_oai
