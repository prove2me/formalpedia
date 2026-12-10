-- Prove2me | Definitions.hex_32.hex_2a.Def_GRHReadableT092
-- name    : GRHReadableT092
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:28:36.407618+00:00
-- url     : https://prove2.me/theorems/322ad52c-d338-5ef6-ac0f-bc609bdd422d
-- title:
--   Definitions bundle GRHReadableT092 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 195 declarations of that development: 39 definitions, 7 inductive types or structures, 5 instances and 144 theorems. The definitions and types are `GRHReadable.New.AutChar.spaceChar`, `GRHReadable.New.BesselSystem.IsKernelBound`, `GRHReadable.New.BesselSystem.IsOpenCellBound`, `GRHReadable.New.BesselSystem.adjointIsometry`, `GRHReadable.New.BesselSystem.pairKernel`, `GRHReadable.New.BesselSystem.piKernel`, `GRHReadable.New.CMLattice.exponentSeries`, `GRHReadable.New.CMLattice.formalParam`, `GRHReadable.New.CMLattice.multiSeriesRing`, `GRHReadable.New.CMLattice.negLogTheta`, `GRHReadable.New.CMLattice.negLogThetaPart`, `GRHReadable.New.CMLattice.thetaProd`, `GRHReadable.New.Filling.HasCellRank`, `GRHReadable.New.IsRepresentativeSystem`, `GRHReadable.New.IsThetaFunction`, `GRHReadable.New.NormOnePairOccursFrom`, `GRHReadable.New.Orbital.torusEval`, `GRHReadable.New.PairOccursAt`, `GRHReadable.New.Space.entireThetaHom`, `GRHReadable.New.ThetaFamily.IsPointOf`, `GRHReadable.New.ThetaFamily.fibrePower`, `GRHReadable.New.ThetaFamily.proj`, `GRHReadable.New.ThetaObject.TorusModel.fullStructure`, `GRHReadable.New.ThetaObject.pointOf`, `GRHReadable.New.U.inl`, `GRHReadable.New.Variety.AgreeModEps`, `GRHReadable.New.Variety.NonzeroTorsion`, `GRHReadable.New.Variety.TangentBound.sqZeroMap`, `GRHReadable.New.Variety.UniversalFamily`, `GRHReadable.New.Variety.placeTorsion`, `GRHReadable.New.Variety.placeTorsionMap`, `GRHReadable.New.algFormRep`, `GRHReadable.New.extendGL`, `GRHReadable.New.fockForm`, `GRHReadable.New.idealLattice`, `GRHReadable.New.integralAbove`, `GRHReadable.New.leastFlatDegree`, `GRHReadable.New.modDatum`, `GRHReadable.New.ofAlgForm`, `GRHReadable.New.ratPhase` and 6 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.CM.FormalGroup.FormalParameter`, `Lib.CM.FormalGroup.InseparableDegree`, `Lib.CM.FormalGroup.PrimeNotation`, `Lib.CM.Integrality.LogTheta`, `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.DiscreteSeries.Character.WeylCharacterFormula`, `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`, `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, `Lib.GLn.SchurModule.SchurOrthogonality`, `Lib.General.LinearAlgebra.BlockEmbeddings`, `Lib.Shimura.CongruenceRelation.KernelReduction`, `Lib.Shimura.Deformation.TangentBound`, `Lib.Shimura.Deformation.TangentCount`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.UniversalFamily`, `Lib.Shimura.Uniformisation.TorusModel`, `Lib.Weil.Construction.FourierInversion`, `Lib.Weil.Construction.ThetaDictionary`, `Lib.Weil.Construction.ThetaJets`, `Lib.Weil.DualPair.Defs`, `New.Derivatives.FormalGroup.Exponent`, `New.Derivatives.FormalGroup.FrobeniusCongruence`, `New.Derivatives.FormalGroup.Resolution`, `New.Spanning.Bessel.OpenCellBound`, `New.Spanning.Bessel.OpenCellPairing`, `New.Spanning.Unfolding.BesselLevelStructure`, `New.Spanning.Unfolding.Link`, `New.Spanning.Unfolding.Terms`.
--
--   **Imports.** It imports the bundles `GRHReadableT076`, `GRHReadableT077` and `GRHReadableT078` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111`, `GRHReadableT112`, `GRHReadableT113`, `GRHReadableT114`, `GRHReadableT115`, `GRHReadableT116`, `GRHReadableT118`, `GRHReadableT119`, `GRHReadableT120`, `GRHReadableT121`, `GRHReadableT122`, `GRHReadableT123`, `GRHReadableT124` and `GRHReadableT125`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_33.hex_a3.Def_GRHReadableT076
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.dsCoeff_one _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors

The group is `New.USign ε = U(diag ε)` with compact subgroup `New.maxCompactU ε = U(diag ε) ∩ U(n)`.
Every element of the compact subgroup is an exponential, and every element of the group is a product
of two exponentials, so each element is joined to `1` by an analytic path in the group. A function
`F` on a product of copies of this group is holomorphic of weight `u` for the order `o`
(`New.IsHolOfWeight ε o u F ε'`) if it extends analytically to products `h * b` of tuples by
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here each `b τ` is triangular for `o`, and `h τ`,
`b τ` are block diagonal for `ε'` (no condition for `ε' = 1`). For injective `o`, products of
principal minors `New.weightMinors` of dominant weights (`weightMinors l g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`) and
coefficients of highest vectors are such functions. For dominant weights the file computes their
weighted means over circles and, for a single copy of the group, their integrals against
`conj (weightMinors w)` over `New.maxCompactU ε`.

## Main definitions and results

* `New.exists_expU_eq_maxCompactU`: an element of the compact subgroup
  `New.maxCompactU ε = U(diag ε) ∩ U(n)` is the exponential of a block diagonal element of the Lie
  algebra (take the logarithm by the functional calculus).
* `New.exists_eq_expU_mul_expU`: every element of the group is a product of two exponentials, by the
  polar decomposition `New.exists_polar`.
* `New.isHolOfWeight_weightMinors`, `New.HCParam.IsKHighest.isHolOfWeight_coeffMap`: products of
  principal minors `New.weightMinors` and coefficients of highest vectors are holomorphic of a
  weight (`New.IsHolOfWeight`).
* `New.IsHolOfWeight.integral_mul_conj_weightMinors`: the integral of `F` against
  `conj (weightMinors w)` over the compact group `New.maxCompactU ε`.

Notions from other files:
* `New.unitaryLie J`, `New.expU`: the Lie algebra of U(J), made of the matrices `X` with
  `Xᴴ J + J X = 0`, and its exponential map to U(J).
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε` (`New.signMatrix ε`), that is the
  block diagonal matrices for the signs `ε`.
* `New.IsBorelMatrix o b`: `b` is invertible and `b i j = 0` whenever `o j < o i`.
* `New.diagChar w b`: the product `∏ i, b i i ^ w i` of powers of the diagonal entries.
* `New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`.

## Relation to the literature

Known result: the coefficient of the highest vector of a holomorphic discrete series representation
and its reproducing property. Here the setting is powers of U(p,q), using functions on the group
that extend holomorphically to the group times a Borel subgroup instead of the bounded domain.
Source: Harish-Chandra, Representations of semisimple Lie groups IV-VI, Amer. J. Math. 77 (1955), 78
(1956); A. Knapp (1986); A. Koranyi, A simplified approach to the holomorphic discrete series, arXiv
2312.16350.
-/

/-! ## Exponentials in U(diag ε) and its maximal compact subgroup -/

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.Topology _root_.GRHReadable.Circle _root_.Circle _root_.Filter _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ComplexConjugate _root_.Matrix.Norms.L2Operator _root_.ContinuousLinearMap _root_.GRHReadable.New.U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

variable [CompleteSpace X]

/-- Let `o` be injective. Let `F` on a single copy of `U(diag ε)` be continuous and holomorphic of
weight `w`, with blocks given by `ε` and `w` dominant within the blocks (`w j ≤ w i` whenever
`ε i = ε j` and `o i < o j`). Then the integral of `F k * conj (weightMinors w k)` against the Haar
probability measure `haarK ε` of `K = U(diag ε) ∩ U(n)` is `w.kTypeNormSq * F 1`, where
`w.kTypeNormSq = ∫ ‖weightMinors w k‖ ^ 2`. A case of Schur's orthogonality relations for `K`:
integration against `conj (weightMinors w) / w.kTypeNormSq` fixes the highest vectors of weight
`w`. -/
theorem IsHolOfWeight.integral_mul_conj_weightMinors {F : (Unit → USign ε) → ℂ} (ho : o.Injective)
    {w : HCParam ε} (hw : IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε)
    (F_cont : Continuous F) :
    ∫ k : maxCompactU ε, F (fun _ : Unit ↦ k) * conj (weightMinors w k) ∂haarK ε =
      w.kTypeNormSq * F 1 := by
  -- Average the integrand over left translation by the circle `s ^ o`, which preserves the Haar
  -- measure of `K`: the circle mean turns `F k` into `weightMinors w k * F 1`.
  let T (θ : UnitAddCircle) : maxCompactU ε := diagTorusK fun i ↦ θ.toCircle ^ o i
  have h_mean (k : maxCompactU ε) :
      ∫ θ, F (fun _ ↦ ↑(T θ * k)) * conj (weightMinors w (T θ * k).val) =
        conj (weightMinors w k.val) * weightMinors w k.val * F 1 := by
    -- translating `k` multiplies `conj (weightMinors w k)` by the inverse character
    have conj_translate (θ : UnitAddCircle) : conj (weightMinors w (T θ * k).val) =
        (∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ w i)⁻¹ * conj (weightMinors w k.val) := by
      simp [T, ← coe_inv_eq_conj, diagTorus, zpow_ne_zero, GeneralLinearGroup.det_ne_zero]
    have k_mem : (k.val : Matrix n n ℂ) ∈ blockDiagAlg ε := mem_maxCompactU.1 k.property
    simp only [conj_translate]
    simpa [T, diagTorus] using hF.circle_mean_weightMinors ho (g := fun _ ↦ k) (hε := .inr rfl)
      (hu := fun _ ↦ hw) (hg := fun _ ↦ k_mem) (q := fun _ ↦ conj (weightMinors w k.val))
      (hq := analyticOnNhd_const)
  calc ∫ k : maxCompactU ε, F (fun _ ↦ k) * conj (weightMinors w k) ∂haarK ε
      = ∫ k, conj (weightMinors w k.val) * weightMinors w k.val * F 1 ∂haarK ε :=
        integral_eq_of_circle_mean (T := fun θ k ↦ T θ * k) (Continuous.measurable (by fun_prop))
          (fun θ ↦ measurePreserving_mul_left _ (T θ))
          (integrable_of_compactSpace
            (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
          h_mean
    _ = w.kTypeNormSq * F 1 := by simp [← integral_complex_ofReal, integral_mul_const, conj_mul']

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# First properties of c_λ and its K-types

We study the function c_λ = `New.HCParam.dsCoeff` on U(diag ε). Here l = 2λ is a parameter, usually
assumed to satisfy `New.HCParam.HasGap`; K = `New.maxCompactU` has its Haar measure `New.haarK` of
mass one. We write m_w = `New.weightMinors` w for the product of principal minors that is the
coefficient of a highest vector for dominant w, and Λ = `New.HCParam.lowestKType` for the lowest
K-type; λ + ρ = `New.paramAddRho` l, with ρ half the sum of the roots positive for l. The first
properties of c_λ are read off from Flensted-Jensen's integral `New.HCParam.flenstedJensen` over K.
Then we compute ∫_K conj(m_ν(k)) c_λ(xkb) dk for a weight ν that is K-dominant for the order −l: it
is a constant times c_λ(x) c_λ(b) for ν = Λ, and 0 if ν − Λ is outside the cone
`New.HCParam.rootCone` of positive roots.

## Main definitions and results

* `New.dsCoeff_one`, `New.dsCoeff_of_mem_blockDiagAlg`, `New.dsCoeff_of_mem_maxCompactU`:
  c_λ(1) = 1, and c_λ = m_Λ on invertible block diagonal matrices, in particular on K.
* `New.dsCoeff_polar`: the formula for c_λ(p z q⁻¹) with p, q in K and z positive definite.
* `New.dsCoeff_inv`, `New.dsCoeff_neg`: inversion of g and λ ↦ −λ both conjugate c_λ(g).
* `New.integral_conj_weightMinors_lowestKType_mul_dsCoeff`,
  `New.integral_conj_weightMinors_mul_dsCoeff_eq_zero`: the projections of c_λ to its K-types.

Notions from other files:
* `New.USign`: for a vector of signs ε, the unitary group U(J) of the diagonal matrix J = diag(ε);
  `New.maxCompactU ε` is its compact subgroup K = U(diag ε) ∩ U(n).
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to #n − 1 mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.IsKDominant`: the weight w is K-dominant for the order o if w_j ≤ w_i whenever ε_i = ε_j and
  o_i < o_j.
* `New.HCParam.rootCone`: the integer vectors β with o · β ≤ 0 for every vector o that strictly
  reverses the order of l: the polar cone of these vectors o.

## Relation to the literature

Known result: Flensted-Jensen's function c_λ on U(p,q), classically the coefficient of the lowest
K-type of a discrete series, its first properties and its projections to K-types.

It is treated for U(p,q) and parameters with a gap, with the integrand written by principal minors;
existence of the discrete series is not assumed. Source: M. Flensted-Jensen, Discrete series for
semisimple symmetric spaces, Ann. of Math. 111 (1980) 253-311; B. Sun, Matrix coefficients of
cohomologically induced representations, Compositio Math. 143 (2007), Thm 1.1 (arXiv math/0403440);
A. Knapp, Representation Theory of Semisimple Groups (1986), ch. IX.
-/

/-! ## Value at one, polar formula and symmetries of c_λ -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.New.U


variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℕ}

/-- Let `l = 2λ` be a parameter of gap `h` (distinct entries congruent to `card n - 1` mod 2, with
`|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`), and let c_λ = `l.dsCoeff`, c_λ(g) = Ξ(a, a⁻¹g) with a the
block diagonal part of g. For an invertible a in `blockDiagAlg ε` (matrices commuting with diag ε),
c_λ(a) = `weightMinors Λ a`, where Λ = `l.lowestKType` = λ + ρ − 2ρ_c, with 2ρ_c the sum of the
compact roots positive for `l`. Here `weightMinors Λ a` is the product over integers t of the
principal minor of a on {i | t ≤ Λ i}, with each factor for t ≤ 0 divided by det a. -/
theorem dsCoeff_of_mem_blockDiagAlg (hg : l.HasGap h) {a : Matrix n n ℂ} (ha : a ∈ blockDiagAlg ε)
    (ha_det : a.det ≠ 0) : l.dsCoeff a = weightMinors l.lowestKType a := by
  -- In the splitting `a = a * 1` the denominator of the integrand is `1`. By Schur's relation
  -- (`IsHolOfWeight.integral_mul_conj_weightMinors`, stated for functions of `Unit`-indexed tuples)
  -- the integral of `weightMinors Λ (a * u) * conj (weightMinors Λ u)` is `kTypeNormSq` times
  -- `weightMinors Λ a`.
  have h_int : ∫ u : maxCompactU ε, weightMinors l.lowestKType (a * u.val) *
      conj (weightMinors l.lowestKType u) ∂haarK ε =
        l.lowestKType.kTypeNormSq * weightMinors l.lowestKType a := by
    simpa using (isHolOfWeight_weightMinors hg.neg.injective a
      (fun _ : Unit ↦ hg.isKDominant_lowestKType) ha_det).integral_mul_conj_weightMinors
        hg.neg.injective hg.isKDominant_lowestKType
        (by fun_prop (disch := simp [ha_det, GeneralLinearGroup.det_ne_zero]))
  rw [dsCoeff, blockDiagPart_of_mem ha, nonsing_inv_mul a ha_det.isUnit, flenstedJensen]
  simp [h_int, ← maxCompactU.coe_inv, ne_of_gt, GeneralLinearGroup.det_ne_zero]

/-- For a parameter λ of gap h and k in K = U(diag ε) ∩ U(n), c_λ(k) = m_Λ(k), the product of
principal minors of weight Λ = λ + ρ − 2ρ_c. -/
theorem dsCoeff_of_mem_maxCompactU (hg : l.HasGap h) {k : U (signMatrix ε)}
    (hk : k ∈ maxCompactU ε) : l.dsCoeff k = weightMinors l.lowestKType k :=
  dsCoeff_of_mem_blockDiagAlg hg (mem_maxCompactU.1 hk) (GeneralLinearGroup.det_ne_zero _)

end New

/-!
## The lowest K-type of c_λ and vanishing outside Λ + cone

The projection formula for c_λ(x k b) is proved for b near 1, by writing c_λ as Flensted-Jensen's
integral and averaging over a circle in K, and is continued analytically to every b in U(diag ε).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurOrthogonality
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.GL end GRHReadable.New.GL
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic representations of GL(n) on unitary groups: Schur orthogonality

A weight `(κ, e)` consists of the numbers `κ τ h` of columns of height `h` and an exponent `e τ` of
the determinant. Only the heights below `card n` enter the index type `New.WeylIndex n κ` and, for
square matrices, `New.schur`. `New.weylRep κ e g` is `∏ τ, det (g τ) ^ e τ` times `schur κ g`. These
representations are restricted to products of unitary groups `U(s)^Φ`. The file defines the
hermitian Gram form, which is invariant when all signs are `1` (`New.gramForm_conjWeylRep`, in
`Lib.GLn.SchurModule.SchurNorm`), and the highest vectors.

## Main definitions and results

* `New.conjWeylMatrix`, `New.conjWeylRep`: the conjugate action of weight `(κ, e)`, as matrices and
  as a representation: `g` acts by `New.weylRep κ e` at the entrywise complex conjugate of `g`.
* `New.gramForm`: the hermitian form `ξ* G η` of the Gram matrix `G = weylGramOver`.
* `New.decreasingPosition`, `New.highestVector`: the order that a vector `l` puts on the rows, and
  the evaluation vector at the frame of that order.
* `New.weylRep_coeff_eq_prod_weightMinors`: the matrix coefficient of `New.weylRep κ e` at a highest
  vector is a product of the functions `New.weightMinors`, products of principal minors.
* `New.schur_orthogonality`: Schur's orthogonality relations on the compact group U(n)^Φ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.WeylIndex`: The type of families of chosen standard fillings over the places, in the case
  where the row type is the same finite type n at every place, that is
  `WeylIndexFamily (fun _ ↦ n) κ`; `WeylIndexFamily` allows a row type n_τ at each place τ.
* `New.nablaBasis`: For a family i of chosen standard fillings, the polynomial b_i, the product over
  the places τ of the minor products of the fillings i_τ.
* `New.weylEval`: For an array y, the vector of the values b_i(y).
* `New.weightMinors`: For a matrix `g` and integer weights `l`, the product over integers `t` of the
  principal minor of `g` on `{i | t ≤ l i}`, each factor with `t ≤ 0` divided by `det g`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

noncomputable section

/-!
## The conjugate representation, Gram form and highest vector

* `New.hcParameter`, `New.IsHCParam`: twice the Harish-Chandra parameter of a weight.
* `New.Exchange.schur_eq_one`: the Schur matrix when all columns have full height.
-/

/-!
## Matrix coefficients and Schur's orthogonality relations on U(n)^Φ

* `New.exists_intertwining_mean`: averaging a matrix over a compact group gives an intertwiner.
-/

section SchurOrthogonality

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Matrix.Norms.Operator _root_.GRHReadable.New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} {s : n → ℤˣ}

/-- For matrix representations S, R of a compact group with a Haar measure ν and a matrix M such
that g ↦ S(g)MR(g⁻¹) is continuous, there is B with BR(y) = S(y)B for all y and ∫ L(S(g) M R(g⁻¹))
dν = L(B) for every linear L. -/
lemma exists_intertwining_mean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [Measure.IsHaarMeasure ν]
    (S : G →* Matrix Φ Φ ℂ) (R : G →* Matrix n n ℂ) (M : Matrix Φ n ℂ)
    (h_cont : Continuous fun g : G ↦ S g * M * R g⁻¹) :
    ∃ B : Matrix Φ n ℂ,
      (∀ y : G, B * R y = S y * B) ∧
      ∀ L : Matrix Φ n ℂ →ₗ[ℂ] ℂ, ∫ g : G, L (S g * M * R g⁻¹) ∂ν = L B := by
  let B : Matrix Φ n ℂ := ∫ g, S g * M * R g⁻¹ ∂ν
  -- Linear maps commute with the integral of a continuous function on a compact group.
  have h_lin (L : Matrix Φ n ℂ →ₗ[ℂ] Matrix Φ n ℂ) : ∫ g, L (S g * M * R g⁻¹) ∂ν = L B :=
    L.toContinuousLinearMap.integral_comp_comm DiscreteSeries.integrable_of_compactSpace
  refine ⟨B, fun y ↦ ?_,
    fun L ↦ L.toContinuousLinearMap.integral_comp_comm DiscreteSeries.integrable_of_compactSpace⟩
  -- Substitute `y * g` for `g`: then `S y` comes out on the left and `R y⁻¹ * R y` cancels.
  calc
    B * R y = ∫ g, S g * M * R g⁻¹ * R y ∂ν := (h_lin (mulRightLinearMap _ ℂ (R y))).symm
    _ = ∫ g, S (y * g) * M * R (y * g)⁻¹ * R y ∂ν := (integral_mul_left_eq_self _ y).symm
    _ = ∫ g, S y * (S g * M * R g⁻¹) ∂ν := by simp [Matrix.mul_assoc, ← R.map_mul y⁻¹]
    _ = S y * B := h_lin (mulLinearMap ℂ (S y))

/-- The function `weightMinors` for the weight `c + ∑ h ∈ t, k h • 1_{p < h}` at an invertible
matrix `x`: `x.det ^ c` times the product of the principal minors on `{i | p i < h}` to the powers
`k h`. -/
lemma weightMinors_add_sum_ite {N : ℕ} (p : n → Fin N) {x : Matrix n n ℂ} (hx : x.det ≠ 0) (c : ℤ)
    (k : Fin N → ℕ) (t : Finset (Fin N)) :
    weightMinors (fun i : n ↦ c + ∑ h ∈ t, if p i < h then (k h : ℤ) else 0) x =
      x.det ^ c * ∏ h ∈ t, principalMinor x (p · < h) ^ k h := by
  induction t using cons_induction with
  | empty => simp [weightMinors_const hx]
  | cons h t ht ih =>
    -- The weight for `t` decreases along `p`, so by `weightMinors_add_ite` adding `k h` on
    -- `{i | p i < h}` multiplies by the `k h`-th power of the principal minor on that set.
    have h_anti (i j : n) (hi : p i < h) (hj : ¬p j < h) :
        c + ∑ h' ∈ t, (if p j < h' then (k h' : ℤ) else 0) ≤
          c + ∑ h' ∈ t, if p i < h' then (k h' : ℤ) else 0 := by
      gcongr
      lia
    calc weightMinors (fun i : n ↦ c + ∑ h' ∈ cons h t ht, if p i < h' then (k h' : ℤ) else 0) x
        = weightMinors (fun i : n ↦ c + ∑ h' ∈ t, if p i < h' then (k h' : ℤ) else 0) x *
            principalMinor x (p · < h) ^ k h := by
          simp [add_comm (ite ..), ← add_assoc, weightMinors_add_ite hx (k h).cast_nonneg h_anti,
            ht]
      _ = x.det ^ c * ∏ h' ∈ cons h t ht, principalMinor x (p · < h') ^ k h' := by
          rw [ih, Finset.prod_cons]
          ring

/-- Let v be the evaluation vector of weight κ at the array `permArray` with entry 1 in row i of
block τ exactly in column p_τ(i), for bijections p_τ : n_τ ≃ Fin (rankAt n τ), so rankAt n
τ = |n_τ|. Let ρ = `New.weylRep` of weight (κ, e) and μ = `New.diagramWeight`. For g in ∏_τ GL(n_τ,
ℂ), the coefficient (v, ρ(g)v) for the bilinear Gram form is the product over τ of
`New.weightMinors` at g_τ for the weight i ↦ e_τ + μ(τ, p_τ(i)). -/
lemma weylRep_coeff_eq_prod_weightMinors {n : Φ → Type} [∀ τ, Fintype (n τ)]
    [∀ τ, DecidableEq (n τ)] (p : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (g : (τ : Φ) → GL (n τ) ℂ) :
    let v := weylEval n κ (permArray fun (τ : Φ) (i : n τ) ↦ (p τ i : ℕ))
    v ⬝ᵥ weylGramOver *ᵥ weylRep κ e g *ᵥ v =
      ∏ τ : Φ, weightMinors (fun i : n τ ↦ e τ + diagramWeight (rankAt n) κ ⟨τ, p τ i⟩) (g τ) := by
  -- The coefficient is `∏ τ, det (g τ) ^ e τ` times the value of the highest weight polynomial
  -- `highestPoly`, a product of powers of leading minors, at `g` read in the orderings `p`. The
  -- right side takes the same shape by `weightMinors_add_sum_ite`.
  simp [weylKernel, eval_rowSubst, minor, highestPoly, tableauPoly, diagramWeight,
    RingHom.map_det, Units.smul_def, ← prod_mul_distrib, Finsupp.single_apply, ite_and,
    sum_range (n := rankAt n _), weightMinors_add_sum_ite, weylRep, smul_mulVec,
    GeneralLinearGroup.det_ne_zero]
  congr! 4 with τ _ h
  -- The leading `h × h` minor is, after transposing, the principal minor on `{i | p τ i < h}`.
  let ε : Fin h ≃ {i // p τ i < h} :=
    (castLEquiv h.is_le').trans ((p τ).subtypeEquiv fun _ ↦ .rfl).symm
  rw [← det_reindex_self ε, ← det_transpose]
  congr with i j
  simp [permArray, ε, val_eq_val]

/-- Schur orthogonality for the representation ρ = `New.conjWeylRep` of weight (κ, e) of the compact
group U(n)^Φ: for f linear into ℂ and any vectors a, b, c, ∫ ⟨a, ρ(x⁻¹)b⟩ f(ρ(x)c) dx = (dim ρ)⁻¹
⟨a, c⟩ f(b), with ⟨·,·⟩ = `New.gramForm`, and dx the Haar measure `volume`, of total mass one. -/
lemma schur_orthogonality (e : Φ → ℤ) (f : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (a b c : WeylIndex n κ → ℂ) :
    ∫ x : Φ → USign (1 : n → ℤˣ),
        f (conjWeylRep κ e x c) * gramForm a (conjWeylRep κ e x⁻¹ b) =
      (Fintype.card (WeylIndex n κ) : ℂ)⁻¹ * gramForm a c * f b := by
  -- Average the rank-one map `v ↦ gramForm a v • c` over the group. The mean `B` commutes with
  -- the representation, so by Schur's lemma it is a scalar `z`; the trace determines `z`.
  have h_cont : Continuous fun x : Φ → USign (1 : n → ℤˣ) ↦
      conjWeylMatrix κ e x * ((gramForm a).smulRight c).toMatrix' * conjWeylMatrix κ e x⁻¹ := by
    -- Both factors are, by definition, products of determinant powers and Schur matrices.
    simp [-Pi.inv_apply, weylRep]
    fun_prop
  obtain ⟨B, h_comm : ∀ y : Φ → USign (1 : n → ℤˣ),
      B * conjWeylMatrix κ e y = conjWeylMatrix κ e y * B, h_mean⟩ :=
    exists_intertwining_mean volume (conjWeylMatrix κ e) (conjWeylMatrix κ e)
      ((gramForm a).smulRight c).toMatrix' h_cont
  -- For unitary `g`, each `(g τ).map conj` is unitary, and `conjWeylMatrix` there is a unit
  -- multiple of `schur κ g`; so `B` commutes with `schur κ g`.
  have h_commute (g : (τ : Φ) → Matrix n n ℂ) (hg : ∀ τ : Φ, (g τ)ᴴ * g τ = 1) :
      Commute B (schur κ g) := by
    have h_conj_unitary (τ : Φ) :
        ((g τ).map conj)ᴴ * signMatrix (1 : n → ℤˣ) * (g τ).map conj = signMatrix 1 := by
      simpa [← conjTranspose_map (conj : ℂ → ℂ) fun _ ↦ rfl, Matrix.map_mul] using
        congrArg (Matrix.map · conj) (hg τ)
    let u : Φ → USign (1 : n → ℤˣ) := fun τ ↦ U.of (by simp) ((g τ).map conj) (h_conj_unitary τ)
    show B * schur κ g = schur κ g * B
    simpa [u, smul_left_cancel_iff, weylRep, Function.comp_def] using h_comm u
  obtain ⟨z, rfl⟩ : B ∈ Set.range (scalar _) := mem_range_scalar_of_commute_schur h_commute
  -- The trace of the integrand is `gramForm a c` at every point, and the group has volume one.
  have hz : gramForm a c = z * card (WeylIndex n κ) := by
    simpa [trace_mul_cycle (weylRep κ e _), ← map_mul, ← trace_toLin'_eq, ← smul_one_eq_diagonal]
      using h_mean (traceLinearMap _ ℂ ℂ)
  calc
    _ = z * f b := by
      simpa [← smul_one_eq_diagonal, mul_comm, conjWeylRep] using
        h_mean (f ∘ₗ toLin'.toLinearMap.flip b)
    _ = _ := by simp [hz, inv_mul_eq_div, -Fintype.card_pi]

/-- For integer labels `l w : n → ℤ` of the rows at each place `w`, `highestVector κ l` is the
complex evaluation vector of weight `κ` at the array whose block `w` has entry 1 in row `a` exactly
at column `#{j : l w j > l w a}`, and 0 elsewhere. If each `l w` is injective, this highest vector
v⁺ is a unit vector for `gramForm`, the form `(ξ, η) ↦ ξ* G η` with `G` the integer Gram matrix:
⟨v⁺, v⁺⟩ = 1. -/
lemma gramForm_highestVector_self (hl : ∀ w : Φ, (l w).Injective) :
    gramForm (highestVector κ l) (highestVector κ l) = 1 := by
  -- The highest vector is the evaluation at a permutation array, and these have norm one.
  choose p hp using fun w : Φ ↦ exists_equiv_decreasingPosition (hl w)
  simp [← coe_weylNormSq, highestVector, hp, weylNormSq_weylEval_permArray, gramForm_apply]

end New

end SchurOrthogonality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

namespace New

/-!
## The Weil representation and theta kernel of a pair of hermitian spaces

* `New.AutChar.spaceChar`: for a character `a` of `[U(1)]` and a rank `k`, the base change of `a`
  divided by the `k`-th power of the fixed splitting character `υ` of `New.WeilData`.
* `New.rankTwist`: the product of `a` with the `⌊n/2⌋`-th power of `υ` on norm-one ideles, for an
  index type of size `n`.
* `New.stdChar`: the standard character of a space, the power of `υ` on `[U(1)]` by the number
  of negative signs.
-/

section PairDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {m m' R : Type*}
  (a b : AutChar E)

/-! ### The space of homomorphisms -/

/-! ### Characters, the action of the pair and the theta kernel -/

/-- The Hecke character `x ↦ a (x / x̄) * υ x ^ (-k)` of `E`, for a character `a` of `[U(1)]` and a
natural number `k`: the base change `a.baseChange` divided by the `k`-th power of the splitting
character `υ`. It is the character attached to a space of rank `k` in a dual pair. -/
def AutChar.spaceChar (k : ℕ) : HeckeChar E := a.baseChange * υ⁻¹ ^ k

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

section ModulusKernel

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Space

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n n' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

/-- The datum v ⊗ Ψ ⊗ vac on Hom(S,T), for a vector v of the real Heisenberg model of Hom(S,T) and
a function Ψ on matrices modulo 𝔪: its real part is v, the lift of Ψ is put in at the places
dividing 𝔪 by `New.Space.schrodingerOp` (the operator attached to a function of finite adelic
vectors), and it is the vacuum elsewhere. -/
def modDatum (𝔪 : Modulus E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s s')))) :
      𝒮 (S.hom T) :=
  (S.hom T).integrated v
    ((S.hom T).schrodingerOp (Modulus.places 𝔪) (𝔪.liftFn (Ψ ∘ vecToMatrix)) (S.hom T).vacElem)

end ModulusKernel

end New

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

namespace New.Modulus

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLattice

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  [DecidableEq n] (𝔪 : Modulus E) (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E)

/-! ### Reduction modulo `𝔪` and the generator of its kernel -/

/-- The set of primes dividing a modulus is disjoint from its complex conjugate. -/
lemma isConjDisjoint_places : 𝔪.places.IsConjDisjoint :=
  Set.disjoint_left.2 𝔪.not_le_star

/-! ### Lifting functions modulo `𝔪` -/

end

/-! ### The primitive character modulo `𝔪` -/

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
-- module Solutions.GRHReadable.Lib.Weil.Construction.ThetaJets
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jet series of theta functions and translation by rational vectors

Let V be a hermitian space with a point over a CM field E, with data space 𝒮(V). Let `α` be
the finite idele of the Weil data, let `finVec x` be the adelic vector `(0, α x)`, let
`finiteImage γ` be `α⁻¹ γ` in `(𝔸f E)ⁿ` (finite adeles) for γ in Eⁿ, so that
`finVec (finiteImage γ)` is `(0, γ)`, and let `V.ϱ (finVec x)` be translation along a finite vector
`x`. The file turns theta functions into Taylor series and Schur jet matrices, and defines when the
jets of two data are conjugate. For a standard space V it shows that translation by the finite image
of a rational vector acts on theta functions as the opposite real translation.

## Main definitions and results

* `New.Space.jetSeries`: the series of the theta values of `f` along the monomials; for standard `V`
  and `f` in the finite part it is the Taylor series of the theta function of `f`, scaled by `a`.
* `New.schurJet`: the matrix of jets of a power series along the entries of the Schur matrix.
* `New.Space.IsJetConjugate`: the jets of `f'` are the `σ`-conjugates of the jets of `f`, up to a
  permutation of the infinite places.
* `New.entireTheta_translate_finiteImage`: for standard `V`, `New.Space.entireTheta` turns
  translation by `finiteImage γ` into the twisted translation by `-realImage γ`.
* `New.semichar_finiteImage`: the semicharacter at the finite image of a rational vector is the
  inverse of the canonical multiplier at minus its real image.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.θ`, `New.Space.integrated`: The theta functional on the space `New.𝒮 V` of data, and
  the datum v ⊗ f for v in the Fock space and f in `New.𝒮 V`.
* `New.WeilData`: supplies the purely imaginary `j` (ȷ) in E, the finite idele `α` and the integer
  `traceOne` (c₀) with c₀ + c̄₀ = 1.
* `New.Space.entireTheta` sends `f` to `y ↦ f(y) exp(|y|²/2)` on real points; `New.Space.ϱ` is
  Heisenberg translation; `New.Space.finitePart` is the span of the finite translates of the vacuum.

## Relation to the literature

Known result: the theta functions of the Fock model of the adelic Weil representation. Source: Weil,
Sur certains groupes d'opérateurs unitaires. Part of a known result: Adelic Weil representation of a
unitary group and the invariant theta functional. See `Lib.Weil.MixedModel.ZeroTerm`.

See also `Lib.Weil.CompactLift.DefiniteThetaLift` and `Lib.Weil.DualPair.KernelLaws`.
-/

noncomputable section

/-!
## Standard spaces, Taylor series of theta functions and Schur jets

A weight `κ` gives the number `κ τ h` of columns of height `h` at the place `τ`.
`New.WeylIndexFamily (fun τ ↦ n) κ` indexes the coordinates of weight `κ` in rank `n` at each place.
`New.schur κ z` is the matrix of `z` in these coordinates. `New.jet R P F` is `P(∂) F` at `0`.
-/

namespace New

open _root_.NumberField _root_.MvPolynomial _root_.GRHReadable.Nat _root_.Nat _root_.Finsupp _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Fock

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} (V : Space E n s)

instance instIsStdStdSpace : (stdSpace E n).IsStd where
  signs_eq_one := rfl
  point_eq_one := rfl

end New

/-! ## Conjugate jets and the constant term -/

/-!
## Rational vectors, translation of theta functions and the finite semicharacter

The laws for the translation and for the semicharacter follow from the invariance of vectors and
cocycles under rational points.
-/

namespace New

open _root_.NumberField _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.ComplexConjugate _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Fock

variable {E n : Type} [Field E] [CMType E] [WeilData E] (γ : n → E)

/-! ### Rational vectors at the real and at the finite places -/

/-- The archimedean image of γ in E^n in Fock's coordinates: the complex vector with the entry √(2π
Im τ(ȷ))·τ(γ_i) at (τ, i), where τ(c) is written `Φ τ c`. -/
noncomputable def realImage (p : InfinitePlace E × n) : ℂ := realCoord (toAdele ∘ γ) p

lemma denseRange_finiteImage : DenseRange (α := n → E) finiteImage :=
  -- In each coordinate: `E` is dense in the finite adeles, and multiplication by `α⁻¹` is onto.
  DenseRange.piMap fun _ ↦
    α⁻¹.mulLeft_bijective.surjective.denseRange.comp denseRange_algebraMap_finAdele (by fun_prop)

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- For `F` in the finite part (the span of the finite translates of the vacuum) and a finite adelic
vector `x` there is a rational `γ` whose finite image is congruent to `x` modulo `Ôⁿ` and such that
the Heisenberg translations `ϱ` along `finVec (finiteImage γ)` and `finVec x` agree on `F`. -/
lemma exists_finiteImage_approx {V : Space E n ε} {F : 𝒮 V} (hF : F ∈ V.finitePart) (x : n → 𝔸f E) :
    ∃ γ : n → E,
      finiteImage γ - x ∈ stdLattice E n ∧ V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F := by
  -- Both conditions are open in `finiteImage γ` and hold at `x`; rational vectors are dense.
  have h_open : IsOpen {y : n → 𝔸f E |
      y - x ∈ stdLattice E n ∧ V.ϱ (finVec y) F = V.ϱ (finVec x) F} :=
    (isOpen_stdLattice.preimage (continuous_sub_right x)).inter
      ((isLocallyConstant_rho_finVec hF).isOpen_fiber _)
  exact denseRange_finiteImage.exists_mem_open h_open ⟨x, by simp⟩

/-- For a standard space (signs `+1`, point `1`), the adelic vector `x⁻¹γ` attached to `γ` at the
point `x` corresponds under `adelicSum`, the splitting of adelic vectors into real and finite
coordinates, to the pair of `realImage γ` and `finiteImage γ`. -/
lemma vecAtPoint_eq_adelicSum (V : Space E n ε) [V.IsStd] :
    V.vecAtPoint γ = (adelicSum E ε).equiv (realImage γ, finiteImage γ) := by
  simp [adelicSum, Prod.ext_iff, vecAtPoint, IsStd.point_eq_one, funext_iff, realImage, realCoord,
    finiteImage, val_scaleIdele_fst, val_scaleIdele_snd, mul_div_cancel₀, Real.sqrt_ne_zero',
    im_pos, Real.pi_nonneg]

/-- Let `V` be a standard space (all signs +1, point the identity), let B l z = l* z, and let
γ ∈ E^n. The theta function `entireTheta` (Θ_f(y) = θ(ϱ(y)f)·exp(|y|²/2)) of the Heisenberg
translate of f by `finVec (finiteImage γ)` is `thetaShift B (-realImage γ)` applied to
`entireTheta f`. Here `finVec (finiteImage γ)` is the adelic vector with finite part γ and real part
zero, and `thetaShift B a F z = exp(−(B a z + B a a/2))·F(z + a)`. -/
lemma entireTheta_translate_finiteImage (V : Space E n ε)
    {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) [V.IsStd] (f : 𝒮 V) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) f) = thetaShift B (-realImage γ) (entireTheta f) := by
  -- With `r = realImage γ`, both sides are multiples of `f` at the adelic point
  -- `(y, finiteImage γ)`: the right side by quasi-periodicity under the rational vector
  -- `V.vecAtPoint γ = (r, finiteImage γ)`, added to `(y - r, 0)`.
  ext y
  set r : InfinitePlace E × n → ℂ := realImage γ
  set z : n → 𝔸f E := finiteImage γ
  have h_translate : V.ϱ (finVec z) f (realVec y) = f ((adelicSum E ε).equiv (y, z)) := by
    have h_fin : (finVec z : n → 𝔸 E) = (adelicSum E ε).equiv (0, z) :=
      funext fun i ↦ Prod.ext (mul_zero _).symm rfl
    rw [h_fin, rho_apply, ← adelicSum_real_eq_realVec ε, OrthogonalSum.beta_equiv, ← map_add]
    simp
  have h_period : f (realVec (y + -r)) =
      (realHeisenberg (realSigns E ε)).β r (y + -r) * f ((adelicSum E ε).equiv (y, z)) := by
    rw [← V.apply_vecAtPoint_add f γ, vecAtPoint_eq_adelicSum γ V, ← adelicSum_real_eq_realVec ε,
      OrthogonalSum.beta_equiv, ← map_add]
    simp [r, z]
  have h_exp : cexp (-(B (-r) (-r) / 2) + -B (-r) y) *
      (realHeisenberg (realSigns E ε)).β r (y + -r) / realVac (y + -r) = 1 / realVac y := by
    -- Unfolded, both sides are exponentials; the exponents agree as polynomials in the four
    -- inner products of `y` and `r`.
    simp [IsStd.signs_eq_one (V := V), hB, realHeisenberg, realVac, signMatrix, ← exp_add,
      ← exp_sub, ← exp_neg, dotProduct_add, add_dotProduct, mul_comm, fieldEq]
    ring_nf
  rw [thetaShift_apply, entireTheta, entireTheta, h_translate, h_period]
  linear_combination -(f ((adelicSum E ε).equiv (y, z))) * h_exp

/-! ### The product formula -/

omit [Fintype n] [DecidableEq n] in
lemma realImage_smul_apply (c : E) (p : InfinitePlace E × n) :
    realImage (c • γ) p = Φ p.1 c * realImage γ p := by
  simp [realImage, realCoord, val_scaleIdele_fst, fieldEq]

omit [Fintype n] [DecidableEq n] in
lemma finiteImage_smul_apply (c : E) (j : n) :
    finiteImage (c • γ) j = algebraMap E (𝔸f E) c * finiteImage γ j := by
  simp [finiteImage, mul_left_comm]

/-- Let `B l z = l* z` and let `b` multiply the coordinates at each place `τ` (embedding `Φ τ`) by
the conjugate of `τ(t)`, with `t = traceOne`. The semicharacter `ψ₀(t x* x / 2)`, with
`ψ₀ = selfDualAddChar E`, at the finite image `x` of `γ` is the inverse of the canonical multiplier
`y ↦ exp(π i B.riemannForm (b y) y)` of `B` and `b` at minus the real image, by the product formula
for the cocycle `β(t γ, γ)`. -/
lemma semichar_finiteImage {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (WeilData.traceOne : E)) * u x)
    {B : RealComplexForm (InfinitePlace E × n → ℂ)}
    (hB : ∀ l z : InfinitePlace E × n → ℂ, B l z = star l ⬝ᵥ z) :
    semichar (finiteImage γ) = (canonicalMultiplier B b (-realImage γ))⁻¹ := by
  -- The adelic cocycle is trivial on the rational vectors `t • γ` and `γ`, and it is the product
  -- of the real and the finite cocycle; these two are the factors of the statement.
  have real_part : canonicalMultiplier B b (-realImage γ) =
      (realHeisenberg fun _ ↦ 1).β (realImage ((traceOne : E) • γ)) (realImage γ) := by
    set S : ℂ := ∑ p : InfinitePlace E × n,
      Φ p.1 (traceOne : E) * (conj (realImage γ p) * realImage γ p) with hS
    -- With `u = -realImage γ`, one has `B (b u) u = S` and `B u (b u) = conj S`.
    have h_left : B (b (-realImage γ)) (-realImage γ) = S := by
      simp [hS, hb, hB, dotProduct, mul_assoc]
    have h_right : B (-realImage γ) (b (-realImage γ)) = conj S := by
      simp [hS, hb, hB, dotProduct, mul_comm, mul_left_comm]
    have h_form : (Real.pi : ℂ) * I * B.riemannForm (b (-realImage γ)) (-realImage γ) =
        (S - conj S) / 2 := by
      rw [riemannForm_def, h_left, h_right, sub_im, conj_im, sub_conj]
      push_cast
      field_simp
      ring
    rw [canonicalMultiplier, h_form]
    simp [hS, realHeisenberg, dotProduct, signMatrix, realImage_smul_apply, mul_assoc, mul_comm,
      mul_left_comm]
  have finite_part : semichar (finiteImage γ) = (stdLattice.finHeisenberg E n).β
      (finiteImage ((traceOne : E) • γ)) (finiteImage γ) := by
    refine congrArg (selfDualAddChar E) ?_
    simp [stdLattice.traceOneAdele, dotProduct, mul_sum, finiteImage_smul_apply, mul_assoc,
      mul_comm]
  have h_product : (realHeisenberg (realSigns E (1 : n → ℤˣ))).β (realImage ((traceOne : E) • γ))
      (realImage γ) * (stdLattice.finHeisenberg E n).β (finiteImage ((traceOne : E) • γ))
      (finiteImage γ) = 1 := by
    simpa only [vecAtPoint_eq_adelicSum, OrthogonalSum.beta_equiv] using
      beta_vecAtPoint_eq_one (stdSpace E n) ((traceOne : E) • γ) γ
  rw [real_part, finite_part]
  exact eq_inv_of_mul_eq_one_right h_product

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

namespace New

/-!
## Smooth forms for a group with rational points

Smooth forms for a group `G` with rational points `e : Γ →* G` and a representation `ρ` of `Γ` on
`V`.
-/

/-!
## Algebraic forms and a p-adic gauge of their values

The spaces of algebraic modular forms on the definite unitary group of the sum of `n` norms
(`New.stdSpace`), and the measure of their `p`-adic integrality.

* `New.weylGauge`: the largest `p`-adic size of a coordinate of the translate of a value `ξ` by
  the inverse of a finite adelic point `g`.

Values are coordinate vectors indexed by `New.WeylIndex`, on which matrices over any commutative
ring act by `New.weylRep`.
-/

section AlgFormDefs

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) {s : n → ℤˣ}
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The representation of the finite adelic unitary group on the space of algebraic forms of
weight (κ,e), by right translation. -/
abbrev algFormRep :
    Representation ℂ (Gf E n) (SmoothForm (stdSpace E n).embFin (weightRep κ e (stdSpace E n))) :=
  smoothFormRep (stdSpace E n).embFin (weightRep κ e (stdSpace E n))

variable (n p)

/-- The subgroup of finite adelic unitary points whose components at all primes above p are
integral invertible matrices. -/
abbrev integralAbove {E : Type} (n : Type) [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] (p : ℕ) : Subgroup (Gf E n) := localLevel n {w : FinPlace E | ↑p ∈ w.asIdeal}

end AlgFormDefs

/-!
## From algebraic forms to functions on the adelic points

* `New.algFormCoeff`, `New.ofAlgForm`: the scalar function on all adelic points of a form.
-/

section AlgebraicFormDefs

open _root_.NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (l : InfinitePlace E → n → ℤ) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- The linear map φ ↦ F_φ from algebraic forms of weight (κ, e) to functions on G, F_φ(g) = ⟨v⁺,
ρ(g_∞⁻¹) φ(g_f)⟩, with v⁺ = `New.highestVector` for l, a vector built from the decreasing order of
the entries of l (a unit vector for ⟨·,·⟩ = `New.gramForm` when each l w is injective). -/
noncomputable abbrev ofAlgForm (s : n → ℤˣ) : ↥(AlgForm n κ e) →ₗ[ℂ] G E s → ℂ :=
  algFormCoeff (E := E) (e := e) s (gramForm (n := n) (highestVector κ l))

end AlgebraicFormDefs

/-!
## The invariant pairing of smooth algebraic forms

Here V is a definite hermitian space (`New.Space` with all signs 1), and Γ is the image of the
rational unitary group in G_f under `New.Space.embFin`. A weight κ of type `New.Weight` is a pair:
κ.1 counts the columns of each height and κ.2 gives the powers of the determinant.

* `New.Space.forms`: the functions on G_f fixed by an open subgroup under right translation that
  transform on the left by the weight κ representation `New.Space.weightRep`.
* `New.Space.formTranslation`: the action of G_f on forms by right translation.

`New.classIntegral` is the integral over Γ\G_f normalised by vol K₀ = 1, with K₀ = `New.stdLevel`.
-/

end New

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.PrimeNotation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

lemma exists_primeNorm_eq_pow (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    ∃ e : ℕ, e ≠ 0 ∧ primeNorm d p = p ^ e := by
  by_cases h : chiK d p = -1
  · exact ⟨2, two_ne_zero, by simp [primeNorm, h]⟩
  · exact ⟨1, one_ne_zero, by simp [primeNorm, h]⟩

lemma one_lt_primeNorm (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : 1 < primeNorm d p := by
  grind [exists_primeNorm_eq_pow d p, Nat.one_lt_pow, (Fact.out : p.Prime).one_lt]

/-- For primes `d` and `p`, the prime `p` is coprime to `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma coprime_primeNorm_sub_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    p.Coprime (primeNorm d p - 1) := by
  obtain ⟨e, he, h_eq⟩ := exists_primeNorm_eq_pow d p
  have h_dvd : p ∣ primeNorm d p := by simp [h_eq, dvd_pow_self p he]
  exact ((Nat.coprime_self_sub_right (one_lt_primeNorm d p).le).2 (by simp)).coprime_dvd_left h_dvd

instance instNeZeroNatHSubPrimeNormOfNat (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : NeZero (primeNorm d p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (one_lt_primeNorm d p)⟩

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

lemma chiK_self (d : ℕ) [Fact d.Prime] : chiK d d = 0 := by
  simpa using chiK_cases d d

/-! ### The sets `I_p°` and `I_p` of exponents -/

/-! ### The norm and the valuation of `π_p` -/

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.InseparableDegree
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The inseparable degree

For `α ∈ 𝒪_K` let `o(α)` be the order in `y` of `y(α z) ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`.

* `New.CMLattice.insepDegree_le`: `o(α) ≤ α ᾱ` for `α ≠ 0`, since `x(α z)` is, up to a unit, an
  integral polynomial in `x` with a unit coefficient in a degree at most `α ᾱ`.
* `New.CMLattice.insepDegree_piPrime_le`: `o(π_p) ≤ q_p` for every prime `p`.

## Notation

* `C : CMLattice d` is a lattice `Λ` stable under `𝒪_K = quadInt d`, the ring of integers of
  `K = ℚ(√-d)` in `ℂ`, with a point `t = C.t` of order two modulo `Λ`.
* `ιₚ : ℂ →+* ℂ_[p]` is the chosen place, `𝒪 = valRingCp p` is the valuation ring of `ℂ_[p]`, and
  `seriesToCp` is the inclusion `𝒪[[X]] → ℂ_[p][[X]]`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its coefficients.
* `x` and `y` are the series of `C.translatedX` and `C.translatedY`, the coordinates of the curve
  `y ^ 2 + a₁ x y = x ^ 3 + x` at `z + t`, and `C.integralSeriesRing` is the ring `𝒪[[y]]`; `σ` is
  the sigma function of `Λ` and `θ = C.θ` its normalised twisted translate by `t`, with `θ(0) = 1`
  and `σ ^ 2 = x θ ^ 2`.

## Relation to the literature

Known result: the inseparable degree of the reduction of an isogeny is at most its degree. This
gives the bound on the height of the formal group in Deuring's criterion. Sources: Deuring, Die
Typen der Multiplikatorenringe elliptischer Funktionenkörper; Blake, A Deuring criterion for abelian
varieties, arXiv 1311.5454, Theorem 1.1; Bluher, Formal groups, elliptic curves, and some theorems
of Couveignes, ANTS-III, LNCS 1423 (1998), 3.2 and 6.1 (numbering of arXiv math/9708215).
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsLocalRing _root_.ComplexConjugate

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

lemma coeff_one_taylorVia_translatedY : coeff 1 (taylorVia ιₚ C.translatedY) = 1 :=
  C.isSeriesGenerator_translatedY.coeff_one

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.LogTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`: `√-d g''(0)` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

section NegLogTheta

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology _root_.ComplexConjugate

namespace New

/-- The series `f(a z)` depends continuously on `a`, coefficient by coefficient. -/
lemma continuous_rescale {p : ℕ} [Fact p.Prime] (f : ℂ_[p]⟦X⟧) :
    Continuous fun a : ℂ_[p] ↦ rescale a f := by
  refine continuous_iff_continuousAt.2 fun a ↦ (tendsto_iff_coeff_tendsto _ _ _ _).2 fun n ↦ ?_
  simp only [coeff_rescale]
  exact ((continuous_pow n).mul continuous_const).tendsto a

/-- If the subring `B` is the ring `𝒪[[T]]` of integral power series in `T`, then it is closed
under coefficientwise limits. -/
lemma IsSeriesGenerator.isClosed {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) : IsClosed (B : Set ℂ_[p]⟦X⟧) := by
  obtain ⟨Z, hZ0, -, -, h_mem⟩ := hB.exists_subst_inverse
  have h_eq : (B : Set ℂ_[p]⟦X⟧) = ⋂ n : ℕ, {f : ℂ_[p]⟦X⟧ | ‖coeff n (subst Z f)‖ ≤ 1} :=
    Set.ext fun f ↦ by simp only [SetLike.mem_coe, h_mem, mem_range_seriesToCp, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun n ↦ isClosed_le (Continuous.norm ((continuous_coeff _ n).comp
    (continuous_subst (.of_constantCoeff_zero' hZ0)))) continuous_const

namespace CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- The derivative of the even function `θ` vanishes at `0`. -/
lemma deriv_theta_zero : deriv C.θ 0 = 0 :=
  self_eq_neg.1 <| by simpa only [C.theta_neg, neg_zero] using deriv_comp_neg C.θ 0

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The power series `g = -log θ` with `g(0) = 0`: the negative logarithm of the Taylor series of
`θ`, read in `ℂ_p`. -/
noncomputable def negLogTheta : ℂ_[p]⟦X⟧ := -logOf (taylorVia ιₚ C.θ)

lemma constantCoeff_taylorVia_theta : constantCoeff (taylorVia ιₚ C.θ) = 1 := by
  rw [constantCoeff_taylorVia, C.theta_zero, map_one]

lemma constantCoeff_taylorVia_translatedX : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by
  rw [constantCoeff_taylorVia, translatedX, zero_add, sub_self, map_zero]

lemma derivative_taylorVia_theta :
    d⁄dX _ (taylorVia ιₚ C.θ) = -(taylorVia ιₚ C.θ * d⁄dX _ C.negLogTheta) := by
  rw [negLogTheta, map_neg, mul_neg, neg_neg,
    mul_derivative_logOf C.constantCoeff_taylorVia_theta]

/-- The linear coefficient of `g = -log θ` vanishes, since `θ'(0) = 0`. -/
lemma coeff_one_negLogTheta : coeff 1 C.negLogTheta = 0 := by
  have h_deriv : coeff 0 (d⁄dX _ C.negLogTheta) = 0 := by
    simpa [derivative_taylorVia, C.deriv_theta_zero, C.constantCoeff_taylorVia_theta] using
      congrArg constantCoeff C.derivative_taylorVia_theta
  simpa [coeff_derivative] using h_deriv

/-- The Taylor series at `0` of `x = C.translatedX`, i.e. of `℘(z + t) − ℘(t)`, with `ιₚ` applied to
its coefficients, is divisible by `X ^ 2` in `ℂ_p⟦X⟧`: it has no terms of degree below two. -/
lemma X_sq_dvd_taylorVia_translatedX : X ^ 2 ∣ taylorVia ιₚ C.translatedX := by
  -- Compare constant terms in `x' = 2 y + a₁ x`, where both `x` and `y` vanish at `0`.
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 := by
    simpa only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_add, map_mul, mul_zero,
      coeff_zero_eq_constantCoeff_apply, C.constantCoeff_taylorVia_translatedX,
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero] using
      congrArg (coeff 0) (C.derivative_taylorVia_translatedX ιₚ)
  refine X_pow_dvd_iff.2 fun n hn ↦ ?_
  interval_cases n <;> simp [h1, translatedX]

/-- Let `F δ s` be a series that depends continuously on `(δ, s)` and lies in `integralSeriesRing`,
the ring `𝒪[[y]]` of integral series in `y = translatedY`, at the pairs `(α, α ᾱ)` in `ℂ_p²`, with
`α` an integer of `K = ℚ(√-d)`. Then it lies in this ring at every limit of these pairs. -/
lemma mem_integralSeriesRing_of_mem_normPairClosure {F : ℂ_[p] → ℂ_[p] → ℂ_[p]⟦X⟧}
    (hF : Continuous F.uncurry)
    (h_base : ∀ a ∈ quadInt d, F (ιₚ a) (ιₚ (a * conj a)) ∈ C.integralSeriesRing) {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) : F δ s ∈ C.integralSeriesRing := by
  refine C.isSeriesGenerator_translatedY.isClosed.closure_subset
    (map_mem_closure (f := F.uncurry) hF h_pair ?_)
  rintro x ⟨a, ha, rfl⟩
  exact h_base a ha

variable [PrimeSevenModEight d]

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let `y(X)` be the
`ιₚ`-Taylor series at `0` of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. Then the rescaled series `y(δ X)` lies in `C.integralSeriesRing`, the ring
`𝒪[[y]]` of integral power series in `y(X)`. -/
lemma rescale_translatedY_mem_of_mem_normPairClosure {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) :
    rescale δ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  refine C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ _ ↦ rescale δ (taylorVia ιₚ C.translatedY))
    ((continuous_rescale _).comp continuous_fst) (fun a ha ↦ ?_) h_pair
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt ha)
  exact C.rescale_translatedY_mem_integralSeriesRing hN

end CMLattice

end New

end NegLogTheta

/-! ## The constant coefficient in one variable -/

section LogTheta

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The constant coefficient of a series in one variable, read as a multivariate series, is its
constant coefficient as a power series. -/
@[simp] lemma mvPowerSeries_constantCoeff_eq (g : ℂ_[p]⟦X⟧) :
    MvPowerSeries.constantCoeff g = constantCoeff g := rfl

end New

end LogTheta

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.Fin

namespace New

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

/-- For a linear form `c z` (`linearSeries c`), the series `y(c z)` has constant term zero; here
`y(z)` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through `ιₚ`. -/
lemma constantCoeff_translatedY_subst_linearSeries (c : X → ℂ_[p]) :
    constantCoeff ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c) _
    (by rw [constantCoeff_taylorVia, translatedY_zero, map_zero])

/-- The family of series `y(μ_i z)` can be substituted into a power series in the variables indexed
by `I`; here `y` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through
`ιₚ`, and `linearSeries (μ i)` is the linear form `μ_i z`. -/
lemma hasSubst_translatedY_subst (μ : I → X → ℂ_[p]) :
    HasSubst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) :=
  hasSubst_of_constantCoeff_zero fun i : I ↦
    C.constantCoeff_translatedY_subst_linearSeries (μ i)

/-- The ring `𝒪[[y(μ_i z)]]` of integral power series in the series `y(μ_i z)`, for a family of
linear forms `μ_i` and `y = translatedY`: the image of the series over `valRingCp p`, mapped into
`ℂ_[p]` by `seriesToCp`, under the substitution of the `y(μ_i z)`. -/
noncomputable def multiSeriesRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  ((substAlgHom (a := (taylorVia ιₚ C.translatedY).subst ∘ linearSeries ∘ μ)
    (C.hasSubst_translatedY_subst μ)).toRingHom.comp (seriesToCp (p := p))).range

/-- A series lies in `𝒪[[y(μ_i z)]]` if and only if it is `G(y(μ_i z))` for a series `G` with
coefficients in `valRingCp p`, the ring of integers of `ℂ_[p]`; `seriesToCp` is the inclusion of
these series into those over `ℂ_[p]`. -/
lemma mem_multiSeriesRing_iff : H ∈ C.multiSeriesRing μ ↔ ∃ G : MvPowerSeries I (valRingCp p),
    (seriesToCp G).subst
      (fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = H := by
  simp only [multiSeriesRing, RingHom.mem_range, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom, Function.comp_def]

lemma C_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : MvPowerSeries.C c ∈ C.multiSeriesRing μ :=
  C.mem_multiSeriesRing_iff.2 ⟨MvPowerSeries.C ⟨c, hc⟩, by
    rw [map_C, subst_C, Subring.subtype_apply]⟩

end CMLattice

end New

end EulerAdditionFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.FormalParameter
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The formal parameter

Let `d ≡ 7` mod `8` be a prime and `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`. Let `p` be a prime, `ιₚ : ℂ →+* ℂ_[p]` a fixed embedding and `𝒪` the valuation ring of
`ℂ_[p]`. Power series are in the variable `z`, which is `X` in the code; so the formal parameter is
written `T`.

* `New.CMLattice.isSeriesGenerator_formalParam`: the part `T` of `y` in degrees `≡ 1` mod `q - 1`
  generates `𝒪[[y]]`.
* `New.CMLattice.exists_scaled_formalParam`: for some `ϖ` of valuation `ρ_p` the series
  `Y = T(ϖ z) / ϖ` is integral, and `Y - Y ^ q ≡ z`, `Y ≡ ∑ z ^ q ^ j` mod `π_p`. The proof writes
  `T(π_p z) = π_p T + b₁ T ^ q + ⋯` with a unit `b₁` and takes `ϖ ^ (q - 1) = -π_p / b₁`.
* `New.CMLattice.rescale_mem_range_seriesToCp`, `New.CMLattice.norm_coeff_le_one_of_lt`: for
  `g ∈ 𝒪[[y]]` the series `g(ϖ z)` is integral, and `g` is integral in the degrees below `q`.

## Notation

* `q = primeNorm d p` is the norm of a prime of `K` above `p`.
* `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise; `piPrimeInt d` is its image in `𝒪`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of the coordinate function
  `C.translatedY`, moved to `ℂ_[p]` by the embedding `ιₚ`.
* `𝒪[[y]] = C.integralSeriesRing` is the ring of the series `g(y)` with `g` a series over `𝒪`.
* `ρ_p = varpiValuation d p` is the valuation of `π_p` divided by `q - 1`.

## Relation to the literature

Known result: multiplication by `π_p` on the formal group of a curve with complex multiplication is
an endomorphism in the sense of Lubin and Tate. That `b₁` is a unit follows from the bound for the
height of the formal group (`New.CMLattice.insepDegree_piPrime_le`), and the scaling is an
elementary consequence. Lubin–Tate, Formal complex multiplication in local fields.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsLocalRing

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]

/-- If `ζ ^ (q - 1) = 1`, where `q = primeNorm d p`, then the pair `(ζ, ζ ^ (p + 1))` is a limit in
`ℂ_[p] × ℂ_[p]` of pairs `(α, α ᾱ)` with `α` an integer of `ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  refine mem_normPairClosure_of_pow_eq d
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, hζ⟩).norm_eq_one ?_
  rw [← pow_sub_one_mul (Nat.ne_zero_of_lt (one_lt_primeNorm d p)), hζ, one_mul]

namespace CMLattice
variable (C : CMLattice d)

/-- For a prime `d ≡ 7 (mod 8)` and `q = primeNorm d p` (`p²` if `(p/d) = −1`, else `p`), if
`ζ ^ (q - 1) = 1` then `y(ζ z)` lies in the ring `𝒪[[y]] = C.integralSeriesRing` of integral series
in `y`. Here `y = taylorVia ιₚ C.translatedY` is the `p`-adic Taylor series at `0` of
`C.translatedY`, i.e. of `½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))`. -/
lemma rescale_translatedY_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    rescale ζ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing :=
  C.rescale_translatedY_mem_of_mem_normPairClosure (mem_normPairClosure_of_pow_eq_one hζ)

/-- The formal parameter `T`: the part in degrees `≡ 1` mod `q - 1` of `y`, the `p`-adic Taylor
series of `C.translatedY`, where `q = primeNorm d p`. -/
noncomputable def formalParam : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) 1 (taylorVia ιₚ C.translatedY)

/-- Let `d` be a prime `≡ 7` mod 8 and `p` a prime with a `p`-adic place `ιₚ`, and set
`q = primeNorm d p` (`p²` if `(p/d) = -1`, otherwise `p`). The formal parameter `T = C.formalParam`
is the part in degrees `≡ 1` mod `q - 1` of `y`, the `p`-adic Taylor series of `C.translatedY`. `T`
generates `C.integralSeriesRing = 𝒪[[y]]`: it has the form `X + ⋯`, and the ring consists exactly of
the series `g(T)` with `g` a power series over the valuation ring `𝒪` of `ℂ_[p]`. -/
lemma isSeriesGenerator_formalParam :
    IsSeriesGenerator C.integralSeriesRing (C.formalParam : ℂ_[p]⟦X⟧) := by
  -- `T` is the mean of the `ζ⁻¹ y(ζ z)` over `ζ ^ (q - 1) = 1`.
  have hy := C.isSeriesGenerator_translatedY (p := p)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (primeNorm d p - 1)
  have h_mem : C.formalParam ∈ C.integralSeriesRing := by
    rw [formalParam, congruencePart_eq_sum hζ]
    refine hy.smul_mem (by simp [(coprime_primeNorm_sub_one d p).norm_natCast_eq_one])
      (sum_mem fun i _ ↦ hy.smul_mem (by simp [(hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one]) ?_)
    exact C.rescale_translatedY_mem_of_pow_eq_one
      (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])
  refine hy.of_mem h_mem ?_ ?_
  · simp [formalParam, ← coeff_zero_eq_constantCoeff_apply, coeff_congruencePart]
  · simp [formalParam, coeff_congruencePart, hy.coeff_one, Nat.ModEq.refl]

lemma coeff_one_formalParam : coeff 1 (C.formalParam : ℂ_[p]⟦X⟧) = 1 :=
  C.isSeriesGenerator_formalParam.coeff_one

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting character on U(1), characters tamely ramified at split places, theta integrals

The subject is continuous characters of U(1)(𝔸), the norm-one adeles of a CM field E, with their
weights and tame parts (`New.AutChar.HasWeight`). Write x̄ for complex conjugation, w̄ for the place
conjugate to w, and υ for the splitting character of the Weil data (`New.WeilData`). The file first
computes the base change x ↦ μ(x / x̄) on local units. It then introduces characters tamely ramified
exactly at a set of split places, and defines the theta integral of a datum for an arbitrary pair
of characters.

## Main definitions and results

* `New.AutChar.HasWeight.baseChange_finPart_locIdele`: if μ has tame part ψ, w̄ ≠ w and ψ is trivial
  at w̄, the base change x ↦ μ(x / x̄) is given on local units at w by ψ_w.
* `New.AutChar.HasWeight.baseChange_finPart_locIdele_eq_one`: if w̄ = w and ψ_w is trivial, the
  base change is trivial on E_w^×.
* `New.WeilData.upsilonU1_hasWeight`, `New.WeilData.baseChange_upsilonU1`: on U(1), υ has weight 1
  and trivial tame part, and its base change is υ².
* `New.Exchange.SplitTameChar`: a character of positive weight, tamely ramified exactly on a
  nonempty set S of split places. `New.Exchange.SplitTameChar.semilocalChar` is its character at S.
* `New.Exchange.SplitTameChar.tameLocalChar`: the character at S is tame in the sense of
  `New.TameLocalChar`.
* `New.Exchange.thetaIntegral`: the integral over [U(T)] of the theta kernel of the dual pair
  (U(S), U(T)), for arbitrary characters a and b of U(1)(𝔸).

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.divStar`: The map x ↦ x / x̄ from ideles to norm-one adeles.

## Relation to the literature

The results of this file are known; see `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Base change at local units and the splitting character on U(1)

`New.locIdele` places any element of E_w^× at w in the ideles, with 1 at all other places.
-/

section SplittingCharOnU1

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.Complex _root_.OneMemClass

namespace New

variable {E : Type*} [Field E] [CMType E]
  {w : FinPlace E} {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-! ### Base change at local units -/

lemma AutChar.HasWeight.of_weight_eq (h : μ.HasWeight e ψ) {e' : InfinitePlace E → ℤ}
    (he : e = e') : μ.HasWeight e' ψ := by
  rwa [← he]

/-- Let `μ` be an automorphic character of `U(1)(𝔸)` for the CM field `E`, of weight `e` with tame
part `ψ` (residue characters `ψ_w` with `μ u = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for `u` with
integral finite part), and suppose `ψ` is trivial at the conjugate place `w̄` (`star w`). Let
`x ∈ E_w^×` be viewed as an idele at `w`, with `x` a local unit if `w` is split (`w̄ ≠ w`). Then
`x/x̄` has integral finite part, and the finite part of the base change `y ↦ μ(y/ȳ)` evaluated at
the finite idele `x` equals `ψ_w` of the finite part of `x/x̄` reduced mod `w`. -/
lemma AutChar.HasWeight.exists_baseChange_finPart_locIdele (hμ : μ.HasWeight e ψ)
    (hψ : ψ (star w) = 1) (x : (LocField w)ˣ) (hx : w.IsSplit → v x.val = 1) :
    ∃ h_int : (divStar (locFullIdele w x) : 𝔸 E).snd ∈ Ô E,
      μ.baseChange.finPart (locIdele w x) =
        ψ w (reduceAt w ⟨(divStar (locFullIdele w x) : 𝔸 E).snd, h_int⟩) := by
  classical
  -- `x / x̄` has component `1` at infinity and at all finite places other than `w` and `w̄`.
  have h_val (y : (LocField w)ˣ) (u : FinPlace E) :
      v ((locFullIdele w y : 𝔸 E).snd u) = if u = w then v (y : LocField w) else 1 := by
    aesop (add simp locFullIdele)
  -- It is integral: the valuations cancel if `w̄ = w`, and `x` is a unit otherwise.
  have h_int : (divStar (locFullIdele w x) : 𝔸 E).snd ∈ Ô E := by
    suffices h_le : ∀ u : FinPlace E,
        (if star u = w then if u = w then 1 else (v (x : LocField w))⁻¹
          else if u = w then v (x : LocField w) else 1) ≤ 1 by
      simpa [mem_Ô, h_val, ← map_inv, coe_divStar] using h_le
    -- If `w` is split, `v x = 1` and every value is `1`. Otherwise `w̄ = w`, so `star u = w`
    -- exactly when `u = w`, and the two valuations cancel at `w`.
    intro u
    by_cases h_split : w.IsSplit
    · simp [hx h_split]
    · have h_star_w : star w = w := not_not.mp h_split
      have h_star_iff : star u = w ↔ u = w := by rw [← h_star_w, star_inj, h_star_w]
      by_cases hu_eq : u = w <;> simp [hu_eq, h_star_iff, h_star_w]
  -- In the product that gives `μ (x / x̄)`, only the factor at `w` is left.
  have h_inf : ∏ u : InfinitePlace E, (divStar (locFullIdele w x) : 𝔸 E).fst u ^ e u = 1 := by
    simp [locFullIdele, ← map_inv, coe_divStar]
  have h_fin (u : FinPlace E) (hu : u ≠ w) :
      ψ u (reduceAt u ⟨(divStar (locFullIdele w x) : 𝔸 E).snd, h_int⟩) = 1 := by
    obtain rfl | hu_ne_star := eq_or_ne u (star w)
    · -- `ψ` is trivial at `w̄`, and the reduction is a unit (`isUnit_reduceAt_unitary`)
      simp [hψ, MulChar.one_apply]
    · simp [reduceAt, locFullIdele, ← map_inv, ← one_def, hu, hu_ne_star, RingHom.codRestrict,
        coe_divStar, star_singleAdele]
  refine ⟨h_int, (hμ.apply_eq _ h_int).trans ?_⟩
  rw [h_inf, one_mul, finprod_eq_single _ w h_fin]

/-- Let μ have weight e and tame part ψ, and let w be a finite place with w̄ ≠ w and ψ_{w̄}
trivial. Then the base change y ↦ μ(y/ȳ), at a local unit x placed at w, equals ψ_w(x mod
w). -/
lemma AutChar.HasWeight.baseChange_finPart_locIdele (hμ : μ.HasWeight e ψ) (hw : w.IsSplit)
    (hψ : ψ (star w) = 1) {x : (LocField w)ˣ} (hx : v x.val = 1) :
    μ.baseChange.finPart (locIdele w x) = ψ w (IsLocalRing.residue (LocInt w) ⟨x, hx.le⟩) := by
  obtain ⟨h_int, h_eq⟩ := hμ.exists_baseChange_finPart_locIdele hψ x fun _ ↦ hx
  -- As `w̄ ≠ w`, the component of `x / x̄` at `w` is `x`.
  have h_comp : reduceAt w ⟨(divStar (locFullIdele w x) : 𝔸 E).2, h_int⟩ =
      IsLocalRing.residue (LocInt w) ⟨x, hx.le⟩ := by
    simp [reduceAt, locFullIdele, ← map_inv, hw.symm, RingHom.codRestrict, coe_divStar,
      star_singleAdele]
  rw [h_eq, h_comp]

end New

end SplittingCharOnU1

/-!
## Characters tamely ramified at split places, local data and theta integrals

The theta integral is defined for an arbitrary pair of characters of U(1)(𝔸). For a character
tamely ramified at split places, its character at the ramified places is shown to be tame.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.WeylCharacterFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Laurent polynomials on the torus and Weyl's character and dimension formulas

Let `ε : n → ℤˣ` be a family of signs and `K = New.maxCompactU ε` the group of unitary matrices in
the unitary group of `New.signMatrix ε`. Its Weyl group consists of the permutations `w` with
`ε ∘ w = ε`. Laurent polynomials are the elements of `ℂ[n → ℤ]`; they are evaluated on the diagonal
torus by `New.Orbital.torusEval`.

## Main definitions and results

* `New.HCParam.rootProd l r`: the product `∏ (x_a - x_b)` over the pairs with `r (ε a) (ε b)` and
  `l b < l a`, where `r` is `Eq` for the compact roots and `Ne` for the noncompact roots.
  `New.Orbital.rootProd_mem_leadingMonomials` finds its top monomial, whose exponent
  `New.HCParam.lowerCount l r a` counts such `b`.
* `New.Orbital.alternant`, `New.Orbital.IsWeylAntisymm`: the alternants `∑ sgn(w) x ^ (μ ∘ w)` over
  the Weyl group, and functions of the exponent that are antisymmetric.
* `New.HCParam.kTypeChar`: the average over conjugation of the matrix coefficient
  `New.weightMinors ν` (a product of principal minors), divided by `New.HCParam.kTypeNormSq ν`.
* `New.Orbital.weyl_character_kTypeChar`, `New.Orbital.weyl_denominator`: Weyl's character and
  denominator formulas for `K`. The first joins
  `New.Orbital.exists_kTypeChar_diagTorusK_eq_torusEval` (the character is a Laurent polynomial) and
  `New.Orbital.torusEval_rootProd_mul_kTypeChar_eq_alternant` (the formula).
* `New.weyl_dimension_formula`: Weyl's dimension formula for `U(n)`.
* `New.Variety.trace_weylRep`: Weyl's character formula at a tuple `g` of invertible matrices with
  distinct eigenvalues, reduced to the diagonal case `New.weyl_character` by conjugation.

Notions from other files:
* `New.HCParam ε`: integer vectors `n → ℤ`, used as weights and as doubled parameters `l = 2λ`.
* `New.HCParam.lowestKType`: the integer vector `Λ = λ + ρ - 2ρ_c` for a parameter `l = 2λ`, the
  highest weight of the lowest `K`-type. With all signs `1` one has `ρ_c = ρ`.
* `New.weylRep κ e`: the representation of `∏_τ GL(n_τ)` sending `g` to `∏_τ det(g_τ) ^ e_τ` times
  the Schur matrix `New.schur κ g`.

## Relation to the literature

Known result: Weyl character formula for U(n) and products of unitary groups. Here the formula for
`K` is deduced from the one for Schur modules at diagonal matrices (`New.weyl_character`): by
Schur's lemma, normalised means over conjugation of products of principal minors are traces of
twisted Schur modules. The dimension formula is obtained by a limit at 1, and the formula for
`∏_τ GL_a(ℂ)` at elements with distinct eigenvalues by diagonalisation. Source: H. Weyl, The
Classical Groups (1939), ch. VII; Fulton and Harris, Representation Theory (1991), Lectures 24-25.

See also `Lib.DiscreteSeries.Character.FormalDegree`.
-/

noncomputable section

namespace New.Orbital

/-!
## Laurent polynomials on the torus, Weyl denominators and alternants

`New.IsKDominant ε (-l) ν` says `ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. `δ` is
`New.HCParam.lowerCount l Eq`, the top exponent of the product over the compact roots.
-/

section LaurentAlternants

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int _root_.AddMonoidAlgebra _root_.UnitAddTorus _root_.AddCircle _root_.Equiv _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.HCParam

variable {n : Type} [Fintype n] [DecidableEq n]

/-- For a tuple `x` of unit complex numbers, the algebra homomorphism from Laurent polynomials to
`ℂ` sending the monomial of exponent `γ` to `∏ x_a ^ γ_a`. -/
def torusEval (x : n → Circle) : ℂ[n → ℤ] →ₐ[ℂ] ℂ :=
  lift ℂ ℂ (n → ℤ)
    { toFun (γ : Multiplicative (n → ℤ)) := ∏ a : n, (x a : ℂ) ^ γ.toAdd a
      map_one' := by simp
      map_mul' := by simp [zpow_add₀, prod_mul_distrib] }

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-! ### Top monomials, alternants and class functions -/

section

omit [DecidableEq n]

@[fun_prop]
lemma continuous_torusEval : Continuous fun x : n → Circle ↦ torusEval x P := by continuity

end

/-! ### Antisymmetric functions and dominant weights -/

end LaurentAlternants

/-! ## Characters of K-types and Weyl's character formula for K -/

end New.Orbital

/-!
## Weyl's dimension formula for U(n)

`New.weyl_dimension_formula` evaluates `Λ.kTypeNormSq = ∫ |New.weightMinors Λ k|² dk` over `U(n)`
(all signs `1`). In the classical theory this is the reciprocal of the dimension of the
representation of highest weight `Λ = λ - ρ`, where `ρ` is half the sum of the positive roots.
-/

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `New.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `New.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.BlockEmbeddings
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

/-- For an embedding u of index sets, multiplying T on the left by the transpose of
`inclMatrix R u` selects the rows of T indexed by u. -/
lemma inclMatrix_transpose_mul (u : r ↪ n) :
    (inclMatrix R u)ᵀ * T = T.submatrix u id := by
  ext i j
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]

@[simp]
lemma inclMatrix_transpose_mul_self [DecidableEq r] (u : r ↪ n) :
    (inclMatrix R u)ᵀ * inclMatrix R u = 1 := by
  rw [inclMatrix_transpose_mul, inclMatrix, submatrix_submatrix]
  exact submatrix_one_embedding u

variable [Fintype r]

/-- The transpose of `inclMatrix R u` cancels `inclMatrix R u` on the left of a product. -/
lemma inclMatrix_transpose_mul_cancel_left [DecidableEq r] (u : r ↪ n) (A : Matrix r n' R) :
    (inclMatrix R u)ᵀ * (inclMatrix R u * A) = A := by
  rw [← Matrix.mul_assoc, inclMatrix_transpose_mul_self, Matrix.one_mul]

/-- For an embedding u of index sets, the homomorphism GL_r(R) → GL_n(R), g ↦ diag(g, 1), with g
acting on the indices in the image of u. -/
@[local simp]
def extendGL [DecidableEq r] (u : r ↪ n) : GL r R →* GL n R :=
  Units.map
    { toFun g := 1 + inclMatrix R u * (g - 1) * (inclMatrix R u)ᵀ
      map_one' := by simp
      map_mul' g h := by
        -- With `P = inclMatrix R u`, the product is `1 + P * X * Pᵀ` for this `X = g * h - 1`.
        have h_sum : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
        rw [h_sum]
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc,
          inclMatrix_transpose_mul_cancel_left] }

/-- For the embedding g ↦ diag(g, 1), the columns indexed by u of the image of g are the columns
of g, extended by zero. -/
@[simp]
lemma extendGL_mul_inclMatrix [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val * inclMatrix R u = inclMatrix R u * g.val := by
  simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_sub]

attribute [local instance] Prop.linearOrder

end New

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-- The block embedding a ↦ diag(a, 1) of U(diag ε) into the unitary group of the concatenated
signs (ε, η). -/
@[simps! apply_coe_val]
noncomputable def New.U.inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ε : n → ℤˣ) (η : m → ℤˣ) :
    U (signMatrix ε) →* U (signMatrix (Sum.elim ε η)) :=
  (sum (signMatrix_sum ε η)).comp (MonoidHom.inl (U (signMatrix ε)) (U (signMatrix η)))

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

section BlockEmbeddingNorm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {ε' : m → ℤˣ}

/-- The L² operator norm of diag(x, b) is the larger of the norms of x and b. -/
@[simp]
theorem New.norm_fromBlocks_zero_zero (x : Matrix n n ℂ) (b : Matrix m m ℂ) :
    ‖fromBlocks x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by
  -- `(x, b) ↦ fromBlocks x 0 0 b` is an injective star homomorphism of C⋆-algebras, so an isometry
  let φ : Matrix n n ℂ × Matrix m m ℂ →⋆ₙₐ[ℂ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    { toFun p := fromBlocks p.1 0 0 p.2
      map_smul' := by simp [fromBlocks_smul]
      map_zero' := fromBlocks_zero
      map_add' := by simp [fromBlocks_add]
      map_mul' := by simp [fromBlocks_multiply]
      map_star' := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose] }
  exact NonUnitalStarAlgHom.norm_map φ (fun p q h ↦ by simpa [φ, Prod.ext_iff] using h) (x, b)

/-- For families of signs ε and ε', the embedding a ↦ diag(a, 1) of U(diag ε) into
U(diag(ε, ε')) is a proper map. -/
@[fun_prop]
theorem New.DiscreteSeries.isProperMap_inl : IsProperMap (U.inl ε ε') := by
  -- Followed by the continuous map "upper left block", `U.inl` is the closed embedding of the
  -- unitary group in the matrices.
  have h_val (g : U (signMatrix ε)) : (U.inl ε ε' g).val.val = fromBlocks g.val.val 0 0 1 := by
    simp
  have h_cont : Continuous (U.inl ε ε') := by
    simp only [continuous_U_iff_matrix, h_val]
    fun_prop
  exact isProperMap_of_comp_of_t2 h_cont (g := fun g ↦ g.val.val.submatrix .inl .inl)
    (by fun_prop) isClosedEmbedding_U.isProperMap

end BlockEmbeddingNorm

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

variable {E : Type}
  [Field E]
  [NumberField E]
  [IsCMField E]
  {n : Type}
  [Fintype n]
  [DecidableEq n]
  {𝔑 : 𝓞 E}
  {d₀ : ℕ}
  {k W : Type}
  [CommRing k]
  [AddCommGroup W]
  [Module k W]
  {π : Representation k (GL n (𝔸f E)) W}
  {w : SplitFinPlace E}
  (g : GL n (LocField w.1))
  {x : W}

/-! ### The level, place by place -/

/-- A similitude g in GL_n(Ô) lies in the principal level K(𝔑) if at each place u dividing 𝔑 it
has the same u-component as some element of K(𝔑). -/
lemma mem_levelGU_of_map_evalAt_eq {g : GL n (𝔸f E)} (hGU : g ∈ GU E n) (hint : g ∈ intGL n (Ô E))
    (h_places : ∀ u : FinPlace E, 𝔑 ∈ u.asIdeal → ∃ κ ∈ levelGU n 𝔑,
      g.map (evalAt u) = κ.map (evalAt u)) :
    g ∈ levelGU n 𝔑 := by
  -- Divisibility of an entry of `g - 1` by `𝔑` is read at the places `u` that divide `𝔑`, and
  -- there `g` agrees with an element `κ` of the level.
  have h_entry (i j : n) : (g.1 - 1) i j ∈ Ô E ∙ algebraMap (𝓞 E) (𝔸f E) 𝔑 := by
    refine mem_span_iff_valuation_le.mpr ⟨?_, fun u hu ↦ ?_⟩
    · aesop (add simp [mem_intGL, Matrix.one_apply])
    obtain ⟨κ, hκ, h_loc⟩ := h_places u hu
    have hκ_entries : ∀ i j : n, (κ.1 - 1) i j ∈ Ô E ∙ algebraMap (𝓞 E) (𝔸f E) 𝔑 :=
      (Subgroup.mem_inf.mp hκ).right.right
    obtain ⟨-, hκ_le⟩ := mem_span_iff_valuation_le.mp (hκ_entries i j)
    have h_entry_u : g.1 i j u = κ.1 i j u := congrArg (fun M : GL n (LocField u) ↦ M.1 i j) h_loc
    simpa [h_entry_u] using hκ_le u hu
  exact ⟨hGU, hint, h_entry⟩

/-! ### The Hecke elements -/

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

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.NumberField _root_.Submodule _root_.GRHReadable.New.Variety _root_.FractionalIdeal _root_.Module _root_.LinearMap _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.CategoryTheory.MonoidalCategory

section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

/-- For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
elements, where N(I) is the absolute norm and |n| the size of the index set. -/
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    Nat.card (torsionBySet (𝓞 E) (AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n := by
  classical
  -- Under `frameTorsionClass 1 : Eⁿ → AdelicTorsion E n`, onto with kernel `𝓞ⁿ`, the `I`-torsion is
  -- the image of `(I⁻¹)ⁿ`. So it is `(I⁻¹ ⧸ 𝓞)ⁿ`, and `I⁻¹ ⧸ 𝓞 ≃ 𝓞 ⧸ I`.
  let 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := I
  have h𝔞 : 𝔞 ≠ 0 := coeIdeal_ne_zero.2 hI
  let J : 𝔞⁻¹.coeToSubmodule →ₗ[𝓞 E] E := 𝔞⁻¹.coeToSubmodule.subtype
  have h_comap : (torsionBySet (𝓞 E) (AdelicTorsion E n) I).comap (frameTorsionClass 1) =
      (J.compLeft n).range := by
    -- the class of `y` is killed by `I` iff `c * y i ∈ 𝓞` for all `c ∈ I` and `i`
    ext
    simp_rw [Submodule.mem_comap, mem_torsionBySet_iff, ← map_smul, ← mem_ker]
    simp [ker_frameTorsionClass_one, J, 𝔞, range_compLeft, mem_inv_iff h𝔞, Algebra.smul_def,
      mul_comm, forall_comm (α := n)]
  have h_index : (comap J 1).toAddSubgroup.index = I.absNorm := by
    -- `e : 𝔞⁻¹ ⧸ 1 ≃ 1 ⧸ 𝔞`, since `𝔞⁻¹ * 𝔞 = 1 * 1`
    let A : Submodule (𝓞 E) E := (𝔞⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let B : Submodule (𝓞 E) E := (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    let C : Submodule (𝓞 E) E := 𝔞
    have e : (↥A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (↥B ⧸ C.comap B.subtype) :=
      quotientEquiv 𝔞⁻¹ 1 1 𝔞 (by simp [h𝔞]) (by simp [𝔞, mem_inv_iff h𝔞]) coeIdeal_le_one
        h𝔞 (inv_ne_zero h𝔞)
    let ι : 𝓞 E →+ E := AddSubgroupClass.subtype (integralClosure ℤ E)
    calc
      _ = (I.toAddSubgroup.map ι).relIndex (.map ι ⊤) := by
        -- `using!`: the index is the cardinality of the quotient only after unfolding
        -- `AddSubgroup.index` and the coercions of the fractional ideals
        simpa [ι, 𝔞, A, B, C] using! card_congr e.toEquiv
      _ = I.toAddSubgroup.relIndex ⊤ := relIndex_map_map_of_injective _ ⊤ Subtype.val_injective
      _ = I.absNorm := relIndex_top_right _
  -- the torsion is `(I⁻¹)ⁿ` modulo the vectors in `𝓞ⁿ`, a subgroup whose index is a product
  calc Nat.card (torsionBySet (𝓞 E) (AdelicTorsion E n) I)
    _ = Nat.card (frameTorsionClass (E := E) (n := n) 1 ∘ₗ J.compLeft n).range := by
      rw [range_comp, ← h_comap, map_comap_eq_of_surjective frameTorsionClass_surjective]
    _ = (AddSubgroup.pi Set.univ fun _ : n ↦ (comap J 1).toAddSubgroup).index := by
      rw [← card_congr (quotKerEquivRange _).toEquiv, ker_comp, ker_frameTorsionClass_one]
      rfl
    _ = I.absNorm ^ Fintype.card n := by simp [index_pi, h_index]

end

end New

/-! ## Levels for finitely many isogenies, torsion classes and finite index -/

section TowerLevels

open _root_.NumberField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Submodule _root_.nonZeroDivisors

namespace New.Variety

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  (𝔪 : (𝓞 E)⁰)

@[simp]
lemma levelGU_inf_one : levelGU n 𝔑 ⊓ levelGU n 1 = levelGU n 𝔑 :=
  -- No place divides the level `1`, so the local condition is empty.
  inf_eq_left.mpr fun _ hg ↦ mem_levelGU_of_map_evalAt_eq (Subgroup.mem_inf.mp hg).left
    (Subgroup.mem_inf.mp hg).right.left fun w hw ↦ (w.isPrime.one_notMem hw).elim

/-- For a non-zero element 𝔪 of O_E, the set of non-zero elements of (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ
killed by 𝔪. -/
abbrev NonzeroTorsion (n : Type) : Type := {s : torsionBy (𝓞 E) (AdelicTorsion E n) 𝔪.val // s ≠ 0}

/-- For a non-zero element 𝔪 of O_E, the 𝔪-torsion of (𝔸_f / Ô)ⁿ is finite. -/
instance finite_torsionBy : Finite (torsionBy (𝓞 E) (AdelicTorsion E n) 𝔪.1) := by
  apply Nat.finite_of_card_ne_zero
  rw [← torsionBySet_span_singleton_eq, card_torsionBySet_adelicTorsion (by simp)]
  simp

end New.Variety

end TowerLevels

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.KernelReduction
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.specOver end GRHReadable.New.specOver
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.Submodule _root_.CommRingCat _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.TrivSqZeroExt _root_.DualNumber _root_.CategoryTheory.AddMonObj _root_.Module _root_.GRHReadable.New.specOver _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {V : ValuationSubring ℂ} {k : Type} [Field k]
  {φ : V →+* k} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {x : ThetaObject X (Spec (CommRingCat.of k))}
  {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
  {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (G : C →ₐ[k] C')

variable (x C) in
/-- For an object `x` over a field `k` and a `k`-algebra `C`, the `𝓞 E`-module of `C`-points of
`x.groupScheme` killed by the kernel of `x.baseHom`. -/
noncomputable abbrev placeTorsion : Submodule (𝓞 E) (specOver k C ⟶ x.groupScheme) :=
  torsionBySet (𝓞 E) (specOver k C ⟶ x.groupScheme) (ker x.baseHom)

/-- The map from `placeTorsion x C` to `placeTorsion x C'` induced by a homomorphism `G : C → C'` of
`k`-algebras: a point `Spec C ⟶ x.groupScheme` is composed with `Spec G : Spec C' ⟶ Spec C`. -/
noncomputable def placeTorsionMap : placeTorsion x C →ₗ[𝓞 E] placeTorsion x C' where
  toFun := fun ⟨y, hy⟩ ↦ ⟨specOver.map G ≫ y, by simp_all [← ModuleObj.comp_smul]⟩
  map_add' := by simp [comp_add]
  map_smul' := by simp

@[simp]
lemma placeTorsionMap_comp {C'' : Type} [CommRing C''] [Algebra k C''] (ψ : C'' →ₐ[k] C)
    (y : placeTorsion x C'') :
    placeTorsionMap (G.comp ψ) y = placeTorsionMap G (placeTorsionMap ψ y) :=
  Subtype.ext (map_comp_assoc ..).symm

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Deformation.TangentCount
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.specOver end GRHReadable.New.specOver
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

open _root_.Algebra _root_.Polynomial _root_.AlgebraicGeometry _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fintype _root_.IsAlgClosed _root_.LinearMap _root_.minpoly _root_.GRHReadable.New.specOver _root_.Module _root_.Submodule _root_.RingHom _root_.Algebra.RingHom _root_.TrivSqZeroExt _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Module.Quotient _root_.Submodule.Quotient _root_.Ideal.Quotient _root_.FiniteField _root_.IsLocalRing _root_.Module.IsLocalRing _root_.CategoryTheory.CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

attribute [local instance low] Fintype.ofFinite in
/-- If x ↦ x^i, for a natural number i, is F-linear on an algebraically closed extension k of a
finite field F, then i is a power of |F|. -/
lemma mem_powers_card_of_isLinearMap_pow (F : Type*) {i : ℕ} [Field F] [Finite F] [Algebra F k]
    (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by
  -- Let `q = card F`. The fixed points of the `F`-linear map `x ↦ x ^ (q * i)` are the `q * i`
  -- roots of a separable polynomial, and a finite `F`-space has a power of `q` elements.
  let P : F[X] := X ^ (Fintype.card F * i) - X
  have h_sep : P.Separable := galois_poly_separable _ _ (ringChar.dvd (by simp))
  -- `x ↦ x ^ i` sends `0` to `0`, so `i ≠ 0`, and `card F > 1`.
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ frobeniusAlgHom F k
  -- the fixed points of `Φ` are the roots of `P`
  have h_roots : rootSet P k = (Φ.fixedSubmodule : Set k) := by
    simp [Φ, P, Set.ext_iff, mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (rootSet P k) h_roots
  let V_fintype : Fintype V := rootSetFintype _ k
  have h_card : Fintype.card F * i = Fintype.card F ^ finrank F V := calc
    _ = P.natDegree := (X_pow_card_sub_X_natDegree_eq F h_two).symm
    _ = Fintype.card V := (card_rootSet_eq_natDegree h_sep (splits _)).symm
    _ = _ := card_eq_pow_finrank
  -- The exponent is not `0`, so one factor `q` cancels.
  have h_pos : finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨finrank F V - 1, by simpa using h_pow⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Deformation.TangentBound
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.IsGroupBaseChange end GRHReadable.New.IsGroupBaseChange
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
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

section DrinfeldLifting

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.Ideal.Quotient _root_.AlgebraicGeometry.Scheme _root_.DualNumber _root_.NumberField _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.IsGroupBaseChange

variable {E k : Type} [Field E] [CMBase E] {D : PEL E} [Field k]
  {Z : Scheme} {σ : Z ⟶ Spec (of (𝓞 E))} {Y : ThetaFamily D Z σ} {x₀ : ThetaObject Y (Spec (of k))}
  {x x' : ThetaObject Y (Spec (of (TrivSqZeroExt k k)))}
  (hq : IsPullbackAlong (sqZeroReduction k k) x₀ x)
  (hq' : IsPullbackAlong (sqZeroReduction k k) x₀ x')

/-- The T-points y of `x.groupScheme` and y' of `x'.groupScheme` agree modulo ε: on every affine
k-scheme Spec B mapping to T through the closed point of `Spec k[ε]`, their restrictions are the
same point of the abelian scheme of the family. The arguments `hq` and `hq'` fix the two
deformations `x` and `x'` of `x₀`; `pointEquiv` sends a point of `x.groupScheme` to the
corresponding point of the abelian scheme of the family. -/
@[local simp]
def AgreeModEps (T : Over (Spec (of (TrivSqZeroExt k k)))) (y : T ⟶ x.groupScheme)
    (y' : T ⟶ x'.groupScheme) : Prop :=
  ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (of k))
      (t : Over.map (sqZeroReduction k k) (Over.mk b) ⟶ T),
    x.isGroupBaseChange.pointEquiv (t ≫ y) =
      homMk (𝟙 (Spec B)) ≫ x'.isGroupBaseChange.pointEquiv (t ≫ y')

end DrinfeldLifting

/-! ## Homomorphisms of deformations that reduce to multiplication by `a` -/

end New.Variety

/-!
## The tangent bound for deformations with no constant direction

An object `x` has the abelian scheme `x.groupScheme` and the ring map `x.baseHom` from `𝓞 E`.

Idea: lift the `𝔭`-torsion points of `x₀.groupScheme` (`𝔭 = ker x₀.baseHom`) with values in a local
`k`-algebra `C` to points of `x.groupScheme` over `C ⊕ Hom(M, C)`, multiply by an element of `𝔭` and
take logarithms. These maps bound the dimension, and a direction that they all kill is constant.
-/

namespace New.Variety.TangentBound

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.IsGroupBaseChange _root_.CommRingCat _root_.DualNumber _root_.Module _root_.Dual _root_.Module.Dual _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.RingHom _root_.Algebra _root_.CategoryTheory.Algebra

variable {E k M : Type} [Field E] [CMBase E] {D : PEL E} [Field k] {Z : Scheme}
  {σ : Z ⟶ Spec (of (NumberField.RingOfIntegers E))} [AddCommGroup M] [Module k M]
  {X : ThetaFamily D Z σ} {x₀ : ThetaObject X (Spec (of k))}
  {x : ThetaObject X (Spec (of (TrivSqZeroExt k (M →ₗ[k] k))))}
  (hp : IsPullbackAlong (sqZeroReduction k (M →ₗ[k] k)) x₀ x) ⦃C : Type⦄ {C' : Type _} [CommRing C]
  [Algebra k C] [CommRing C'] [Algebra k C'] (φ : C →ₐ[k] C')

/-! ### The rings `C ⊕ Hom(M, C)` and lifts of points -/

/-- For a k-algebra map φ: C → C', the ring homomorphism C ⊕ Hom_k(M,C) → C' ⊕ Hom_k(M,C') of
trivial square-zero extensions given by φ and composition with φ. -/
@[simps]
def sqZeroMap : TrivSqZeroExt C (M →ₗ[k] C) →+* TrivSqZeroExt C' (M →ₗ[k] C') where
  toFun x := inl (φ x.fst) + inr (φ ∘ₗ x.snd)
  map_one' := by aesop
  map_mul' := by aesop
  map_zero' := by aesop
  map_add' := by aesop

/-! ### The bound -/

end New.Variety.TangentBound

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.TorusModel
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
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

namespace New.ThetaObject.TorusModel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.LinearMap _root_.Submodule _root_.NumberField _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.AlgebraicGeometry _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.AddChar _root_.AddChar _root_.IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec ⟨O⟩)}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  {Y : PeriodMap D g ℓ V} (m : y.TorusModel Y)

/-! ### The full structure of a model -/

/-- A ring homomorphism `φ : O → ℂ` acts on roots of unity through a unit of Ẑ. Here `ψf E` is the
standard additive character of the finite adeles of `E`, whose values are roots of unity. There is
a unit `ε` of Ẑ such that each value `ψf E t` is the image of some `c ∈ O` with
`φ c = ψf E (t ε)`. -/
lemma exists_unit_on_roots_of_unity (φ : O →+* ℂ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ t : 𝔸f E, ∃ c : O,
      algebraMap O ℂ c = ψf E t ∧ φ c = ψf E (t * finAdeleIncl ℚ E ε) := by
  -- Roots of unity are integral, so they lie in `O`: `ζ z` is the preimage of `z`.
  have h_lift (z : ℂ) (hz : IsOfFinOrder z) : ∃ c : O, algebraMap O ℂ c = z :=
    isIntegral_iff (R := O).mp
      ((IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr hz)).tower_top
  choose! ζ hζ using h_lift
  -- The sets `C t` of pairs `(ε, ε')` with `φ (ζ (ψf E t)) = ψf E (t ε)` and
  -- `ψf E (t ε ε') = ψf E t` are closed; by compactness of `Ẑ × Ẑ` it is enough to treat finitely
  -- many `t` at a time.
  let ι : 𝔸f ℚ →+* 𝔸f E := finAdeleIncl ℚ E
  let C (t : 𝔸f E) : Set (𝔸f ℚ × 𝔸f ℚ) :=
    {p : 𝔸f ℚ × 𝔸f ℚ |
      φ (ζ (ψf E t)) = ψf E (t * ι p.fst) ∧ ψf E (t * ι (p.fst * p.snd)) = ψf E t}
  have hC_closed (t : 𝔸f E) : IsClosed (C t) := by
    apply (isClosed_eq _ (.subtype_val _)).and (isClosed_eq ..) <;> fun_prop
  have h_fin (U : Finset (𝔸f E)) : ((Ô ℚ : Set _) ×ˢ (Ô ℚ : Set _) ∩ ⋂ t ∈ U, C t).Nonempty := by
    -- All `ψf E t`, `t ∈ U`, are `N`-th roots of unity.
    obtain ⟨N, hN, hU⟩ := exists_forall_mul_mem_Ô fun t : U ↦ (t : 𝔸f E)
    have hN_ne : NeZero N := ⟨hN⟩
    have h_inj : Function.Injective (algebraMap O ℂ) := IsFractionRing.injective O ℂ
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω N := ⟨_, isPrimitiveRoot_exp N hN⟩
    have hω_alg : algebraMap O ℂ (ζ ω) = ω := hζ ω (hω.isOfFinOrder hN)
    have hζω : IsPrimitiveRoot (ζ ω) N := .of_map_of_injective (by rwa [hω_alg]) h_inj
    -- `φ (ζ ω)` is a root of the cyclotomic polynomial, so it and `ω` are powers of each other.
    have hφω : IsPrimitiveRoot (φ (ζ ω)) N := by
      rw [← isRoot_cyclotomic_iff, ← map_cyclotomic N φ]
      exact (hζω.isRoot_cyclotomic hN.pos).map
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hφω.pow_eq_one
    obtain ⟨l, -, hl⟩ := hφω.eq_pow_of_pow_eq_one hω.pow_eq_one
    refine ⟨(k, l), by simp, Set.mem_biInter fun t ht ↦ ?_⟩
    have ht_alg : algebraMap O ℂ (ζ (ψf E t)) = ψf E t := hζ _ (isOfFinOrder_ψf t)
    have ht_pow : ζ (ψf E t) ^ N = 1 := by
      apply h_inj
      simp [ht_alg, ← Circle.coe_pow, ← map_nsmul_eq_pow, ψf_eq_one_of_mem (hU ⟨t, ht⟩)]
    -- So `ζ (ψf E t)` is a power of `ζ ω`: `φ` acts on it as the `k`-th power, undone by `l`.
    obtain ⟨a, -, ha⟩ := hζω.eq_pow_of_pow_eq_one ht_pow
    have h_act : φ (ζ (ψf E t)) = ψf E t ^ k := by grind [pow_right_comm]
    have h_undo : ((ψf E t : ℂ) ^ k) ^ l = ψf E t := by grind [pow_right_comm]
    -- Without the flag, `simp` turns the `•` of `← nsmul_eq_mul'` back into a product.
    simpa [C, ι, Circle.ext_iff, -nsmul_eq_mul, ← nsmul_eq_mul', map_nsmul_eq_pow] using
      And.intro h_act h_undo
  obtain ⟨⟨ε, ε'⟩, ⟨hε, hε'⟩, h_mem⟩ :=
    (isCompact_Ô.prod isCompact_Ô).inter_iInter_nonempty C hC_closed h_fin
  rw [Set.mem_iInter] at h_mem
  -- `ψf` separates finite adeles, so `ε * ε' = 1`.
  have h_unit : ε * ε' = 1 :=
    adeleMap_injective (algebraMap _ E) (eq_of_forall_ψf_mul_eq fun t ↦ by
      simpa [ι] using (h_mem t).right)
  exact ⟨.mkOfMulEqOne ⟨ε, hε⟩ ⟨ε', hε'⟩ (Subtype.ext h_unit), fun t ↦
    ⟨ζ (ψf E t), hζ (ψf E t) (isOfFinOrder_ψf t), (h_mem t).left⟩⟩

/-- Two rational vectors `a`, `b` give the same point of `y.groupScheme` (the images of their
periods under the uniformisation of the model `m`) exactly when their torsion classes g⁻¹a and g⁻¹b
in (𝔸_f / Ô)ⁿ agree. -/
lemma expMap_periodPoint_eq_iff (a b : D.Index → E) :
    m.uniformisation.expMap (Y.periodPoint a) = m.uniformisation.expMap (Y.periodPoint b) ↔
      Variety.frameTorsionClass g a = Variety.frameTorsionClass g b := by
  simpa [← m.lattice_eq, sub_eq_zero] using Y.sub_mem_periodLattice_iff (y := a) (z := b)

/-- The full structure of a model: the class of g⁻¹a in (𝔸_f / Ô)ⁿ, for a in Eⁿ, is sent to the
torsion section `expMap (Q (toRealVectors a))`, computed at the chosen rational lift `ratLift g` of
the class. -/
noncomputable def fullStructure : y.FullLevelStructure where
  torsionPoint :=
    { toFun x := m.uniformisation.expMap (Y.periodPoint (ratLift g x))
      map_add' := by simp [m.expMap_periodPoint_eq_iff, ← map_add, map_add (frameTorsionClass g)]
      map_smul' := by simp [← equivariant, ← toRealVectors_smul, m.expMap_periodPoint_eq_iff] }
  injective _ := by simp [m.expMap_periodPoint_eq_iff]
  levelPoints_eq := m.level_eq
  weil_pairing ι := by
    -- The frame `g` scales the form by a unit `a`, and `ι` acts on roots of unity through `ε`.
    obtain ⟨a, ha⟩ := Y.isFrameFor
    obtain ⟨ε, hε⟩ := exists_unit_on_roots_of_unity (E := E) ι
    refine ⟨a * ε, fun k s t hs ht ↦ ?_⟩
    obtain ⟨c, hc, hιc⟩ := hε (finAdeleIncl ℚ E a * (k * xiForm D.ξ s t))
    refine ⟨c, by simpa [mul_right_comm] using hιc, fun Φ Ψ hΦ hΨ ↦
      (lift_commutator_iff_weil_pairing _ m.hasThetaCoords hΦ hΨ).2 ?_⟩
    -- It remains to see that `c` is `Real.fourierChar` of `polarisationForm` at `s'` and `k • t'`,
    -- where `s'`, `t'` are rational lifts of the classes of `s` and `t`.
    -- `fourierChar_polarisationForm` rewrites this through `ψf`.
    set s' := ratLift g (torsionClass s) with hs'
    set t' := ratLift g (torsionClass t) with ht'
    have h_repr :
        ψf E (finAdeleIncl ℚ E a * xiForm D.ξ (frameCoords g s') (frameCoords g (k • t'))) =
          Real.fourierChar (polarisationForm D Y.formMatrix (toRealVectors s')
            (toRealVectors (k • t'))) :=
      (fourierChar_polarisationForm ha s' (k • t')).symm
    -- Up to the main term, the form pairs integral vectors, on which `ψf` is trivial
    -- (`D.mem_dualTorsion`).
    have h_form (ξ : E) (v : D.Index → E) (w : D.Index → 𝔸f E) :
        xiForm ξ (frameCoords g v) (k • w) =
          k * xiForm ξ s t + xiForm ξ (k • s) (w - t) + xiForm ξ (frameCoords g v - s) (k • w) := by
      simp [star_trivial, xiForm, -nsmul_eq_mul]
      grind
    simpa [hc, hs, ht, hs', ht', h_form, mul_add, map_add_eq_mul, (ψf_unit_mul_eq_one_iff _).2,
      (D.mem_dualTorsion _).1, Y.riemannForm_eq, -nsmul_eq_mul, ← frameTorsionClass_apply,
      Circle.ext_iff] using h_repr

/-! ### The dual lattice and the multiplier of a model -/

end New.ThetaObject.TorusModel

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- A universal object for the PEL data D: a theta family 𝒜 → S with S projective and smooth of
relative dimension n - 1 over R, where n = `card D.Index`, and a dense set of complex points of S
whose fibres are uniformised by tori. The points are indexed by pairs a = (f, b) of an analytic
family of tori f and a parameter b; the uniformisations are holomorphic in b on the domain
`f.domain` of f. -/
structure Variety.UniversalFamily (D : PEL E) (R : Subalgebra (𝓞 E) E) where
  /-- The ring `R` is a Dedekind domain. -/
  isDedekindDomain : IsDedekindDomain R
  /-- The base S, a scheme over Spec R. -/
  base : Over (Spec ⟨R⟩)
  /-- The theta family: an abelian scheme 𝒜 = `family.total` over the base S = `base.left`. -/
  family : ThetaFamily D base.left (base.hom ≫ specMap (algebraMap (𝓞 E) R))
  /-- S is projective over `R`. -/
  hasProjEmbedding : HasProjEmbedding base.hom
  /-- S is smooth over `R` of relative dimension n - 1, where n is `card D.Index`. -/
  smooth : SmoothOfRelativeDimension (card D.Index - 1) base.hom
  /-- The complex point of S attached to a pair (f, b) of an analytic family `f` and a parameter
  `b`. -/
  obj : AnalyticFamily D × BallBase D.Index → (specOver R ℂ ⟶ base)
  /-- The fibre over `obj a` is modelled on the torus of the family `a.1` at the parameter `a.2`. -/
  model (a : AnalyticFamily D × BallBase D.Index) :
    TorusModel (X := family) (obj a).left (a.1.torus a.2).toPeriodMap
  /-- The uniformisations give complex points of 𝒜 that are holomorphic in `(b, z)`, for `b` in the
  domain of the family. -/
  holomorphic (f : AnalyticFamily D) : ∀ b ∈ f.domain, ∀ z : BallFibre E D.Index,
    HolomorphicAt
      (fun q ↦
        atGeneric (model (f, q.1)).uniformisation.expMap q.2 ≫ (toFamily (obj (f, q.1)).left).left)
      (b, z)
  /-- The points `obj a` are dense in S. -/
  dense : IsDenseFamily (obj · |>.left)

attribute [instance] UniversalFamily.hasProjEmbedding

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-- Finite products exist in `Over S`: a diagram indexed by the finite discrete category of κ has a
limit. -/
instance instHasLimitDiscreteOverScheme_solutions {S : Scheme} {F : Discrete κ ⥤ Over S} : HasLimit F := inferInstance

/-! ### Fibre powers and the points of linear data -/

/-- For a finite set κ, the κ-fold fibre power of the abelian scheme `X.total` over its base, as a
scheme over the base. -/
abbrev ThetaFamily.fibrePower (κ : Type) [Finite.{1} κ] : Over Z := ∏ᶜ fun _ : κ ↦ X.total

/-- For i in κ, the i-th projection from the κ-fold fibre power of `X.total` to `X.total`, as a
morphism of underlying schemes. -/
abbrev ThetaFamily.proj (i : κ) : (∏ᶜ fun (_ : κ) ↦ X.total).left ⟶ X.total.left :=
  (Pi.π _ i : X.fibrePower κ ⟶ X.total).left

/-- Let y be an object of the family X over T, and Q i, for i in κ, sections of its group scheme
`y.groupScheme` over T. This is the T-point of the κ-fold fibre power of `X.total` whose i-th factor
is the section Q i followed by the map of y to the family. -/
def ThetaObject.pointOf (y : ThetaObject X T) (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) :
    T ⟶ (X.fibrePower κ).left :=
  (Pi.lift fun i ↦ y.isGroupBaseChange.pointEquiv (Q i)).left

/-- Let a = (x, ℓ, P) be a point at infinite level with ν marked vectors, and t an O-point, over the
arc O, of the fibre power of `X.total` with one factor for each non-zero 𝔪-torsion class and one for
each marked vector. `IsPointOf 𝔪 a t` says that t is the point of an object over O that has a torus
model (`TorusModel`) on a period map for the frame x and the reflection ℓ: its factors are the
torsion points of the model at the non-zero 𝔪-torsion classes and the images of the vectors P i. -/
@[mk_iff]
inductive ThetaFamily.IsPointOf (𝔪 : (𝓞 E)⁰) (a : ModuliPoint E D.Index ν)
    (t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left) : Prop
  /-- Builds `ThetaFamily.IsPointOf` from a torus model `m` of an object `x` over the arc on a
  period map `Y` for `a.frame` and `a.reflection`. It requires a proof that `t` is the point of `x`
  given by the torsion points of `m.fullStructure` and the images under `m.π` of the vectors
  `a.markedPoint`. -/
  | mk {x : ThetaObject X (Spec (CommRingCat.of O))} {V : Type} [FinComplexSpace V]
      {Y : PeriodMap D a.frame a.reflection V} (m : TorusModel x Y)
      (h : t = x.pointOf ((fun s : NonzeroTorsion 𝔪 D.Index ↦ m.fullStructure.torsionPoint s.val) ⊕ᵥ
        (fun i : Fin ν ↦ m.π (a.markedPoint i))))

/-- The point `y.pointOf Q` lies over the base point of y. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_hom : y.pointOf Q ≫ hom (fibrePower κ) = y := by simp [pointOf]

/-- The i-th factor of `y.pointOf Q` is the section Q i followed by the map of y to the family. -/
@[reassoc (attr := simp)]
lemma ThetaObject.pointOf_proj (i : κ) : y.pointOf Q ≫ proj i = (Q i).left ≫ y.toFamily.left :=
  congrArg Hom.left (Pi.lift_π _ i)


end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ThetaDictionary
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dictionary between vectors and theta functions

For rational vectors `γ` in `Eⁿ`, with real images in `ℂ^(Φ × n)`, this file defines the Riemann
form, the translations `T_γ` of functions on `ℂ^(Φ × n)` and the theta functions for a lattice.

* `New.ratShift_ratShift`, `New.mem_star_smul_idealLattice_iff`, `New.signedShift_add`: the law of
  composition of the translations `T_γ`, the duality of `δ̄ 𝔞₀ⁿ` and `δ⁻¹ 𝔞₀ⁿ` for the Riemann form,
  and the signs that make the translations a homomorphism on `𝔞₀ⁿ`.
* `New.Space.entireTheta_rho`: for a standard space, the Heisenberg translation `V.ϱ (finVec x)`,
  with `x = α⁻¹ γ` the finite image of a rational vector `γ`, acts on theta functions as `T_(-γ)`.
* `New.Space.range_apply_finVec_eq_range_ratShift_entireTheta`: for a standard space and `φ` in the
  finite part, the values of `φ` at the finite adelic vectors are the values
  `T_γ (entireTheta φ) 0`.
* `New.Space.isThetaFunction_iff`: for a standard space, the theta functions for `𝔞₀ⁿ` are the
  multiples of the theta function of the vacuum, because the Riemann form on `𝔞₀ⁿ` is unimodular.

Here `ℂ^(Φ × n)` stands for `InfinitePlace E × n → ℂ`, and `Φ w` is the embedding of `E` in `ℂ` that
the CM type chooses at the infinite place `w`.

Notions from other files:
* `realImage γ`: the entry at `(w, i)` is `Φ w (γ i)` divided by the `w`-part of the idele
  `scaleIdele E`; `finiteImage γ` is `α⁻¹ γ` in `(𝔸f E)ⁿ`, with `α` the finite part of this idele.
* `stdLattice E n`: the lattice `Ôⁿ` of integral finite adelic vectors; it is its own dual for the
  character `selfDualAddChar E`.
* `semichar x`: the value `selfDualAddChar E (traceOneAdele * half * star x ⬝ᵥ x)`, where
  `traceOneAdele` is the image of `traceOne = c₀ : E`, with `c₀ + c̄₀ = 1`.
* `𝒮 V` is the space of vectors of the Weil representation of a space `V`, with vacuum `V.vacElem`
  and Heisenberg action `V.ϱ`; `entireTheta φ` is the theta function of `φ`.
* `V.IsStd`: all signs of `V` are `+1` and its point is the identity matrix.

## Relation to the literature

Known result: the passage between the Fock model of the Weil representation and classical theta
functions. A principal polarization has one theta function up to a factor. Source: Beauville, Theta
functions, old and new, Theorem 3.5.
-/

open _root_.NumberField _root_.Complex _root_.ComplexConjugate _root_.Pointwise

namespace New

open _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Space _root_.GRHReadable.New.ThetaTori

section FockForm

variable (X : Type) [Fintype X]

/-- The standard Hermitian form `u* z = ∑ conj (u x) z x` on `ℂ^X`. -/
noncomputable def fockForm : RealComplexForm (X → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ (star u))
      map_add' u v := ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' r u := ContinuousLinearMap.ext fun z ↦ by simp [star_trivial] }

variable {X}

lemma fockForm_apply (u z : X → ℂ) : fockForm X u z = star u ⬝ᵥ z := rfl

lemma re_fockForm_comm (u z : X → ℂ) : (fockForm X u z).re = (fockForm X z u).re := by
  simp [fockForm_apply, dotProduct, mul_comm]

/-- The standard Hermitian form has symmetric real part, and with the multiplier `1` it is an
Appell–Humbert datum for the zero lattice. -/
lemma isAppellHumbert_fockForm : IsAppellHumbert (L := ⊥) (fockForm X) 1 :=
  ⟨re_fockForm_comm, by simp, by simp⟩

/-- The standard Hermitian form is positive definite, so it is a positive Riemann form. -/
lemma isPosRiemann_fockForm : IsPosRiemann (fockForm X) := by
  refine isPosRiemann_of_re_pos fun u hu ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x : X, u x ≠ 0 := Function.ne_iff.1 hu
  simpa [fockForm_apply, dotProduct, normSq_apply] using
    Finset.sum_pos' (fun x _ ↦ normSq_nonneg (u x)) ⟨x, Finset.mem_univ x, normSq_pos.2 hx⟩

end FockForm

section Dictionary

variable {E n : Type} [Field E] [CMType E] [WeilData E]

/-- The entry of the real image of `γ` at `(w, i)` is `Φ w (γ i)` divided by the `w`-component of
the idele `scaleIdele E`. -/
lemma realImage_apply (γ : n → E) (x : InfinitePlace E × n) :
    realImage γ x = Φ x.1 (γ x.2) / (scaleIdele E : 𝔸 E).1 x.1 := by
  simp [realImage, realCoord]

lemma scaleIdele_fst_ne_zero (w : InfinitePlace E) : (scaleIdele E : 𝔸 E).1 w ≠ 0 := fun h_zero ↦
  by simpa [h_zero] using conj_scaleIdele_mul E w

/-- The real image of rational vectors as an additive map. -/
noncomputable def realImageHom : (n → E) →+ InfinitePlace E × n → ℂ :=
  .mk' realImage fun γ γ' ↦ funext fun x ↦ by simp [realImage_apply, add_div]

lemma realImage_add (γ γ' : n → E) : realImage (γ + γ') = realImage γ + realImage γ' :=
  realImageHom.map_add γ γ'

lemma realImage_neg (γ : n → E) : realImage (-γ) = -realImage γ := realImageHom.map_neg γ

lemma realImage_zero : realImage (0 : n → E) = 0 := realImageHom.map_zero

/-- A rational vector is determined by its real image. -/
lemma injective_realImageHom : Function.Injective (realImageHom (E := E) (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun γ hγ ↦ funext fun i ↦ ?_
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  simpa [realImageHom, realImage_apply, scaleIdele_fst_ne_zero] using congrFun hγ (w, i)

variable (E n) in
/-- The lattice `𝔞₀ⁿ` of `Eⁿ`: the vectors `γ` whose finite image `α⁻¹ γ` lies in `Ôⁿ`. -/
noncomputable def idealLattice : AddSubgroup (n → E) :=
  (stdLattice E n).comap finiteImage.toAddMonoidHom

lemma mem_idealLattice {γ : n → E} : γ ∈ idealLattice E n ↔ finiteImage γ ∈ stdLattice E n :=
  Iff.rfl

/-- The lattice `𝔞₀ⁿ` is stable under multiplication by the elements of `E` that are integral at
all finite places. -/
lemma smul_mem_idealLattice {δ : E} (hδ : ↑δ ∈ Ô E) {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    δ • γ ∈ idealLattice E n := by
  rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
  exact smul_mem_stdLattice hδ hγ

lemma mem_inv_smul_idealLattice {δ : E} (hδ : δ ≠ 0) {y : n → E} :
    y ∈ δ⁻¹ • idealLattice E n ↔ δ • y ∈ idealLattice E n := by
  rw [AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem₀ (inv_ne_zero hδ), inv_inv]

variable [Fintype n]

/-- The translation `T_γ` of functions on `ℂ^(Φ × n)`: the translation by the real image of `γ`,
twisted by the exponential factor of the standard Hermitian form (`thetaShift`). -/
noncomputable def ratShift (γ : n → E) : Module.End ℂ ((InfinitePlace E × n → ℂ) → ℂ) :=
  (fockForm (InfinitePlace E × n)).thetaShift (realImage γ)

/-- The Riemann form `{γ, γ'} = Im (u* u') / π` of rational vectors with real images `u`, `u'`. -/
noncomputable def ratRiemannForm (γ γ' : n → E) : ℝ :=
  (fockForm (InfinitePlace E × n)).riemannForm (realImage γ) (realImage γ')

/-- The commutator `exp (2 π i {γ, γ'})` of the translations `T_γ` and `T_γ'`. -/
noncomputable def ratPhase (γ γ' : n → E) : ℂ := exp (2 * Real.pi * I * ratRiemannForm γ γ')

variable {F : (InfinitePlace E × n → ℂ) → ℂ}

lemma ratShift_zero : ratShift (0 : n → E) F = F := by
  rw [ratShift, realImage_zero, thetaShift_zero]

/-- Let `E` be a CM field with Weil data, `γ`, `γ'` vectors of `Eⁿ`, and `F` any function on
`ℂ^(Φ × n)`. The translations `T_γ = ratShift γ` (translation by the real image of `γ`, twisted by
the exponential factor of the standard Hermitian form) obey the law of composition
`T_γ T_γ' F = exp (π i {γ, γ'}) T_(γ + γ') F`. Here `{γ, γ'} = ratRiemannForm γ γ' = Im (u* u') / π`
is the Riemann form of the real images `u`, `u'`. -/
lemma ratShift_ratShift (γ γ' : n → E) :
    ratShift γ (ratShift γ' F) =
      exp (Real.pi * I * ratRiemannForm γ γ') • ratShift (γ + γ') F := by
  rw [ratShift, ratShift, ratShift, realImage_add]
  exact isAppellHumbert_fockForm.thetaShift_thetaShift _ _

lemma ratRiemannForm_swap (γ γ' : n → E) : ratRiemannForm γ' γ = -ratRiemannForm γ γ' :=
  riemannForm_swap _ _

/-- The commutator of `T_γ` and `T_γ'` is `exp (2 π i {γ, γ'})`. -/
lemma ratShift_comm (γ γ' : n → E) :
    ratShift γ (ratShift γ' F) = ratPhase γ γ' • ratShift γ' (ratShift γ F) := by
  rw [ratShift_ratShift, ratShift_ratShift, smul_smul, ratPhase, ← exp_add, add_comm γ',
    ratRiemannForm_swap γ γ']
  congr 2
  push_cast
  ring

variable [DecidableEq n]

/-- For rational vectors `γ, γ'` with finite images `x, x'`, the adelic Heisenberg cocycle, which is
the product of the real cocycle `β` of `realHeisenberg` at the real images (which is
`exp (-π i ratRiemannForm γ γ')`; see `exp_ratRiemannForm`) and of the finite character
`ψ₀ (x'* x / 2)`, is `1`. -/
lemma realHeisenberg_beta_mul_selfDualAddChar_eq_one (γ γ' : n → E) :
    (Fock.realHeisenberg fun _ : InfinitePlace E × n ↦ 1).β (realImage γ) (realImage γ') *
      selfDualAddChar E (half * star (finiteImage γ') ⬝ᵥ finiteImage γ) = 1 := by
  have h_adelic : (adelicHeisenberg E (1 : n → ℤˣ)).β ((stdSpace E n).vecAtPoint γ)
      ((stdSpace E n).vecAtPoint γ') = 1 :=
    beta_vecAtPoint_eq_one (stdSpace E n) γ γ'
  simp only [vecAtPoint_eq_adelicSum, Heisenberg.OrthogonalSum.beta_equiv] at h_adelic
  exact h_adelic

/-- The product formula for the Heisenberg cocycle: for rational vectors `γ, γ'` with finite
images `x, x'`, the value `exp (π i {γ, γ'})`, which is inverse to the real cocycle, equals
`ψ₀ (x'* x / 2)`. Here `{γ, γ'}` is `ratRiemannForm γ γ'` and `half` is the adelic `1/2`. -/
lemma exp_ratRiemannForm (γ γ' : n → E) :
    exp (Real.pi * I * ratRiemannForm γ γ') =
      selfDualAddChar E (half * star (finiteImage γ') ⬝ᵥ finiteImage γ) := by
  -- Both sides are inverse to the real cocycle `β` at the real images of `γ` and `γ'`.
  set β : ℂ := (Fock.realHeisenberg fun _ : InfinitePlace E × n ↦ 1).β (realImage γ) (realImage γ')
  have h_real : exp (Real.pi * I * ratRiemannForm γ γ') * β = 1 := by
    have h_sub : star (realImage γ) ⬝ᵥ realImage γ' - star (realImage γ') ⬝ᵥ realImage γ =
        2 * Real.pi * I * (fockForm _).riemannForm (realImage γ) (realImage γ') :=
      isAppellHumbert_fockForm.sub_eq_riemannForm (realImage γ) (realImage γ')
    have h_sign : signMatrix (fun _ : InfinitePlace E × n ↦ 1) = 1 := signMatrix_one
    simp only [β, Fock.realHeisenberg, ← exp_add, ratRiemannForm, h_sign, Matrix.one_mulVec]
    rw [← exp_zero]
    congr 1
    linear_combination (-1 / 2 : ℂ) * h_sub
  exact left_inv_eq_right_inv h_real (realHeisenberg_beta_mul_selfDualAddChar_eq_one γ γ')

/-- The commutator of `T_γ` and `T_γ'` is `ψ₀ (x'* x)` for the finite images `x`, `x'`. -/
lemma ratPhase_eq (γ γ' : n → E) :
    ratPhase γ γ' = selfDualAddChar E (star (finiteImage γ') ⬝ᵥ finiteImage γ) := by
  -- The phase is the square of `exp (π i {γ, γ'})`.
  rw [ratPhase, mul_assoc 2, mul_assoc 2, two_mul, exp_add, exp_ratRiemannForm,
    ← AddChar.map_add_eq_mul, ← two_mul, ← mul_assoc, two_mul_half, one_mul]

lemma ratPhase_add_right (γ y y' : n → E) :
    ratPhase γ (y + y') = ratPhase γ y * ratPhase γ y' := by
  simp only [ratPhase_eq, map_add, star_add, add_dotProduct, AddChar.map_add_eq_mul]

lemma ratPhase_add_left (γ γ' y : n → E) :
    ratPhase (γ + γ') y = ratPhase γ y * ratPhase γ' y := by
  simp only [ratPhase_eq, map_add, dotProduct_add, AddChar.map_add_eq_mul]

/-- For the commutator of translations, multiplication by `star δ` is adjoint to that by `δ`. -/
lemma ratPhase_smul_left (δ : E) (γ y : n → E) :
    ratPhase (star δ • γ) y = ratPhase γ (δ • y) := by
  rw [ratPhase_eq, ratPhase_eq, map_smul, map_smul, ← algebraMap_smul (𝔸f E) δ,
    ← algebraMap_smul (𝔸f E) (star δ), star_smul, smul_dotProduct, dotProduct_smul]
  simp

/-- The lattice `𝔞₀ⁿ` is self-dual for the Riemann form: `γ` lies in it exactly when
`exp (2 π i {γ, y}) = 1` for all `y` in it. -/
lemma mem_idealLattice_iff_ratPhase {γ : n → E} :
    γ ∈ idealLattice E n ↔ ∀ y ∈ idealLattice E n, ratPhase γ y = 1 := by
  simp only [ratPhase_eq, mem_idealLattice]
  refine ⟨fun hγ y hy ↦ mem_stdLattice_iff_selfDualAddChar.1 hγ _ hy, fun h ↦ ?_⟩
  -- The lattice `Ôⁿ` is open and self-dual for `ψ₀`, and rational vectors are dense.
  refine mem_stdLattice_iff_selfDualAddChar.2 fun x hx ↦ ?_
  have h_closed : IsClosed {x : n → 𝔸f E |
      x ∈ stdLattice E n → selfDualAddChar E (star x ⬝ᵥ finiteImage γ) = 1} :=
    isClosed_imp isOpen_stdLattice (isClosed_eq (by fun_prop) continuous_const)
  exact denseRange_finiteImage.induction_on x h_closed h hx

/-- For `δ ≠ 0`, the lattice `δ̄ 𝔞₀ⁿ` is dual to `δ⁻¹ 𝔞₀ⁿ` for the Riemann form: `γ` lies in it
exactly when the phase `exp (2 π i {γ, y})` is `1` for every `y` in `δ⁻¹ 𝔞₀ⁿ`. -/
lemma mem_star_smul_idealLattice_iff {δ : E} (hδ : δ ≠ 0) {γ : n → E} :
    γ ∈ star δ • idealLattice E n ↔ ∀ y ∈ δ⁻¹ • idealLattice E n, ratPhase γ y = 1 := by
  have h_star : star δ ≠ 0 := star_ne_zero.2 hδ
  -- Write γ = δ̄ • γ₀.
  obtain ⟨γ₀, rfl⟩ : ∃ γ₀ : n → E, star δ • γ₀ = γ := MulAction.surjective₀ h_star γ
  rw [AddSubgroup.smul_mem_pointwise_smul_iff₀ h_star, mem_idealLattice_iff_ratPhase]
  simpa only [ratPhase_smul_left, mem_inv_smul_idealLattice hδ] using
    -- the substitution y' = δ • y
    (MulAction.surjective₀ hδ).forall

/-- The translation `T_γ` times the value of the semicharacter at the finite image of `γ`. For `γ`
in `𝔞₀ⁿ` this value is the sign `(-1) ^ |γ|²`, where `|γ|² = ∑ |Φ w (γ i)|²`; see
`New.exists_semichar_finiteImage_eq_neg_one_zpow`. -/
noncomputable def signedShift (γ : n → E) : Module.End ℂ ((InfinitePlace E × n → ℂ) → ℂ) :=
  semichar (finiteImage γ) • ratShift γ

omit [DecidableEq n] in
lemma signedShift_apply (γ : n → E) :
    signedShift γ F = semichar (finiteImage γ) • ratShift γ F := rfl

/-- Let `E` be a CM field with Weil data. These give a finite idele `α`, an algebraic integer `c₀`
of `E` with `c₀ + c̄₀ = 1`, and the character `ψ₀ = selfDualAddChar E` of the finite adeles, for
which `Ô` is self-dual. For a rational vector `γ` in `Eⁿ` put
`χ γ = semichar x = ψ₀ (c₀ x* x / 2)`, where `x = finiteImage γ = α⁻¹ γ` is a finite adelic vector.
If `γ` and `γ'` lie in the lattice `𝔞₀ⁿ = idealLattice E n`, that is, their finite images are
integral, then `χ (γ + γ') = χ γ * χ γ' * exp (π i {γ, γ'})`. Here `{γ, γ'} = Im (u* u') / π` is
the Riemann form `ratRiemannForm γ γ'`, with `u`, `u'` the real images of `γ`, `γ'`. -/
lemma semichar_finiteImage_add {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {γ γ' : n → E} (hγ : γ ∈ idealLattice E n) (hγ' : γ' ∈ idealLattice E n) :
    semichar (finiteImage (γ + γ')) =
      semichar (finiteImage γ) * semichar (finiteImage γ') *
        exp (Real.pi * I * ratRiemannForm γ γ') := by
  -- For integral `x`, `x'` the factor `ψ₀ (c̄₀ x'* x)` in the law `semichar_add` is `1`.
  have h_int : star traceOneAdele * star (finiteImage γ') ⬝ᵥ finiteImage γ ∈ Ô E :=
    mul_mem (star_mem_Ô traceOneAdele_mem)
      (star_dotProduct_mem (mem_idealLattice.1 hγ) (mem_idealLattice.1 hγ'))
  have h_one :
      selfDualAddChar E (star traceOneAdele * star (finiteImage γ') ⬝ᵥ finiteImage γ) = 1 :=
    selfDualAddChar_eq_one_of_mem h_int
  -- The finite cocycle is by definition `ψ₀ (x'* x / 2)`; the product formula evaluates it.
  have h_cocycle : (finHeisenberg E n).β (finiteImage γ) (finiteImage γ') =
      exp (Real.pi * I * ratRiemannForm γ γ') :=
    (exp_ratRiemannForm γ γ').symm
  calc semichar (finiteImage (γ + γ'))
      = selfDualAddChar E (star traceOneAdele * star (finiteImage γ') ⬝ᵥ finiteImage γ) *
          semichar (finiteImage γ + finiteImage γ') := by rw [h_one, one_mul, map_add]
    _ = semichar (finiteImage γ) * semichar (finiteImage γ') *
          (finHeisenberg E n).β (finiteImage γ) (finiteImage γ') := (semichar_add _ _).symm
    _ = semichar (finiteImage γ) * semichar (finiteImage γ') *
          exp (Real.pi * I * ratRiemannForm γ γ') := by rw [h_cocycle]

/-- The signed translations are a homomorphism on `𝔞₀ⁿ`. -/
lemma signedShift_add {γ γ' : n → E} (hγ : γ ∈ idealLattice E n) (hγ' : γ' ∈ idealLattice E n) :
    signedShift (γ + γ') F = signedShift γ (signedShift γ' F) := by
  simp only [signedShift_apply, map_smul, ratShift_ratShift, smul_smul,
    semichar_finiteImage_add hγ hγ', mul_comm (semichar (finiteImage γ)), mul_assoc]

/-- A theta function for a subgroup `Y` of `Eⁿ` is an entire function on `ℂ^(Φ × n)` that the
signed translations `signedShift γ`, `γ ∈ Y`, fix. -/
structure IsThetaFunction (Y : AddSubgroup (n → E)) (F : (InfinitePlace E × n → ℂ) → ℂ) :
    Prop where
  /-- The function is entire. -/
  differentiable : Differentiable ℂ F
  /-- The signed translations along `Y` fix the function. -/
  signedShift_eq : ∀ γ ∈ Y, signedShift γ F = F

omit [DecidableEq n] in
lemma semichar_neg (x : n → 𝔸f E) : semichar (-x) = semichar x := by
  simp [semichar]

/-- If `b` multiplies the coordinates at the place `w` by `conj (Φ w traceOne)`, the canonical
multiplier `exp (π i R (b u, u))`, with `R` the Riemann form, at the real image `u` of `γ` is the
inverse of the semicharacter at the finite image; `traceOne` is `c₀ : E` with `c₀ + c̄₀ = 1`. -/
lemma canonicalMultiplier_realImage
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) (γ : n → E) :
    canonicalMultiplier (fockForm (InfinitePlace E × n)) b (realImage γ) =
      (semichar (finiteImage γ))⁻¹ := by
  rw [← neg_neg γ, map_neg, semichar_neg, realImage_neg,
    semichar_finiteImage (-γ) hb fockForm_apply, inv_inv]

/-- If `b` multiplies the coordinates at the place `w` by `conj (Φ w traceOne)`, the normalized
translation (the inverse of the canonical multiplier of `fockForm` times `thetaShift`) by the real
image of `γ` is the signed translation. -/
lemma normalizedShift_realImage
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) (γ : n → E) :
    normalizedShift (fockForm (InfinitePlace E × n)) b (realImage γ) = signedShift γ := by
  rw [normalizedShift, canonicalMultiplier_realImage hb, inv_inv, signedShift, ratShift]

variable (E n) in
/-- The image of `𝔞₀ⁿ` in `ℂ^(Φ × n)`. -/
noncomputable def realLattice : Submodule ℤ (InfinitePlace E × n → ℂ) :=
  ((idealLattice E n).map realImageHom).toIntSubmodule

omit [Fintype n] [DecidableEq n] in
lemma mem_realLattice {x : InfinitePlace E × n → ℂ} :
    x ∈ realLattice E n ↔ ∃ γ ∈ idealLattice E n, realImage γ = x := Iff.rfl

/-- The image of `𝔞₀ⁿ` is a lattice of full rank in `ℂ^(Φ × n)`. -/
instance instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice : IsFullRankLattice (realLattice E n) := by
  have h_unit : IsUnit (realImage fun _ : n ↦ (1 : E)) := by
    simp [Pi.isUnit_iff, realImage_apply, scaleIdele_fst_ne_zero]
  -- The image is the lattice `Variety.classLattice` of the trivial torsion class `⊥` for the scalar
  -- matrix `α`, in the real coordinates scaled by the image of `1`.
  let Q : Variety.RealVectors E n ≃L[ℝ] (InfinitePlace E × n → ℂ) :=
    ((LinearEquiv.curry ℝ ℂ n (InfinitePlace E)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft ℝ ℂ (Equiv.prodComm (InfinitePlace E) n) ≪≫ₗ
      h_unit.unit.mulLeftLinearEquiv ℝ _).toContinuousLinearEquiv
  have h_eq : realLattice E n = Variety.classLattice (.scalar n α) ⊥ Q := by
    ext x
    -- Both sides consist of images of the `γ` with `α⁻¹ γ` integral; compare the two images.
    refine exists_congr fun γ ↦ ?_
    simp [Q, Variety.frameTorsionClass, Variety.frameCoords, mem_idealLattice, mem_stdLattice,
      ← map_inv, finiteImage, realImageHom, funext_iff, realImage_apply, div_eq_inv_mul]
  rw [h_eq]
  infer_instance

end Dictionary

section StandardSpace

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {F : (InfinitePlace E × n → ℂ) → ℂ} {ε : n → ℤˣ} (V : Space E n ε)

/-- The theta function of a vector, as a linear map. -/
noncomputable def Space.entireThetaHom : 𝒮 V →ₗ[ℂ] (InfinitePlace E × n → ℂ) → ℂ where
  toFun := entireTheta
  map_add' φ φ' := funext fun z ↦ by simp [entireTheta, add_div]
  map_smul' c φ := funext fun z ↦ by simp [entireTheta, mul_div_assoc]

lemma Space.entireThetaHom_apply (φ : 𝒮 V) : V.entireThetaHom φ = entireTheta φ := rfl

/-- A vector `φ` in the space `𝒮 V` of the Weil representation of `V` is determined by its theta
function `entireTheta φ` on `ℂ^(Φ × n)`. -/
lemma Space.injective_entireThetaHom : Function.Injective V.entireThetaHom := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ eq_zero_of_apply_realVec_eq_zero fun z ↦ ?_
  -- The denominator in the theta function is an exponential, so it does not vanish.
  simpa [entireThetaHom, entireTheta, Fock.realVac] using congrFun hφ z

/-- Let `V` be a space over a CM field `E` with Weil data. The theta function of its vacuum
`V.vacElem` (the Gaussian times the twisted lattice indicator, as a vector of `𝒮 V`) is not
identically zero. Here the theta function `entireTheta φ` of a vector `φ` sends `y` to the value of
`φ` at the real adelic vector `y` divided by the Gaussian `exp (-|y|² / 2)`. -/
lemma Space.entireTheta_vacElem_ne_zero : entireTheta V.vacElem ≠ 0 := fun h_zero ↦ by
  simpa [V.injective_entireThetaHom (h_zero.trans (map_zero _).symm)] using
    V.dataInner_vacElem_vacElem

variable [V.IsStd]

/-- Let `V` be a standard space, meaning that all its signs are `+1` and its point is the identity,
and let `γ` be a vector of `Eⁿ` with finite image `x = α⁻¹ γ`. For every vector `φ` of `𝒮 V`, the
theta function of the translate of `φ` by the adelic vector `finVec x`, with finite part `α x = γ`
and real part zero, is `ratShift (-γ)` of the theta function `entireTheta φ`, that is, its
translate by minus the real image of `γ`, twisted by the exponential factor of the standard
Hermitian form. -/
lemma Space.entireTheta_rho (γ : n → E) (φ : 𝒮 V) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) φ) = ratShift (-γ) (entireTheta φ) := by
  rw [entireTheta_translate_finiteImage γ V fockForm_apply, ratShift, realImage_neg]

/-- Let `V` be a standard space and let `φ` lie in its finite part, the span of the finite
translates of the vacuum. The values of `φ` at the finite adelic vectors are the values at `0` of
the translates `T_γ = ratShift γ` of the theta function of `φ`, for the rational vectors `γ`. -/
lemma Space.range_apply_finVec_eq_range_ratShift_entireTheta {φ : 𝒮 V} (hφ : φ ∈ V.finitePart) :
    Set.range (fun x : n → 𝔸f E ↦ φ (finVec x)) =
      Set.range (fun γ : n → E ↦ ratShift γ (entireTheta φ) 0) := by
  -- The value of `φ` at `finVec (finiteImage (-γ))` is the value at `0` of the theta function of
  -- the translate of `φ`, which is `T_γ` of the theta function of `φ`. Every finite adelic vector
  -- acts on `φ` as some rational vector does.
  have h_value (γ : n → E) : ratShift γ (entireTheta φ) 0 = φ (finVec (finiteImage (-γ))) := by
    have h_shift : entireTheta (V.ϱ (finVec (finiteImage (-γ))) φ) =
        ratShift γ (entireTheta φ) := by
      rw [V.entireTheta_rho, neg_neg]
    rw [← h_shift]
    simp [entireTheta, Fock.realVac]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨γ, -, hγ⟩ : ∃ γ : n → E, finiteImage γ - x ∈ stdLattice E n ∧
        V.ϱ (finVec (finiteImage γ)) φ = V.ϱ (finVec x) φ :=
      exists_finiteImage_approx hφ x
    have h_at : φ (finVec (finiteImage γ)) = φ (finVec x) := by rw [← theta_rho, hγ, theta_rho]
    exact ⟨-γ, by simp only [h_value, neg_neg, h_at]⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨finiteImage (-γ), (h_value γ).symm⟩

/-- Let `V` be a standard space (all signs `+1`, point the identity matrix), `φ` a vector of its
Weil representation `𝒮 V`, and `γ` any vector of `Eⁿ` with finite image `x = α⁻¹ γ`, where `α` is
the idele of the Weil data. The operator `V.finHeisenbergOp x` is the Heisenberg action `ϱ(α x)`
scaled by the semicharacter `semichar x`. It sends the theta function `entireTheta φ` to
`signedShift (-γ)` of it, namely its translate by `T_(-γ)` times the semicharacter at the finite
image of `-γ`. -/
lemma Space.entireTheta_finHeisenbergOp (γ : n → E) (φ : 𝒮 V) :
    entireTheta (V.finHeisenbergOp (finiteImage γ) φ) = signedShift (-γ) (entireTheta φ) := by
  have h_smul : entireTheta (V.finHeisenbergOp (finiteImage γ) φ) =
      semichar (finiteImage γ) • entireTheta (V.ϱ (finVec (finiteImage γ)) φ) := by
    simp only [Space.finHeisenbergOp, ← entireThetaHom_apply, _root_.smul_apply,
      map_smul]
  rw [h_smul, V.entireTheta_rho, signedShift_apply, map_neg, semichar_neg]

/-- For a standard space `V`, the theta function of the vacuum is a theta function for `𝔞₀ⁿ`. -/
lemma Space.isThetaFunction_vacElem :
    IsThetaFunction (idealLattice E n) (entireTheta V.vacElem) := by
  refine ⟨differentiable_entireTheta (IsStd.signs_eq_one V) V.projReal_vacElem, fun γ hγ ↦ ?_⟩
  rw [← neg_neg γ, ← V.entireTheta_finHeisenbergOp,
    finHeisenbergOp_vacElem (mem_idealLattice.1 (neg_mem hγ))]

/-- Suppose that the linear map `b` multiplies the coordinates at the place `w` by
`conj (Φ w traceOne)`, where `traceOne` is `c₀ : E` with `c₀ + c̄₀ = 1`. A function `G` on
`ℂ^(Φ × n)` is a theta function for the image `realLattice E n` of the lattice `𝔞₀ⁿ`, the standard
Hermitian form `fockForm` and the canonical multiplier `exp (π i R (b u, u))`, `R` the Riemann
form, if and only if `G` is entire and fixed by the signed translations along `𝔞₀ⁿ`. -/
lemma mem_thetaSpace_iff_isThetaFunction
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) {G : (InfinitePlace E × n → ℂ) → ℂ} :
    G ∈ RealComplexForm.thetaSpace (L := realLattice E n)
        (canonicalMultiplier (fockForm (InfinitePlace E × n)) b)
        (fockForm (InfinitePlace E × n)) ↔
      IsThetaFunction (idealLattice E n) G := by
  rw [mem_thetaSpace_iff_normalizedShift]
  refine ⟨fun ⟨hG, h_fix⟩ ↦ ⟨hG, fun γ hγ ↦ ?_⟩, fun ⟨hG, h_fix⟩ ↦ ⟨hG, fun l hl ↦ ?_⟩⟩
  · simpa only [normalizedShift_realImage hb] using
      h_fix (realImage γ) (mem_realLattice.2 ⟨γ, hγ, rfl⟩)
  · obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    simpa only [normalizedShift_realImage hb] using h_fix γ hγ

/-- Suppose that the linear map `b` multiplies the coordinates at the place `w` by
`conj (Φ w traceOne)`, where `traceOne` is `c₀ : E` with `c₀ + c̄₀ = 1`. The standard Hermitian
form `fockForm` and the canonical multiplier `χ u = exp (π i R (b u, u))`, with `R` the Riemann
form, are an Appell–Humbert datum for the image `L` of `𝔞₀ⁿ` in `ℂ^(Φ × n)`: the real part of the
form is symmetric and, on `L`, `|χ| = 1` and `χ (l + m) = χ l * χ m * exp (π i R (m, l))`. -/
lemma isAppellHumbert_realLattice
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) :
    IsAppellHumbert (L := realLattice E n) (fockForm (InfinitePlace E × n))
      (canonicalMultiplier (fockForm (InfinitePlace E × n)) b) := by
  refine ⟨re_fockForm_comm, fun l _ ↦ by simp [canonicalMultiplier, norm_exp], ?_⟩
  intro l hl m hm
  obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
  obtain ⟨γ', hγ', rfl⟩ := mem_realLattice.1 hm
  show canonicalMultiplier (fockForm _) b (realImage γ + realImage γ') =
    _ * _ * exp (Real.pi * I * ratRiemannForm γ' γ)
  -- The canonical multiplier is the inverse of the semicharacter.
  simp only [← realImage_add, canonicalMultiplier_realImage hb, semichar_finiteImage_add hγ hγ',
    mul_inv, ratRiemannForm_swap γ γ', ofReal_neg, mul_neg, exp_neg]

/-- The image `realLattice E n` of `𝔞₀ⁿ` in `ℂ^(Φ × n)` is unimodular: if some multiplier `χ`
makes the standard Hermitian form `fockForm` an Appell–Humbert datum for it, it contains its dual
lattice, that is, every vector whose Riemann form with each element of the image is an integer. -/
lemma dualLattice_fockForm_le_realLattice {χ : (InfinitePlace E × n → ℂ) → ℂ}
    (h_AH : IsAppellHumbert (L := realLattice E n) (fockForm (InfinitePlace E × n)) χ) :
    RealComplexForm.dualLattice (L := realLattice E n) (fockForm (InfinitePlace E × n)) ≤
      realLattice E n := by
  -- A point of the dual lattice has a multiple in the lattice, so it is rational.
  intro a ha
  -- The instance needed to find the multiple.
  have h_pos : IsPosRiemann (fockForm (InfinitePlace E × n)) := isPosRiemann_fockForm
  obtain ⟨M, hM, hM_mem⟩ := h_AH.exists_nsmul_mem_of_mem_dualLattice
  obtain ⟨γ, -, hγ⟩ : ∃ γ ∈ idealLattice E n, realImage γ = M • a :=
    mem_realLattice.1 (hM_mem a ha)
  have h_rat : realImage ((M : E)⁻¹ • γ) = a := by
    funext x
    simpa [realImage_apply, mul_div_assoc, hM, inv_mul_eq_iff_eq_mul₀] using congrFun hγ x
  refine mem_realLattice.2 ⟨(M : E)⁻¹ • γ, mem_idealLattice_iff_ratPhase.2 fun y hy ↦ ?_, h_rat⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (fockForm _).riemannForm a (realImage y) = k :=
    ha (realImage y) (mem_realLattice.2 ⟨y, hy, rfl⟩)
  rw [ratPhase, ratRiemannForm, h_rat, hk, exp_eq_one_iff]
  exact ⟨k, by simp [mul_comm, mul_left_comm]⟩

/-- Suppose that the linear map `b` multiplies the coordinates at the place `w` by
`conj (Φ w traceOne)`, where `traceOne` is `c₀ : E` with `c₀ + c̄₀ = 1`. The theta functions for
the image `realLattice E n` of `𝔞₀ⁿ` in `ℂ^(Φ × n)`, the standard Hermitian form and the canonical
multiplier of `b` form a space of dimension `1`, as this lattice is unimodular. -/
lemma finrank_thetaSpace_realLattice
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) :
    Module.finrank ℂ (RealComplexForm.thetaSpace (L := realLattice E n)
      (canonicalMultiplier (fockForm (InfinitePlace E × n)) b)
      (fockForm (InfinitePlace E × n))) = 1 := by
  let B : LatticeForm (realLattice E n) := fockForm (InfinitePlace E × n)
  have h_AH : IsAppellHumbert B (canonicalMultiplier B b) := isAppellHumbert_realLattice hb
  -- The instance needed for Frobenius' dimension formula.
  have h_pos : IsPosRiemann B := isPosRiemann_fockForm
  obtain ⟨-, h_sq, -⟩ := h_AH.finrank_sq_eq_relIndex
  have h_one : Module.finrank ℂ (B.thetaSpace (canonicalMultiplier B b)) ^ 2 = 1 :=
    h_sq.trans (AddSubgroup.relIndex_eq_one.2 (dualLattice_fockForm_le_realLattice h_AH))
  exact (pow_eq_one_iff.1 h_one).resolve_right two_ne_zero

/-- Let `V` be a standard space over the CM field `E` (all signs `+1`, point the identity matrix).
A function `F` on `ℂ^(Φ × n)` is a theta function for the lattice `𝔞₀ⁿ` of `Eⁿ`, that is, entire
and fixed by its signed translations, exactly when it is a multiple of the theta function of the
vacuum vector of `V`. -/
theorem Space.isThetaFunction_iff :
    IsThetaFunction (idealLattice E n) F ↔ ∃ c : ℂ, c • entireTheta V.vacElem = F := by
  -- The theta functions are those of the Hermitian form `B` on `ℂ^(Φ × n)` for the image of
  -- `𝔞₀ⁿ`. As this lattice is unimodular, their space is spanned by that of the vacuum.
  let b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ :=
    .pi fun x ↦ conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  let B : LatticeForm (realLattice E n) := fockForm (InfinitePlace E × n)
  have h_dim : Module.finrank ℂ (B.thetaSpace (canonicalMultiplier B b)) = 1 :=
    finrank_thetaSpace_realLattice hb
  have h_vac : entireTheta V.vacElem ∈ B.thetaSpace (canonicalMultiplier B b) :=
    (mem_thetaSpace_iff_isThetaFunction hb).2 V.isThetaFunction_vacElem
  refine ⟨fun hF ↦ ?_, ?_⟩
  · let θ : B.thetaSpace (canonicalMultiplier B b) := ⟨entireTheta V.vacElem, h_vac⟩
    have hθ : θ ≠ 0 := fun h ↦ V.entireTheta_vacElem_ne_zero (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c • θ = ⟨F, (mem_thetaSpace_iff_isThetaFunction hb).2 hF⟩ :=
      (finrank_eq_one_iff_of_nonzero' θ hθ).1 h_dim _
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    exact (mem_thetaSpace_iff_isThetaFunction hb).1 (Submodule.smul_mem _ c h_vac)

end StandardSpace

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.FourierInversion
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fourier inversion for theta functions

Let `δ` be integral with `δ δ̄` a nonzero natural number and let `r` be the number of elements of
`InfinitePlace E × n`, that is, the number of infinite places times the rank.

* `New.Space.exists_entireTheta_eq_of_isThetaFunction`: a theta function for `δ̄ 𝔞₀ⁿ` is the theta
  function of a vector `φ` of the finite part `V.finitePart` (a subspace containing the vacuum and
  stable under the translations `V.ϱ (finVec _)`).
* `New.Space.fourier_inversion`: if the theta function of `φ` is one for `δ̄ 𝔞₀ⁿ` and `y` runs over
  `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ`, the signed sums of translates of `ρ(-y) φ` over `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` are multiples
  `c_y vac` of the vacuum, and `∑ c_y ρ(y) vac = (δ δ̄) ^ r φ`, with `ρ` the finite translation.
* `New.Space.norm_mul_vacElem_le_one_of_eq_sum`: if the values of `φ` at the vectors `finVec x` are
  integral at a prime, then so are those of such a multiple `c_y vac`.

Here `φ` lies in `𝒮 V`. In the first two results the space `V` is standard (`V.IsStd`: all signs are
`+1` and the point is the identity); the third holds for every space. The theta functions of these
sums are theta functions for `𝔞₀ⁿ`, and orthogonality of the characters of `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` inverts the
summation.

Notions from other files:
* `idealLattice E n` is the lattice `𝔞₀ⁿ` in `Eⁿ` of the vectors with integral finite image
  `finiteImage`, and `Ô E` is the ring of integral finite adeles.
* `ratShift γ` is the translation `T_γ` of functions on `ℂ^(InfinitePlace E × n)`, `ratPhase γ γ'`
  the commutator of `T_γ` and `T_γ'`, and `signedShift γ` the translation `T_γ` times the
  semicharacter at `γ`.
* `IsThetaFunction Y F` says that `F` is entire and fixed by the signed translations along `Y`.
* `entireTheta φ` is the theta function of a vector `φ` of `𝒮 V`. The vector `V.vacElem` is the
  vacuum, `V.ϱ` the translation by adelic vectors and `V.finHeisenbergOp` the signed finite
  translation.

## Relation to the literature

Known result: theta functions for a sublattice are spanned by translates of the theta function of a
principal polarization. The proof is by Fourier inversion on a finite abelian group. Source:
Mumford, Tata lectures on theta I.
-/

open _root_.NumberField _root_.Complex _root_.ComplexConjugate _root_.Pointwise

namespace New

open _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Space

section Representatives

variable {A ι : Type} [AddCommGroup A] {K H : AddSubgroup A} {y : ι → A}

/-- The elements `y i` of `K` represent each class of `K` modulo `H` exactly once. -/
structure IsRepresentativeSystem (y : ι → A) (K H : AddSubgroup A) : Prop where
  /-- The elements lie in `K`. -/
  mem : ∀ i : ι, y i ∈ K
  /-- Each element of `K` is congruent modulo `H` to exactly one of them. -/
  existsUnique : ∀ x ∈ K, ∃! i : ι, x - y i ∈ H

namespace IsRepresentativeSystem

/-- Two elements of `K` have the same class modulo `H ⊓ K` exactly if their difference lies
in `H`. -/
lemma mk_eq_mk_iff_sub_mem {x x' : K} :
    (x : K ⧸ H.addSubgroupOf K) = (x' : K ⧸ H.addSubgroupOf K) ↔ (x : A) - x' ∈ H := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- Chosen representatives of the quotient of `K` by `H ⊓ K` are a system of representatives. -/
lemma out (K H : AddSubgroup A) :
    IsRepresentativeSystem (fun q : K ⧸ H.addSubgroupOf K ↦ (q.out : A)) K H := by
  refine ⟨fun q ↦ q.out.2, fun x hx ↦ ?_⟩
  lift x to K using hx
  simp only [← mk_eq_mk_iff_sub_mem, QuotientAddGroup.out_eq', existsUnique_eq']

lemma eq_of_sub_mem (hy : IsRepresentativeSystem y K H) {i j : ι} (h_mem : y i - y j ∈ H) : i = j :=
  (hy.existsUnique _ (hy.mem i)).unique (by simp) h_mem

/-- Exactly one of the representatives lies in `H`. -/
lemma exists_mem_iff_eq (hy : IsRepresentativeSystem y K H) :
    ∃ i₀ : ι, ∀ i : ι, y i ∈ H ↔ i = i₀ := by
  obtain ⟨i₀, hi₀, h_unique⟩ : ∃! i, y i ∈ H := by simpa using hy.existsUnique 0 (zero_mem K)
  exact ⟨i₀, fun i ↦ ⟨h_unique i, fun h ↦ by rwa [h]⟩⟩

/-- A system of representatives of `K` modulo `H` has `[K : H ⊓ K]` elements. -/
lemma card_eq_relIndex (hy : IsRepresentativeSystem y K H) : Nat.card ι = H.relIndex K := by
  refine Nat.card_eq_of_bijective (fun i ↦ ((⟨y i, hy.mem i⟩ : K) : K ⧸ H.addSubgroupOf K))
    ⟨fun i j h ↦ hy.eq_of_sub_mem (mk_eq_mk_iff_sub_mem.1 h), fun q ↦ ?_⟩
  obtain ⟨i, (hi : (q.out : A) - y i ∈ H), -⟩ := hy.existsUnique q.out q.out.2
  exact ⟨i, (mk_eq_mk_iff_sub_mem.2 hi).symm.trans q.out_eq'⟩

/-- If `f` is constant on the classes of `K` modulo `H`, its sum over the representatives is
unchanged by translation by an element of `K`. -/
lemma sum_add_left (hy : IsRepresentativeSystem y K H) [Fintype ι] {M : Type} [AddCommMonoid M]
    {f : A → M} (hf : ∀ x ∈ K, ∀ x' ∈ K, x - x' ∈ H → f x = f x') {a : A} (ha : a ∈ K) :
    ∑ i : ι, f (a + y i) = ∑ i : ι, f (y i) := by
  choose σ hσ using fun i : ι ↦ (hy.existsUnique (a + y i) (add_mem ha (hy.mem i))).exists
  have h_inj : Function.Injective σ := fun i j h ↦
    hy.eq_of_sub_mem (by simpa [h] using sub_mem (hσ i) (hσ j))
  exact Fintype.sum_bijective σ h_inj.bijective_of_finite _ _ fun i ↦
    hf _ (add_mem ha (hy.mem i)) _ (hy.mem _) (hσ i)

open _root_.Classical in
/-- Orthogonality: for `ψ` multiplicative and trivial on `H`, the sum of `ψ` over representatives
of `K` modulo `H` is their number if `ψ` is trivial on `K`, and `0` otherwise. -/
lemma sum_character (hy : IsRepresentativeSystem y K H) [Fintype ι] {ψ : A → ℂ}
    (h_add : ∀ x x' : A, ψ (x + x') = ψ x * ψ x') (h_triv : ∀ x ∈ H, ψ x = 1) :
    ∑ i : ι, ψ (y i) = if ∀ x ∈ K, ψ x = 1 then (Fintype.card ι : ℂ) else 0 := by
  split_ifs with h
  · simp [h _ (hy.mem _)]
  · obtain ⟨a, ha, ha_ne⟩ : ∃ a ∈ K, ψ a ≠ 1 := by simpa using h
    have h_congr : ∀ x ∈ K, ∀ x' ∈ K, x - x' ∈ H → ψ x = ψ x' := fun x _ x' _ h_sub ↦ by
      rw [← sub_add_cancel x x', h_add, h_triv _ h_sub, one_mul]
    have h_shift : ψ a * ∑ i : ι, ψ (y i) = ∑ i : ι, ψ (y i) := by
      simpa only [h_add, ← Finset.mul_sum] using hy.sum_add_left h_congr ha
    exact (mul_left_eq_self₀.1 h_shift).resolve_left ha_ne

/-- If `[K : H ⊓ K]` is finite, `K` has a finite system of representatives modulo `H`. -/
lemma exists_of_relIndex_ne_zero (h_index : H.relIndex K ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → A), IsRepresentativeSystem y K H :=
  ⟨K ⧸ H.addSubgroupOf K, AddSubgroup.fintypeOfIndexNeZero h_index, fun q ↦ (q.out : A), out K H⟩

end IsRepresentativeSystem

end Representatives

/-- The index of `N L` in a free `ℤ`-module `L` of finite rank `r` is `N ^ r`. -/
lemma relIndex_map_nsmul_toAddSubgroup {M : Type} [AddCommGroup M] (N : ℕ) (L : Submodule ℤ M)
    [Module.Free ℤ L] [Module.Finite ℤ L] :
    (L.toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex L.toAddSubgroup =
      N ^ Module.finrank ℤ L := by
  rw [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  exact AddSubgroup.index_range_nsmul L N

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  {F : (InfinitePlace E × n → ℂ) → ℂ} {δ : E} {N : ℕ}

lemma ratShift_neg_ratShift (y : n → E) : ratShift (-y) (ratShift y F) = F := by
  simp [ratShift_ratShift, ratRiemannForm, realImage_neg, ratShift_zero]

/-- The commutator `exp (2 π i {y, γ})`, with `{·,·}` the Riemann form `ratRiemannForm`, is
`exp (2 π i {-γ, y})`, as the Riemann form is alternating. -/
lemma ratPhase_swap (γ y : n → E) : ratPhase y γ = ratPhase (-γ) y := by
  rw [ratPhase, ratRiemannForm_swap γ y]
  simp [ratPhase, ratRiemannForm, realImage_neg]

/-- A translate `T_y F = ratShift y F` of a theta function for `Y` is one too if `T_y` commutes with
the translations along `Y`, that is, if the commutator `ratPhase γ y` is `1` for `γ ∈ Y`. -/
lemma IsThetaFunction.ratShift {Y : AddSubgroup (n → E)} (hF : IsThetaFunction Y F) {y : n → E}
    (hy : ∀ γ ∈ Y, ratPhase γ y = 1) : IsThetaFunction Y (ratShift y F) := by
  refine ⟨differentiable_thetaShift _ _ hF.differentiable, fun γ hγ ↦ ?_⟩
  rw [signedShift_apply, ratShift_comm, hy γ hγ, one_smul, ← map_smul, ← signedShift_apply,
    hF.signedShift_eq γ hγ]

/-- Let `F` be a theta function for `Y` and let `γ j` represent the classes of `𝔞₀ⁿ` modulo `Y`.
Then the sum of the signed translates of `F` by the `-γ j` is a theta function for `𝔞₀ⁿ`. -/
lemma IsThetaFunction.sum_signedShift [DecidableEq n]
    {Y : AddSubgroup (n → E)} (hF : IsThetaFunction Y F)
    {Γ : Type} [Fintype Γ] {γ : Γ → n → E} (hγ : IsRepresentativeSystem γ (idealLattice E n) Y) :
    IsThetaFunction (idealLattice E n) (∑ j : Γ, signedShift (-γ j) F) := by
  have h_periodic : ∀ x ∈ idealLattice E n, ∀ x' ∈ idealLattice E n, x - x' ∈ Y →
      signedShift (-x) F = signedShift (-x') F := fun x hx x' hx' h ↦ by
    rw [show -x = -x' + -(x - x') by abel,
      signedShift_add (neg_mem hx') (neg_mem (sub_mem hx hx')), hF.signedShift_eq _ (neg_mem h)]
  refine ⟨.sum fun j _ ↦ ?_, fun a ha ↦ ?_⟩
  · rw [signedShift_apply]
    exact (differentiable_thetaShift _ _ hF.differentiable).const_smul _
  · have h_term (j : Γ) : signedShift a (signedShift (-γ j) F) = signedShift (-(-a + γ j)) F := by
      rw [← signedShift_add ha (neg_mem (hγ.mem j)), neg_add, neg_neg]
    simpa only [map_sum, h_term] using hγ.sum_add_left h_periodic (neg_mem ha)

omit [WeilData E] in
lemma ne_zero_of_mul_star_eq (hN_ne : N ≠ 0) (hN : δ * star δ = N) : δ ≠ 0 :=
  fun h_zero ↦ hN_ne (by simpa [h_zero] using hN.symm)

section

omit [Fintype n]

/-- For an integral `δ` the lattice `δ̄ 𝔞₀ⁿ` lies in `𝔞₀ⁿ`. -/
lemma star_smul_idealLattice_le (hδ : (δ : 𝔸f E) ∈ Ô E) :
    star δ • idealLattice E n ≤ idealLattice E n := by
  rintro - ⟨γ, hγ, rfl⟩
  exact smul_mem_idealLattice (by simpa using star_mem_Ô hδ) hγ

/-- For a nonzero integral `δ` the lattice `𝔞₀ⁿ` lies in `δ⁻¹ 𝔞₀ⁿ`. -/
lemma idealLattice_le_inv_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hδ_ne : δ ≠ 0) :
    idealLattice E n ≤ δ⁻¹ • idealLattice E n :=
  fun _ hγ ↦ (mem_inv_smul_idealLattice hδ_ne).2 (smul_mem_idealLattice hδ hγ)

/-- For `δ δ̄ = N` and `δ ≠ 0`, the index of `δ̄ 𝔞₀ⁿ` in `δ⁻¹ 𝔞₀ⁿ` is that of `N 𝔞₀ⁿ` in `𝔞₀ⁿ`,
where `𝔞₀ⁿ = idealLattice E n`: multiplication by `δ` carries one pair to the other. -/
lemma relIndex_star_smul_inv_smul (hδ_ne : δ ≠ 0) (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
      ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) := by
  have h_small : δ • star δ • idealLattice E n = (idealLattice E n).map (nsmulAddMonoidHom N) := by
    ext x
    simp [smul_smul, hN, AddSubgroup.pointwise_smul_def, Nat.cast_smul_eq_nsmul]
  calc _ = (δ • star δ • idealLattice E n).relIndex (δ • δ⁻¹ • idealLattice E n) :=
        (AddSubgroup.relIndex_map_map_of_injective (f := DistribSMul.toAddMonoidHom (n → E) δ)
          _ _ (smul_right_injective _ hδ_ne)).symm
    _ = _ := by rw [h_small, smul_inv_smul₀ hδ_ne]

end

variable [DecidableEq n]

/-- The index of `N 𝔞₀ⁿ` in the lattice `𝔞₀ⁿ = idealLattice E n` is `N ^ (2 r)`, with `r` the number
of elements of `InfinitePlace E × n`: the real image `realLattice E n` of `𝔞₀ⁿ` is a lattice of
rank `2 r`. -/
lemma relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((idealLattice E n).map (nsmulAddMonoidHom N)).relIndex (idealLattice E n) =
      N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have h_rank : Module.finrank ℤ (realLattice E n) = 2 * Fintype.card (InfinitePlace E × n) := by
    rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card]
  have h_lattice : (realLattice E n).toAddSubgroup = (idealLattice E n).map realImageHom := rfl
  have h_real : ((idealLattice E n).map (nsmulAddMonoidHom N)).map realImageHom =
      (realLattice E n).toAddSubgroup.map (nsmulAddMonoidHom N) := by
    ext x
    -- `nsmul_eq_mul` is left out, so that `map_nsmul` applies
    simp [h_lattice, -nsmul_eq_mul, map_nsmul]
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ injective_realImageHom, h_real, ← h_lattice,
    relIndex_map_nsmul_toAddSubgroup, h_rank]

/-- For `δ` integral with `δ δ̄ = N ≠ 0`, the orders of `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` and `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` have the
product `N ^ (2 r)`, with `r` the number of elements of `InfinitePlace E × n`. -/
lemma relIndex_mul_relIndex_idealLattice (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    (star δ • idealLattice E n).relIndex (idealLattice E n) *
      (idealLattice E n).relIndex (δ⁻¹ • idealLattice E n) =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have hδ_ne : δ ≠ 0 := ne_zero_of_mul_star_eq hN_ne hN
  rw [AddSubgroup.relIndex_mul_relIndex _ _ _ (star_smul_idealLattice_le hδ)
    (idealLattice_le_inv_smul hδ hδ_ne), relIndex_star_smul_inv_smul hδ_ne hN,
    relIndex_map_nsmul_idealLattice]

/-- For `δ` integral with `δ δ̄ = N ≠ 0`, the group `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ`, where `𝔞₀ⁿ = idealLattice E n`,
has a finite system of representatives. -/
lemma exists_isRepresentativeSystem_inv_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    ∃ (Y : Type) (_ : Fintype Y) (y : Y → n → E),
      IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n) :=
  IsRepresentativeSystem.exists_of_relIndex_ne_zero <| right_ne_zero_of_mul <|
    (relIndex_mul_relIndex_idealLattice hδ hN_ne hN).trans_ne (pow_ne_zero _ hN_ne)

/-- For `δ` integral with `δ δ̄ = N ≠ 0`, the group `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ`, where `𝔞₀ⁿ = idealLattice E n`,
has a finite system of representatives. -/
lemma exists_isRepresentativeSystem_star_smul (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0)
    (hN : δ * star δ = N) :
    ∃ (Γ : Type) (_ : Fintype Γ) (γ : Γ → n → E),
      IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n) :=
  IsRepresentativeSystem.exists_of_relIndex_ne_zero <| left_ne_zero_of_mul <|
    (relIndex_mul_relIndex_idealLattice hδ hN_ne hN).trans_ne (pow_ne_zero _ hN_ne)

section Inversion

variable {Y Γ : Type} [Fintype Y] [Fintype Γ] {y : Y → n → E} {γ : Γ → n → E}

open _root_.Classical in
/-- Let `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`. For `x` in `𝔞₀ⁿ`, the sum of the commutators
`ratPhase x y = exp (2 π i {x, y})` over representatives `y` of `δ⁻¹ 𝔞₀ⁿ` modulo `𝔞₀ⁿ` is their
number if `x` lies in `δ̄ 𝔞₀ⁿ`, and `0` otherwise. -/
lemma sum_ratPhase_inv_smul
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hδ_ne : δ ≠ 0) {x : n → E} (hx : x ∈ idealLattice E n) :
    ∑ i : Y, ratPhase x (y i) =
      if x ∈ star δ • idealLattice E n then (Fintype.card Y : ℂ) else 0 := by
  rw [hy.sum_character (ratPhase_add_right x) (mem_idealLattice_iff_ratPhase.1 hx)]
  simp only [mem_star_smul_idealLattice_iff hδ_ne]

open _root_.Classical in
/-- Let `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`. For `x` in `δ⁻¹ 𝔞₀ⁿ`, the sum of the commutators
`ratPhase γ x = exp (2 π i {γ, x})` over representatives `γ` of `𝔞₀ⁿ` modulo `δ̄ 𝔞₀ⁿ` is their
number if `x` lies in `𝔞₀ⁿ`, and `0` otherwise. -/
lemma sum_ratPhase_star_smul
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) {x : n → E} (hx : x ∈ δ⁻¹ • idealLattice E n) :
    ∑ j : Γ, ratPhase (γ j) x = if x ∈ idealLattice E n then (Fintype.card Γ : ℂ) else 0 := by
  have h_triv : ∀ z ∈ star δ • idealLattice E n, ratPhase z x = 1 :=
    fun z hz ↦ (mem_star_smul_idealLattice_iff hδ_ne).1 hz x hx
  rw [hγ.sum_character (ψ := (ratPhase · x)) (fun z z' ↦ ratPhase_add_left z z' x) h_triv]
  -- `ratPhase z x = ratPhase (-x) z`, and `𝔞₀ⁿ` is its own dual.
  simp only [ratPhase_swap x, ← mem_idealLattice_iff_ratPhase, neg_mem_iff]

/-- For `δ ≠ 0` and `𝔞₀ⁿ = idealLattice E n`, there are as many classes of `δ⁻¹ 𝔞₀ⁿ` modulo `𝔞₀ⁿ`
as of `𝔞₀ⁿ` modulo `δ̄ 𝔞₀ⁿ`, as the commutator pairing makes them dual to each other. -/
lemma card_representatives_inv_smul_eq_card_star_smul
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) : Fintype.card Y = Fintype.card Γ := by
  -- Both cardinalities are the double sum of the pairing, taken in the two orders of summation.
  classical
  obtain ⟨i₀, hi₀ : ∀ i, y i ∈ idealLattice E n ↔ i = i₀⟩ := hy.exists_mem_iff_eq
  obtain ⟨j₀, hj₀ : ∀ j, γ j ∈ star δ • idealLattice E n ↔ j = j₀⟩ := hγ.exists_mem_iff_eq
  have h_left : ∑ j : Γ, ∑ i : Y, ratPhase (γ j) (y i) = Fintype.card Y := by
    simp [fun j ↦ sum_ratPhase_inv_smul hy hδ_ne (hγ.mem j), hj₀]
  have h_right : ∑ i : Y, ∑ j : Γ, ratPhase (γ j) (y i) = Fintype.card Γ := by
    simp [fun i ↦ sum_ratPhase_star_smul hγ hδ_ne (hy.mem i), hi₀]
  exact_mod_cast h_left.symm.trans (Finset.sum_comm.trans h_right)

/-- For `δ` integral with `δ δ̄ = N ≠ 0` and `𝔞₀ⁿ = idealLattice E n`, the representatives `y` of
`δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and `γ` of `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ` both number `N ^ r`, with `r` the number of elements of
`InfinitePlace E × n`. -/
lemma card_representatives_idealLattice
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) :
    Fintype.card Y = N ^ Fintype.card (InfinitePlace E × n) ∧
      Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) := by
  -- The two orders are equal and their product is `N ^ (2 r)`.
  have h_eq : Fintype.card Y = Fintype.card Γ :=
    card_representatives_inv_smul_eq_card_star_smul hy hγ (ne_zero_of_mul_star_eq hN_ne hN)
  have h_mul : Fintype.card Γ * Fintype.card Y = N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hy.card_eq_relIndex,
      hγ.card_eq_relIndex, relIndex_mul_relIndex_idealLattice hδ hN_ne hN]
  have h_card : Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) :=
    Nat.mul_self_inj.1 (by rw [← pow_add, ← two_mul, ← h_mul, h_eq])
  exact ⟨h_eq.trans h_card, h_card⟩

/-- Let `F` be a theta function (entire, fixed by the signed translations) for `δ̄ 𝔞₀ⁿ`, `δ ≠ 0`,
with `𝔞₀ⁿ = idealLattice E n`, and let `y`, `γ` run over representatives of `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and
`𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ`. With `T_y = ratShift y` the translation and `S_γ = signedShift γ` the signed
translation, `∑_y T_(-y) ∑_γ S_(-γ) T_y F` is `F` times the number of the `y`. -/
lemma IsThetaFunction.sum_ratShift_sum_signedShift
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ_ne : δ ≠ 0) (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∑ i : Y, New.ratShift (-y i) (∑ j : Γ, signedShift (-γ j) (New.ratShift (y i) F)) =
      (Fintype.card Y : ℂ) • F := by
  -- Conjugating `S_(-γ)` by `T_y` multiplies it by a character of `y`; summing over `y` leaves
  -- only the `γ` in `δ̄ 𝔞₀ⁿ`.
  classical
  have h_conj (x z : n → E) :
      New.ratShift (-z) (signedShift x (New.ratShift z F)) = ratPhase x z • signedShift x F := by
    rw [signedShift_apply, ratShift_comm x, map_smul, map_smul, ratShift_neg_ratShift,
      signedShift_apply, smul_comm]
  obtain ⟨j₀, hj₀ : ∀ j, γ j ∈ star δ • idealLattice E n ↔ j = j₀⟩ := hγ.exists_mem_iff_eq
  calc _ = ∑ j : Γ, (∑ i : Y, ratPhase (-γ j) (y i)) • signedShift (-γ j) F := by
        simpa only [map_sum, h_conj, Finset.sum_smul] using Finset.sum_comm
    _ = (Fintype.card Y : ℂ) • signedShift (-γ j₀) F := by
        simp [fun j ↦ sum_ratPhase_inv_smul hy hδ_ne (neg_mem (hγ.mem j)), hj₀]
    _ = (Fintype.card Y : ℂ) • F := by rw [hF.signedShift_eq _ (neg_mem ((hj₀ j₀).2 rfl))]
/-- Fourier inversion for theta functions in a standard space `V` (all signs are `+1`, the point is
the identity). Let `δ` be integral with `δ δ̄ = N ≠ 0` and `F` a theta function for `δ̄ 𝔞₀ⁿ`, where
`𝔞₀ⁿ = idealLattice E n`: `F` is entire and fixed by the signed translations `signedShift` along
`δ̄ 𝔞₀ⁿ`. Let `y`, `γ` represent `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ`. With `T_y = ratShift y`, the sum
of the `signedShift (-γ) (T_y F)` is a multiple `c_y ϑ` of the theta function `ϑ` of the vacuum, and
`∑ c_y T_(-y) ϑ = N ^ r F`, with `r` the number of elements of `InfinitePlace E × n`. -/
lemma Space.exists_smul_entireTheta_vacElem_eq {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • entireTheta V.vacElem = ∑ j : Γ, signedShift (-γ j) (ratShift (y i) F)) ∧
      ∑ i : Y, c i • ratShift (-y i) (entireTheta V.vacElem) =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • F := by
  have hδ_ne : δ ≠ 0 := ne_zero_of_mul_star_eq hN_ne hN
  have h_multiple (i : Y) : ∃ c : ℂ,
      c • entireTheta V.vacElem = ∑ j : Γ, signedShift (-γ j) (ratShift (y i) F) := by
    have h_phase : ∀ x ∈ star δ • idealLattice E n, ratPhase x (y i) = 1 :=
      fun x hx ↦ (mem_star_smul_idealLattice_iff hδ_ne).1 hx _ (hy.mem i)
    exact V.isThetaFunction_iff.1 ((hF.ratShift h_phase).sum_signedShift hγ)
  choose c hc using h_multiple
  refine ⟨c, hc, ?_⟩
  calc _ = ∑ i : Y, ratShift (-y i) (∑ j : Γ, signedShift (-γ j) (ratShift (y i) F)) := by
        simp only [← map_smul, hc]
    _ = (Fintype.card Y : ℂ) • F := hF.sum_ratShift_sum_signedShift hy hγ hδ_ne
    _ = (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • F := by
        rw [(card_representatives_idealLattice hy hγ hδ hN_ne hN).1, Nat.cast_pow]

/-- Fourier inversion in a standard space `V` (all signs are `+1`, the point is the identity). Let
`δ` be integral with `δ δ̄ = N ≠ 0` and let the theta function `entireTheta φ` of a vector `φ` of
`𝒮 V` be entire and fixed by the signed translations along `δ̄ 𝔞₀ⁿ`, where `𝔞₀ⁿ = idealLattice E n`.
Let `y` run over `δ⁻¹ 𝔞₀ⁿ⧸𝔞₀ⁿ` and `γ` over `𝔞₀ⁿ⧸δ̄ 𝔞₀ⁿ`. Then the sum of the signed translates, by
`V.finHeisenbergOp`, of `ρ(-y) φ` by the `γ` is a multiple `c_y vac` of the vacuum, and
`∑ c_y ρ(y) vac = N ^ r φ`. Here `ρ(y)` is the translation `V.ϱ` by the adelic vector
`finVec (finiteImage y)`, with finite part `y` (as `finiteImage` divides by the finite idele `α`
and `finVec` multiplies by it) and infinite part zero, and `r` is the number of elements of
`InfinitePlace E × n`.

This is used instead of the upper bound in Frobenius's formula for the dimension of a space of
classical theta functions (the Pfaffian of the Riemann form), for the lattice `δ̄ 𝔞₀ⁿ` and theta
functions of the form `entireTheta φ` only. -/
theorem Space.fourier_inversion {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n))
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ c : Y → ℂ,
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by
  -- Both equations may be checked on theta functions, as `φ ↦ entireTheta φ` is injective.
  obtain ⟨c, h_average, h_inversion⟩ := V.exists_smul_entireTheta_vacElem_eq hy hγ hδ hN_ne hN hφ
  refine ⟨c, fun i ↦ V.injective_entireThetaHom ?_, V.injective_entireThetaHom ?_⟩
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_finHeisenbergOp,
      entireTheta_rho, neg_neg] using h_average i
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_rho] using h_inversion

end Inversion

/-- Let `δ` be integral with `δ δ̄ = N ≠ 0` and let `V` be a standard space (all signs are `+1` and
the point is the identity). Every theta function `F` for the lattice
`δ̄ 𝔞₀ⁿ = star δ • idealLattice E n`, that is, every entire function fixed by the signed
translations along it, is the theta function `entireTheta φ` of a vector `φ` of the finite part
`V.finitePart` (a subspace containing the vacuum and stable under the translations `V.ϱ (finVec _)`)
of `𝒮 V`. -/
theorem Space.exists_entireTheta_eq_of_isThetaFunction {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    (hF : IsThetaFunction (star δ • idealLattice E n) F) :
    ∃ φ ∈ V.finitePart, entireTheta φ = F := by
  obtain ⟨Y, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := n) hδ hN_ne hN
  obtain ⟨Γ, _, γ, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := n) hδ hN_ne hN
  obtain ⟨c, -, h_inversion⟩ := V.exists_smul_entireTheta_vacElem_eq hy hγ hδ hN_ne hN hF
  refine ⟨((N : ℂ) ^ Fintype.card (InfinitePlace E × n))⁻¹ •
    ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ <| sum_mem fun i _ ↦
      Submodule.smul_mem _ _ (rho_finVec_mem_finitePart _ vacElem_mem_finitePart)
  · rw [← entireThetaHom_apply, map_smul, map_sum]
    simp [entireThetaHom_apply, entireTheta_rho, h_inversion, smul_smul, hN_ne]

/-- Let `V` be a standard space (all signs are `+1` and the point is the identity), let `δ` be
integral with `δ δ̄ = N ≠ 0`, and let the theta function `entireTheta φ` of `φ` be one for `δ̄ 𝔞₀ⁿ`
(fixed by the signed translations along it), where `𝔞₀ⁿ = idealLattice E n`. There are finite
families of `y` with `δ y ∈ 𝔞₀ⁿ` and, indexed by `N ^ r` elements, of `γ ∈ 𝔞₀ⁿ`, and numbers
`c_y`, such that `c_y vac` is the signed sum of the translates of `ρ(-y) φ` by the `γ`, and
`∑ c_y ρ(y) vac = N ^ r φ`. Here `r` is the number of elements of `InfinitePlace E × n`, `vac` the
vacuum `V.vacElem`, `ρ(y)` the translation `V.ϱ` by the vector `finVec (finiteImage y)` with
infinite part zero, and `V.finHeisenbergOp` the signed translation. -/
theorem Space.exists_fourier_coefficients {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {φ : 𝒮 V}
    (hφ : IsThetaFunction (star δ • idealLattice E n) (entireTheta φ)) :
    ∃ (Y Γ : Type) (_ : Fintype Y) (_ : Fintype Γ) (y : Y → n → E) (γ : Γ → n → E) (c : Y → ℂ),
      (∀ i : Y, δ • y i ∈ idealLattice E n) ∧
      (∀ j : Γ, γ j ∈ idealLattice E n) ∧
      Fintype.card Γ = N ^ Fintype.card (InfinitePlace E × n) ∧
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        (N : ℂ) ^ Fintype.card (InfinitePlace E × n) • φ := by
  obtain ⟨Y, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := n) hδ hN_ne hN
  obtain ⟨Γ, _, γ, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := n) hδ hN_ne hN
  obtain ⟨c, h_average, h_inversion⟩ := V.fourier_inversion hy hγ hδ hN_ne hN hφ
  exact ⟨Y, Γ, inferInstance, inferInstance, y, γ, c,
    fun i ↦ (mem_inv_smul_idealLattice (ne_zero_of_mul_star_eq hN_ne hN)).1 (hy.mem i),
    hγ.mem, (card_representatives_idealLattice hy hγ hδ hN_ne hN).2, h_average, h_inversion⟩

/-- Let `E` be a CM field with Weil data, `V : Space E n ε` a hermitian space, `φ` a vector of
`𝒮 V`, and `a j`, `b`, `x` finite adelic vectors. Write `ρ(b) φ = V.ϱ (finVec b) φ` for the
translate of `φ` by `finVec b`, the adelic vector with finite part `α b` and infinite part zero,
where `α` is the finite idele of the Weil data. The value at `finVec x` of the sum over `j` of the
operators `V.finHeisenbergOp (a j)` (scalar-twisted translates) applied to `ρ(b) φ` equals a sum
over `j` of values of `φ` at some vectors `finVec (z j)`, each multiplied by the value at some `w j`
of the finite-adelic character `selfDualAddChar`. -/
lemma Space.exists_sum_finHeisenbergOp_apply_eq {ε : n → ℤˣ} (V : Space E n ε) {J : Type}
    [Fintype J] (a : J → n → 𝔸f E) (b x : n → 𝔸f E) (φ : 𝒮 V) :
    ∃ (w : J → 𝔸f E) (z : J → n → 𝔸f E),
      (∑ j : J, V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ)) (finVec x) =
        ∑ j : J, selfDualAddChar E (w j) * φ (finVec (z j)) := by
  -- Composing the translations gives one by `a j + b`, so `φ` is evaluated at `x + (a j + b)`, and
  -- the phases add up.
  let w (j : J) : 𝔸f E := traceOneAdele * half * star (a j) ⬝ᵥ a j +
    (half * star b ⬝ᵥ a j + half * star (a j + b) ⬝ᵥ x)
  have h_term (j : J) : V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ) (finVec x) =
      selfDualAddChar E (w j) * φ (finVec (x + (a j + b))) := by
    rw [← theta_rho]
    simp only [w, finHeisenbergOp, semichar, _root_.smul_apply, map_smul,
      rho_finVec_rho_finVec,
      smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, theta_rho]
  refine ⟨w, fun j ↦ x + (a j + b), ?_⟩
  rw [← theta_rho]
  simp only [map_sum, theta_rho, h_term]

/-- Let the values of a vector `φ` of `𝒮 V` at the points `finVec x` with infinite part zero be
integral at `p`, that is, of norm at most `1` under the embedding `ιₚ : ℂ → ℂ_[p]` given by the
instance `PadicPlace p`. If a multiple `c • vac` of the vacuum `V.vacElem` is a sum of signed
translates `V.finHeisenbergOp (a j)` of the translate `V.ϱ (finVec b) φ`, then the values of
`c • vac` at these points are integral too. -/
lemma Space.norm_mul_vacElem_le_one_of_eq_sum {ε : n → ℤˣ} (V : Space E n ε) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {φ : 𝒮 V} (hφ : ∀ x : n → 𝔸f E, ‖ιₚ (φ (finVec x))‖ ≤ 1)
    {c : ℂ} {J : Type} [Fintype J] {a : J → n → 𝔸f E} {b : n → 𝔸f E}
    (hc : c • V.vacElem = ∑ j : J, V.finHeisenbergOp (a j) (V.ϱ (finVec b) φ)) (x : n → 𝔸f E) :
    ‖ιₚ (c * V.vacElem (finVec x))‖ ≤ 1 := by
  -- The value is a sum of values of `φ` times roots of unity.
  obtain ⟨w, z, h_sum⟩ := V.exists_sum_finHeisenbergOp_apply_eq a b x φ
  have h_root (j : J) : ‖ιₚ (selfDualAddChar E (w j))‖ = 1 :=
    ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  rw [← V.smul_apply, hc, h_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  rw [map_mul, norm_mul, h_root j, one_mul]
  exact hφ (z j)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.FrobeniusCongruence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frobenius congruence for `θ` and the coefficient of `z ^ (p - 1)` in `x`

Let `d ≡ 7` modulo `8` be a prime, `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`, and `p` a prime that does not split in `K`. This file proves that
`θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`. For `g = -log θ` it follows that
`q_p g(z) - g(π_p z)` lies in `π_p 𝒪[[y]]`. Independently of this congruence, it shows by a
recursion that at an inert prime the coefficient of `z ^ (p - 1)` in `x` is a unit; this is used in
the last step for the exponent on one curve (`New.CMLattice.norm_coeff_exponentSeries_eq_one`).

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`: it is `1`, `-1`, `0` when `p` is split, inert,
  ramified in `K`.
* `π_p = piPrime d p` is `√-d` for `p = d` and `p` otherwise; `q_p = primeNorm d p` is `p ^ 2` for
  inert `p` and `p` otherwise.
* `PadicPlace p` is the choice of a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`, and `taylorVia ιₚ f` is
  the Taylor series of `f` at `0`, with coefficients sent to `ℂ_[p]` by `ιₚ`.
* `θ`, `x`, `y` are the series of the theta function `C.θ`, of `C.translatedX z = ℘(z + t) - ℘(t)`
  and of `C.translatedY z = (℘'(z + t) - a₁ x(z)) / 2`. Here `t = C.t` is the chosen point of order
  two, the lattice is scaled so that `℘''(t) = 2`, and `a₁ = C.a₁` satisfies `a₁ ^ 2 = 12 ℘(t)`;
  moreover `g = C.negLogTheta = -log θ`.
* `C.integralSeriesRing = 𝒪[[y]]` is the ring of power series in `y` with coefficients in the
  valuation ring `𝒪` of `ℂ_[p]`.

## Main definitions and results

* `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`: at a non-split prime `p` the
  quotient `θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`.
* `New.CMLattice.exists_negLogTheta_frobenius_congruence`: `q_p g(z) - g(π_p z) ∈ π_p 𝒪[[y]]` for
  `g = -log θ`.
* `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`: at an inert prime `p` the coefficient
  of `z ^ (p - 1)` in the series `x` is a unit.
-/

/-!
## The Frobenius congruence for `θ`

The quotient `θ(π_p z) / θ(z) ^ q_p` is a polynomial in `x` of degree less than `q_p / 2`, so the
congruence can be checked below the degree `q_p`, where `π_p g` is integral.
-/

section FrobeniusCongruence

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]

/-- A prime `p` with `chiK d p ≠ 1`, that is, with Legendre symbol `(p / d) ≠ 1`, so that `p` does
not split in `ℚ(√-d)`, is odd (`p ≠ 2`), as `2` splits. -/
lemma ne_two_of_chiK_ne_one (hp : chiK d p ≠ 1) : p ≠ 2 := by
  rintro rfl
  exact hp QuadField.chiK_two

end New

end FrobeniusCongruence

/-!
## The coefficient of `z ^ (p - 1)` in `x` at an inert prime

The numbers `h_n = [z ^ (p - 1)] x ^ n` satisfy a three-term recursion modulo `p` that leads from
`h_0 = 0` and `h_1` to `h_((p - 1) / 2) = 1`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.Exponent
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The exponent on one curve

Let `d ≡ 7` mod `8` be a prime (`PrimeSevenModEight d`), let `p` be a prime that does not split in
`ℚ(√-d)`, and let `𝒪` (`valRingCp p`) be the ring of integers of `ℂ_p`; a series is integral if its
coefficients lie in `𝒪`.

* `New.CMLattice.exists_exponent_tsum`: for some `ϖ` of valuation `ρ_p` the series `θ(ϖ z)` is
  integral up to one exponential `exp (c_ϖ Ξ₁)`, where `c_ϖ = ϖ ^ (p + 1) / p`, the series `Ξ₁` is
  integral, and modulo `π_p` it has only terms `(z ^ p ^ e * z) ^ p ^ j` with `e ∈ I_p°`
  (`partnerExponents d p`: the odd numbers, and all numbers if `p = d`).

The proof has four steps.

1. Averaging `ζ ^ (-p - 1) g(ζ z)` over the `(q_p - 1)`-th roots of unity `ζ` replaces `g = -log θ`
   by its part `g^♭` in the degrees `≡ p + 1` mod `q_p - 1`.
2. The Frobenius congruence gives a functional equation for `Ξ₁ = -g^♭(ϖ z) / c_ϖ`.
3. The equation is solved degree by degree. With `Y = T(ϖ z) / ϖ ≡ ∑_j z ^ q_p ^ j` and a number
   `λ ∈ 𝒪` one has `Ξ₁ ≡ λ Y ^ (p + 1)` for inert `p` and `Ξ₁ ≡ λ (Y ^ 2 - z ^ 2 / 2)` for `p = d`.
   The coefficients of the terms are `λ` in the first case, and `λ / 2`, `λ` or `2 λ` in the second.
4. For inert `p` the coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit, and so is `λ`.

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`; the prime `p` is non-split if `chiK d p ≠ 1`.
* `q_p = primeNorm d p` is the norm of a prime above `p`, `π_p = piPrime d p` is `√-d` if `p = d`
  and `p` otherwise, and `ρ_p = varpiValuation d p` is `v(π_p) / (q_p - 1)` with `v(p) = 1`.
* `C : CMLattice d` is a lattice in `ℂ` that is stable under the ring of integers of `ℚ(√-d)`, with
  a chosen point `t` of order two.
* `taylorVia ιₚ C.θ` is the Taylor series over `ℂ_p` of the theta function `θ` of `C`, along the
  embedding `ιₚ : ℂ →+* ℂ_[p]` fixed by `PadicPlace p`, and `C.negLogTheta` is `g = -log θ`.
* `C.integralSeriesRing` is the ring `𝒪[[y]] = 𝒪[[T]]`, where `y` is the Taylor series of
  `C.translatedY` and `T = C.formalParam` is the formal parameter.

## Relation to the literature

Earlier bounds for one curve at inert primes, which are not used: Bannai–Kobayashi, Algebraic theta
functions and the p-adic interpolation of Eisenstein–Kronecker numbers (first arXiv version, Theorem
4.1); Bannai–Kobayashi, Integral structures on p-adic Fourier theory; Bannai–Kobayashi–Yasuda, The
radius of convergence of the p-adic sigma function; Fujiwara, On divisibilities of special values of
real analytic Eisenstein series.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New

/-- The least positive degree `i₀ ≡ p + 1` mod `q_p - 1` at a non-split prime: `2` if `p = d`, and
`p + 1` if `p` is inert. -/
def leastFlatDegree (d p : ℕ) : ℕ := if p = d then 2 else p + 1

section Numbers
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]

/-- Let `d ≡ 7` mod `8` be a prime. A prime `p` with Legendre symbol `chiK d p = (p / d) ≠ 1` is
ramified in `ℚ(√-d)`, with norm `q_p = primeNorm d p = p`, or inert, with `(p / d) = -1` and
`q_p = p²`. -/
lemma ramified_or_inert (hp : chiK d p ≠ 1) :
    p = d ∧ primeNorm d p = p ∨ p ≠ d ∧ chiK d p = -1 ∧ primeNorm d p = p ^ 2 := by
  rcases chiK_cases d p with ⟨hd, h_zero⟩ | ⟨hd, h_split | h_inert⟩
  · exact .inl ⟨hd, by simp [primeNorm, h_zero]⟩
  · exact absurd h_split hp
  · exact .inr ⟨hd, h_inert, by rw [primeNorm, ite_eq_left h_inert]⟩

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), the degree `i₀ = leastFlatDegree d p` is
less than `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma leastFlatDegree_lt (hp : chiK d p ≠ 1) : leastFlatDegree d p < primeNorm d p - 1 := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, hq⟩
  · grind [leastFlatDegree, (PrimeSevenModEight.mod_eight : d % 8 = 7)]
  · have h3 : 3 ≤ p := (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
    rw [leastFlatDegree, ite_eq_right hd, hq, Nat.lt_sub_iff_add_lt]
    nlinarith

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), one has `p + 1 ≡ i₀ = leastFlatDegree d p`
mod `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma add_one_modEq_leastFlatDegree (hp : chiK d p ≠ 1) :
    p + 1 ≡ leastFlatDegree d p [MOD primeNorm d p - 1] := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, -⟩
  · have h_eq : p + 1 = p - 1 + 2 := by grind [(Fact.out : p.Prime).pos]
    rw [leastFlatDegree, ite_eq_left hd, hq, h_eq]
    exact Nat.add_modEq_left
  · rw [leastFlatDegree, ite_eq_right hd]

end Numbers

namespace CMLattice
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

/-! ## Step 1: averaging -/

/-- The series `g^♭`: the part of `g = -log θ` (`C.negLogTheta`) in the degrees `≡ p + 1` mod
`q_p - 1`, where `q_p = primeNorm d p` and `θ` is the theta function of `C`, a lattice with complex
multiplication by the ring of integers of `ℚ(√-d)`. -/
noncomputable def negLogThetaPart : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) (p + 1) C.negLogTheta

/-- The exponent `Ξ₁ = -g^♭(ϖ z) / c_ϖ`, where `g^♭ = C.negLogThetaPart` and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
noncomputable def exponentSeries (ϖ : ℂ_[p]) : ℂ_[p]⟦X⟧ :=
  -(ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ C.negLogThetaPart

/-! ## Step 2: the functional equation -/

/-! ## Step 3: solving the functional equation -/

/-- Let `p` be non-split in `ℚ(√-d)`, that is, `chiK d p ≠ 1`, and `q_p = primeNorm d p`. For any
`ϖ`, the exponent `Ξ₁ = C.exponentSeries ϖ` has no terms below the degree
`i₀ = leastFlatDegree d p`, the least positive degree congruent to `p + 1` mod `q_p - 1`. -/
lemma coeff_exponentSeries_eq_zero_of_lt {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastFlatDegree d p) :
    coeff n (C.exponentSeries ϖ) = 0 := by
  have h_degree_lt : leastFlatDegree d p < primeNorm d p - 1 := leastFlatDegree_lt hp
  have h_not : ¬n ≡ p + 1 [MOD primeNorm d p - 1] := fun h ↦ by
    have h_modEq : n ≡ leastFlatDegree d p [MOD primeNorm d p - 1] :=
      h.trans (add_one_modEq_leastFlatDegree hp)
    exact hn.ne (h_modEq.eq_of_lt_of_lt (hn.trans h_degree_lt) h_degree_lt)
  simp [exponentSeries, negLogThetaPart, congruencePart, h_not]

end CMLattice

open _root_.PowerSeries.WithPiTopology

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.FormalGroup.Resolution
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Resolutions of the identity and power series in the compositions `y(μ_i z)`

This file is about families of vectors `u j` in `Eⁿ`, taken `m j` times, with
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by `InfinitePlace E × n`, where `u j`
is read as such a vector through the CM type, and about power series composed with linear forms
`μ_i z`: products of the series `θ(μ_i z)`, for the theta function `θ` of a lattice `C`, and
integral series in the `y(μ_i z)`, for the parameter `y` of the elliptic curve of `C`.

The following imported notions occur in the statements.

* `Φ w` is the complex embedding of the CM type at the infinite place `w` of `E`.
* `ιₚ` is a fixed embedding of `ℂ` into `ℂ_p`, and `valRingCp p` is the closed unit ball of `ℂ_p`.
* `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the series
  `y(μ_i z)`, where `y` is the Taylor series of the parameter `C.translatedY` of the curve.

## Main definitions and results

* `New.dagger`: the coefficients of the linear form `y† z` of a vector `y` in `Eⁿ`;
  `New.daggerForms`: the same for a family of vectors, read in `ℂ_p`.
* `New.IsResolution`: families of vectors `u j`, taken `m j` times, with
  `z = ∑ m j (u j† z) u j` (Parseval frames).
* `New.IsIntegralAbove`: elements of `E` that are integral at all places above `p`; they are
  quotients of elements of `𝓞 E` by natural numbers prime to `p`
  (`New.IsIntegralAbove.exists_mul_eq`).
* `New.CMLattice.thetaProd`: the product of copies of `θ` along linear forms.
* `New.CMLattice.rescale_thetaProd`, `New.CMLattice.rescale_mem_multiSeriesRing`: scaling the
  variables scales the linear forms in a product of copies of `θ` and in an integral series in
  copies of the parameter.
* `New.CMLattice.pderiv_mem_multiSeriesRing`: for integral linear forms, partial derivatives
  preserve the ring of such series.

## Relation to the literature

A resolution of the identity is a Parseval frame.
-/

/-! ## Resolutions of the identity, integrality above a prime, and products of theta series -/

section Resolution

open _root_.NumberField _root_.ComplexConjugate _root_.IsDedekindDomain

namespace New
variable {E n J : Type} [DecidableEq n] [Field E] [CMType E] [Fintype J]

variable {p : ℕ} [Fact p.Prime]

/-- The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`,
as a power series with coefficients in `ℂ_p`. Here `C` is a lattice in `ℂ` with a point `t` of
order two, stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`; `C.θ` is the twisted
translate by `t` of its sigma function, normalized by `θ(0) = 1`; `taylorVia ιₚ f` is the Taylor
series of `f` at `0`, its coefficients read in `ℂ_p` by the embedding `ιₚ` of `ℂ`; and
`linearSeries (μ j)` is the linear form `μ_j z = ∑ μ j x * z x`. -/
noncomputable def CMLattice.thetaProd [PadicPlace p] {d : ℕ} (C : CMLattice d) {X : Type}
    [Fintype X] (μ : J → X → ℂ_[p]) (m : J → ℕ) : MvPowerSeries X ℂ_[p] :=
  ∏ j : J, (taylorVia ιₚ C.θ).subst (linearSeries (μ j)) ^ m j

end New

end Resolution

/-! ## Scaling and derivatives of series composed with linear forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IsHermitianUnit end GRHReadable.New.Floors.IsHermitianUnit
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

section UnipotentApproximation

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.TraceOne _root_.Fact _root_.GRHReadable.New.Floors.IsHermitianUnit _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.RingHom

namespace New.Filling

variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] {S : Filling E 𝔰}

@[simp]
lemma unipotentChar_one : S.unipotentChar 1 = 1 := by
  simp [unipotentChar, simpleRootSum_eq_zero_of_mem_besselH]

end New.Filling

end UnipotentApproximation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Terms
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.norm_sq_middle_part_eq`, `New.Filling.map_termDisc_eq_norm`: a norm identity, which
  makes `S.termDisc γ` real and nonnegative at every infinite place. So `S.termDisc γ` is totally
  positive or zero (`New.Filling.termDisc_pos_or_eq_zero`).
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

noncomputable section

section FlagsAndCellRanks

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype

namespace New

variable {R : Type*} {E : Type} [CommRing R] [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  [StarRing R] {T : 𝔰.Form R}

/-- The frame f = (e₁, …, e_ϱ, z) and its image γf satisfy fx = γfy for some coefficient vectors
x, y that vanish at indices above a and have x_a = c, y_a = c'. -/
def PairOccursAt (γ : T.G) (c c' : R) (a : Fin (𝔰.ϱ + 1)) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → R,
    frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) *ᵥ x = frameImage γ.val.val *ᵥ y ∧
    x a = c ∧ y a = c' ∧ ∀ b : Fin (𝔰.ϱ + 1), b > a → x b = 0 ∧ y b = 0

/-- For some c with c c̄ = 1 and every index a ≥ j (counted from 0), the flags of f and γf share a
vector with leading coefficients c and 1 at a. -/
def NormOnePairOccursFrom (j : ℕ) (γ : T.G) : Prop :=
  ∃ c : R, c * star c = 1 ∧ ∀ a : Fin (𝔰.ϱ + 1), j ≤ a.val → PairOccursAt γ c 1 a

namespace Filling

/-! ### Forms, coordinates, cell ranks and nearness -/

/-- γ has cell rank j ≤ ϱ+1: `New.NormOnePairOccursFrom` j holds, the leading minor D_j of
`S.frameProducts γ` is nonzero, and `S.termDisc γ` is nonzero exactly when j = ϱ+1. -/
@[mk_iff]
structure HasCellRank (j : Fin (𝔰.ϱ + 1 + 1)) (γ : S.G E) : Prop where
  /-- For some c with c c̄ = 1 and every index a ≥ j, the flags of the frame f and of γf share a
  vector with leading coefficients c and 1 at a. -/
  normOnePairOccursFrom : NormOnePairOccursFrom j.val γ
  /-- The leading minor D_j of the products of the two frames is nonzero. -/
  leadingMinor_ne_zero : leadingMinor (S.frameProducts γ) j ≠ 0
  /-- The cell rank is the top one, ϱ+1, exactly when `S.termDisc γ` is nonzero. -/
  lt_iff_termDisc_ne_zero : 𝔰.ϱ < j.val ↔ S.termDisc γ ≠ 0

end Filling

end New

end FlagsAndCellRanks

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Link
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links of isometries, the link isometry Υ_γ, and invariance under `besselU`

Let `γ` be an isometry of the form `T.splitGram`, which is made of `ϱ` hyperbolic planes and a
middle space with Gram matrix `T`. Let `A` be the span of the first `ϱ` basis vectors, and let
`New.frameImage γ` be the image of the frame `(e₁, …, e_ϱ, z)`. The link of `γ` is the set of pairs
of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and `γ A`.

A filling `S` over a CM field `E` provides a prime `N = S.N`. Its middle space is `X₀ ⊥ E z_N`,
where `X₀` has an orthonormal basis indexed by `𝔰.κ` and `z = z_N` has the norm `-N`. The positive
space `X₀ ⊥ E z⁺` has the same coordinates, and `z⁺` has the norm `N`. After an exchange of the
`z_N`-coordinates of the two members of each pair (`linkSource`, `linkTarget`), the link is the
graph of an isometry `Υ_γ` (`linkIsometry`) of the positive space. The quantity `termDisc γ`
vanishes if and only if the spans of the frame and of its image under `γ` share a nonzero vector.

## Main definitions and results

* `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`: the link and `New.frameDisc` are
  unchanged under `γ ↦ u⁻¹ γ u'` with `u`, `u'` in `besselU`.
* `New.NormOnePairOccursFrom.besselU_mul`, `New.NormOnePairOccursFrom.inv`: the norm-one pair
  condition is preserved by left multiplication by `besselU` and by inversion. With the invariance
  of the minors and of `termDisc`, this makes the cells stable (`New.Filling.isStable_hasCellRank`).
* `New.Filling.frameDisc_weylElem_mul`, `New.Filling.link_weylElem_mul_eq_iff`: values on the big
  cell, at `weylElem 𝔰.ϱ p * σ` with `σ` an isometry of the middle space. There the link determines
  `σ`.
* `New.Filling.linkIsometry`, `New.Filling.mem_link_iff_linkIsometry`: the isometry `Υ_γ`, and the
  link as its graph.
* `New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`:
  the link on combinations of the second frame, and the norm identity that follows.
* `New.Filling.termDisc_eq_zero_iff`: the criterion for the vanishing of `termDisc γ`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `ϱ` hyperbolic planes and a middle space with Gram
  matrix `T`. The basis is `e₁, …, e_ϱ`, the middle vectors, `e*₁, …, e*_ϱ` (indices `New.eStar`).
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for this basis.
* `New.Shape.Form.frameGram`: the `(ϱ + 1) × (ϱ + 1)` matrix of the products `h(f_j, γ f_l)` of the
  frame `f` with its image under `γ`, where `h` is the form `T.splitGram`.
* `New.Filling`: arithmetic data over a CM field `E`, among them the prime `S.N`. The matrix
  `S.ratMiddle E` is the Gram matrix of `X₀ ⊥ E z_N`, `S.ratGram` is its `splitGram`, `S.G E` is the
  group of isometries of `S.ratGram`, and `S.frameProducts γ` is the frame Gram matrix of `γ`.
* `New.frameDisc`: for a matrix of size `ϱ + 1` with leading minors `D_l`, the quantity
  `|D_{ϱ+1}|² - N² |D_ϱ|²`. Its value at `S.N` and the frame Gram matrix of `γ` is
  `New.Filling.termDisc γ`.
* `New.NormOnePairOccursFrom j γ`, the condition that a norm-one pair occurs from `j`: there is a
  `c` with `c c̄ = 1` such that, for every frame index `a ≥ j` (counted from `0`), the flags of `f`
  and `γ f` share a vector with leading coefficients `c` and `1` at `a`.
-/

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

section StableCells
open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

omit [StarRing F] in
/-- The form `T.splitGram` exchanges the first and last blocks of coordinates of `v` and applies `T`
to the middle block. -/
lemma splitGram_mulVec (v : 𝔰.BesselIndex → F) :
    T.splitGram *ᵥ v = (fun a : Fin 𝔰.ϱ ↦ v (eStar a)) ⊕ᵥ
      (T *ᵥ (fun b : 𝔰.MiddleIndex ↦ v (inr (inl b))) ⊕ᵥ fun a : Fin 𝔰.ϱ ↦ v (inl a)) := by
  simp [funext_iff, splitGram, fromBlocks_mulVec, comp_def]

/-- The matrix `linkMatrix γ` sends `t` to the pair of the middle blocks of `t` and of `γ⁻¹ t`. -/
@[simp ↓]
lemma linkMatrix_mulVec {γ : T.G} (t : 𝔰.BesselIndex → F) :
    linkMatrix γ *ᵥ t = (fun b : 𝔰.MiddleIndex ↦ t (inr (inl b))) ⊕ᵥ
      fun b : 𝔰.MiddleIndex ↦ (γ⁻¹.val.val *ᵥ t) (inr (inl b)) := by
  ext (b | b) <;> simp [mulVec_eq_sum, linkMatrix, Matrix.one_apply]

/-- A vector `t` is orthogonal to `A = ⟨e₁, …, e_ϱ⟩` and to `γ A` (so to the span `A + γ A` of the
columns of `isotropicFramePair γ`) iff the last `ϱ` coordinates, those at the `e*_a`, of both `t`
and `γ⁻¹ t` vanish. -/
@[simp ↓]
lemma orthogonal_isotropicFramePair_iff {γ : T.G} {t : 𝔰.BesselIndex → F} :
    t ∈ ((isotropicFramePair γ)ᴴ * T.splitGram).mulVecLin.ker ↔
      (∀ a : Fin 𝔰.ϱ, t (eStar a) = 0) ∧ ∀ a : Fin 𝔰.ϱ, (γ⁻¹.val.val *ᵥ t) (eStar a) = 0 := by
  -- The products of `t` with the `e_a`, then with the `γ e_a`.
  have h_rows : ((isotropicFramePair γ)ᴴ * T.splitGram) *ᵥ t =
      (fun a : Fin 𝔰.ϱ ↦ (T.splitGram *ᵥ t) (inl a)) ⊕ᵥ
        fun a : Fin 𝔰.ϱ ↦ ((γ.val.valᴴ * T.splitGram) *ᵥ t) (inl a) := by
    simp only [← mulVec_mulVec]
    ext (a | a) <;> simp [mulVec_apply_eq_sum, Matrix.one_apply, apply_ite star]
  -- As `γ` is unitary, `γᴴ` moves onto `t` as `γ⁻¹`; the form then picks the coordinates `eStar a`.
  rw [LinearMap.mem_ker, mulVecLin_apply, h_rows, ← U.form_mul_inv_eq γ, ← mulVec_mulVec]
  simp [-mulVec_mulVec, splitGram_mulVec, funext_iff]

/-! ### The big cell -/

end New

end StableCells

/-!
## The link as an isometry

The middle form is that of `X₀ ⊥ E z_N`, where `z_N` has the norm `-N`.

A vector `y` orthogonal to `A` and `γ A` gives two classes in `A^⊥ / A = X₀ ⊥ E z_N`, those of `y`
and of `γ⁻¹ y`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.OpenCellBound
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounds near a point of Ω and the open cell bound for a Bessel system

Write Ω = `New.Shape.openCell`, 𝗀(Z) = |det Z|² − |D_ϱ|² and ν(Z)² = 1 − |ξ|², where ξ is the last
diagonal entry of Z⁻¹. At and near a point `Z` of Ω (so `0 < 𝗀(Z)`) the matrix, its inverse, 𝗀 and ν
obey explicit size bounds. Such bounds on a ball supply the hypothesis of
`New.RealPlace.lintegral_gramSection_integral_le`. For a Bessel system, a family of kernels is then
shown to be an `L²` contraction at each `γ` in `New.Shape.G₁` whose frame Gram matrix lies in Ω,
provided that some `y` and `γ⁻¹ y` both lie in a frame box of large enough size.

## Main definitions and results

* `New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal`: if `M⁻¹ ≤ 𝗀(Z)` and the entries of `Z` are
  at most `M ^ 2`, a power of `M` bounds the matrix, its inverse and `1 / ν`.
* `New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`: on a small ball about such a `Z` the
  matrix stays in Ω with these bounds, and 𝗀 drops by at most a factor two.
* `New.BesselSystem.exists_isOpenCellBound`: the family of shifted kernels is a contraction from
  `L²(ν)` to `L²(m)`, with `m` a probability measure and `ν` of total mass at most `pairingBoundSq`
  (`New.BesselSystem.IsOpenCellBound`).

Notions from other files:
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|² for a (ϱ+1)×(ϱ+1) complex matrix Z
  (`New.Shape.FrameMatrix`), where D_l (`New.leadingMinor`) is the leading principal minor of order
  l.
* `New.Shape.openCell`: The set of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last
  diagonal entry ξ of absolute value less than 1; `New.RealPlace.oneSubNormSqInvCorner` is
  ν² = 1 − |ξ|².
* `New.RealPlace.gramSection`: For Z in Ω, an element γ_Z of G₁ whose frame Gram matrix
  (`New.realFrameGram`) is Z.
* `New.frameBox`: The set of y in G₁ such that every vector y⁻¹f_a of the moved frame
  (`New.frameVector`) has Euclidean norm at most a given bound.
* `New.besselLength`: For y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S
  (`New.Shape.Form.besselS`).
* `New.BesselSystem 𝔰 B f`: a Bessel function `besselFn .full` on G₁ with values in ℂ^I, its cut
  `besselFn .cut` and their bounds. The real `B ≥ 8 r` (r the rank of G₁) sets the scale of the
  bounds, the natural number `f` the rate of decay, and |I| / `deg` is the constant of Schur's
  bound.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

/-!
## Sizes at and near a point of Ω

Norms of matrices are `L²` operator norms.
-/

/-!
## The open cell bound for a Bessel system

Let `γ` in `New.Shape.G₁` have its frame Gram matrix in the open cell, and let `X` be a Bessel
system (`New.BesselSystem`). For shifts `t` in `besselFixer`, the products of the values of
`X.besselFn` at `γ t y` and at `t y` form a kernel, which is integrated against `φ y` over a compact
set. The mean of its squared norm over the shifts is at most `∫ ‖φ‖² dν` for a finite measure `ν` of
total mass at most `pairingBoundSq`. In this part the letter `Ω` in the code denotes a subset of
`besselU0`.
-/

section OpenCellBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Matrix.Norms.L2Operator _root_.ProbabilityTheory _root_.ENNReal _root_.Metric _root_.IdemSemiring _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate _root_.Fin _root_.Matrix.Fin

/-- The conclusion of the open cell bound at `γ` in `G₁` and scale `ρ`, for the uncut function
`W = X.besselFn .full` of a Bessel system `X`. The shifts `t x`, with `x` drawn from `m`, fix the
frame, and the kernels `W (γ t z) ⊗ conj (W (t z))` on the set `A` are bounded on average by the
measure `ν`. Its mass is at most `pairingBoundSq`, the number
`(ρ ^ (9 n) / 𝗀) ^ (10⁵ n⁴) |I|² / (X.deg · openCellConst · (𝗀 / 2) ^ (k - 1))` with
`𝗀 = gramDiscReal (realFrameGram γ)`, `n = ϱ + 1`, `k = |κ|` and `I = X.Index`. -/
structure New.BesselSystem.IsOpenCellBound {𝔰 : Shape} {B : ℝ} {f : ℕ} (X : BesselSystem 𝔰 B f)
    (γ : 𝔰.G₁) (ρ : ℝ) {T : Type*} [MeasurableSpace T] (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁)
    (m : Measure T) (t : T → 𝔰.G₁) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The shift is a measurable map. -/
  measurable : Measurable t
  /-- Every shift lies in the fixer of the frame. -/
  mem_besselFixer (x : T) : t x ∈ besselFixer
  /-- The shifts are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The mean over `m` of the squared Hilbert–Schmidt norm of
  `∫_A φ z • W (γ t z) ⊗ conj (W (t z))` is at most `∫ ‖φ‖ ^ 2 dν`, for bounded measurable `φ`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : 𝔰.G₁) ↦
      X.besselFn .full (γ * t x * z) i.1 * conj (X.besselFn .full (t x * z) i.2)
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The total mass of the bounding measure is at most `pairingBoundSq`. -/
  measureReal_univ_le : ν.real .univ ≤ pairingBoundSq γ X.deg ρ (card X.Index)
  /-- For almost every shift, `A` contains every `z` in `frameBox ρ` such that `γ t z` has
  `besselLength` at most `ρ`. -/
  ae_mem_of_besselLength_le :
    ∀ᵐ x : T ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ → z ∈ A

/-- A mean `L²` bound for the kernels `W (g x * z) ⊗ conj (W (t x * z))`, where
`W = X.besselFn .full` is the uncut function of a Bessel system `X`, `x` is drawn from `m` and `z`
ranges over `A`. The bounding measure `ν` has mass at most `C`, and `A` captures the points of
Bessel length at most `M`. -/
structure New.BesselSystem.IsKernelBound {𝔰 : Shape} {B : ℝ} {f : ℕ} (X : BesselSystem 𝔰 B f)
    {T : Type*} [MeasurableSpace T] (g t : T → 𝔰.G₁) (M C : ℝ) (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁)
    (m : Measure T) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The mean over `m` of the squared Hilbert–Schmidt norm of
  `∫_A φ z • W (g x * z) ⊗ conj (W (t x * z))` is at most `∫ ‖φ‖ ^ 2 dν`, for bounded measurable
  `φ`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : 𝔰.G₁) ↦
      X.besselFn .full (g x * z) i.1 * conj (X.besselFn .full (t x * z) i.2)
  /-- The parameters are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The total mass of the bounding measure is at most `C`. -/
  measureReal_univ_le : ν.real .univ ≤ C
  /-- For almost every `x`, `A` contains every `z` in `frameBox M` such that `g x * z` has
  `besselLength` at most `M`. -/
  ae_mem_of_besselLength_le :
    ∀ᵐ x : T ∂m, ∀ z ∈ frameBox M, besselLength (g x * z) ≤ M → z ∈ A

end OpenCellBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.OpenCellPairing
attribute [-instance] _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One pairing on the open cell, at all places together

Let `X` be a finite family of Bessel systems (`New.BesselSystem`), `W` the tensor product of their
Bessel functions and `W♭` that of their cuts. Let `φ` be a function of `z` of modulus at most `1`,
left invariant under the fixers of the frames and not necessarily a product over the places, such
that `φ (z) W♭ (γ z) ⊗ W♭ (z)^*` vanishes outside boxes. The integral of this product is bounded by
the root of the product of the local bounds `New.pairingBoundSq`, plus the integral of `‖φ‖` times
the norm of the difference between the uncut and cut kernels.

The operator bounds of `New.BesselSystem.exists_isOpenCellBound` multiply over the places, and one
shift that is no worse than the mean gives the bound for `W`.

Notions from other files:
* `BesselSystem`: two continuous functions on the group `G₁`, `besselFn .full` and its cut
  `besselFn .cut`, with values in `ℂ^I`, parameters `b` and `f`, and a degree `deg`.
* `frameBox ρ`: the `y` with `‖y⁻¹ f_a‖ ≤ ρ` for every vector `f_a` of the frame; `besselFixer` is
  the subgroup that fixes these vectors.
* `besselLength y`: the infimum of `‖s y‖ + 1` over `s` in the Bessel subgroup.
* `realFrameGram γ`: the matrix of products `h(f_a, γ f_b)` for the hermitian form `h`;
  `gramDiscReal Z` is `|det Z| ^ 2 - |D| ^ 2`, with `D` the leading minor one size smaller.
* `pairingBoundSq γ deg ρ d`: the square of the bound of the open cell at one place, a power of
  `ρ ^ (9 n) / 𝗀` times `d ^ 2 / (deg * openCellConst * (𝗀 / 2) ^ (k - 1))`, where
  `𝗀 = gramDiscReal (realFrameGram γ)`, `n = 𝔰.n` and `k = 𝔰.k`.

## Main definitions and results

* `New.BesselSystem.pairKernel`: the matrix of `W (y) ⊗ W (γ⁻¹ y)^*`. Its adjoint is the matrix of
  `W (γ⁻¹ y) ⊗ W (y)^*`, which is `New.BesselSystem.piKernel` at `γ⁻¹`.
* `New.BesselSystem.enorm_integral_pairKernel_cut_le`: compact support and the bound for the pairing
  of the cut functions.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate

namespace New.BesselSystem

variable {ι : Type} [Fintype ι] {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- The matrix of the operator `W (γ z) ⊗ W (z)^*`, as a vector with the Hilbert–Schmidt norm. Here
`W` is the tensor product, over a finite family `X` of Bessel systems, of the Bessel functions
(`σ = .full`) or of their cuts (`σ = .cut`). The adjoint of `piKernel X σ γ⁻¹ y` is
`pairKernel X σ γ y`. -/
noncomputable def piKernel (X : ι → BesselSystem 𝔰 b f) (σ : FullOrCut) (γ z : ι → 𝔰.G₁) :
    EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
  WithLp.toLp 2 fun i ↦ ∏ v : ι, (X v).besselFn σ (γ v * z v) (i.1 v) * conj
    ((X v).besselFn σ (z v) (i.2 v))

variable [DecidableEq ι]

/-- The matrix of the operator `W (y) ⊗ W (γ⁻¹ y)^*`, as a vector with the Hilbert–Schmidt norm.
Here `W` is the tensor product, over a finite family `X` of Bessel systems, of the Bessel functions
(`σ = .full`) or of their cuts (`σ = .cut`). It is the adjoint of `piKernel X σ γ⁻¹ y`, the matrix
of `W (γ⁻¹ y) ⊗ W (y)^*`. -/
noncomputable def pairKernel (X : ι → BesselSystem 𝔰 b f) (σ : FullOrCut) (γ y : ι → 𝔰.G₁) :
    EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
  WithLp.toLp 2 fun i ↦ ∏ v : ι, (X v).besselFn σ (y v) (i.1 v) * conj
    ((X v).besselFn σ ((γ v)⁻¹ * y v) (i.2 v))

/-- The passage to the adjoint (conjugate transpose) of a complex matrix indexed by `I × I`, a real
linear isometry for the Hilbert–Schmidt norm. -/
noncomputable def adjointIsometry (I : Type) [Fintype I] :
    EuclideanSpace ℂ (I × I) →ₗᵢ[ℝ] EuclideanSpace ℂ (I × I) where
  toFun x := WithLp.toLp 2 fun i ↦ conj (x i.swap)
  map_add' x x' := by ext; simp
  map_smul' r x := by ext; simp
  norm_map' x := by
    simpa [EuclideanSpace.norm_eq] using
      congrArg (√·) ((Equiv.prodComm I I).sum_comp fun i ↦ ‖x i‖ ^ 2)

end New.BesselSystem
end GRHReadable
end


