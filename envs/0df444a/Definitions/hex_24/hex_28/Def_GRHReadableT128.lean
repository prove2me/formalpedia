-- Prove2me | Definitions.hex_24.hex_28.Def_GRHReadableT128
-- name    : GRHReadableT128
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:39:07.386797+00:00
-- url     : https://prove2.me/theorems/24283418-0292-57c0-a8c1-14e978d1c3c8
-- title:
--   Definitions bundle GRHReadableT128 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 112 declarations of that development: 41 definitions, 3 inductive types or structures, 4 instances and 64 theorems. The definitions and types are `GRHReadable.New.Exchange.blockInlGL`, `GRHReadable.New.Exchange.matchOf`, `GRHReadable.New.Filling.adelicFrequency`, `GRHReadable.New.Filling.localFrequency`, `GRHReadable.New.Grading.leviPart`, `GRHReadable.New.Grading.unipotentChar`, `GRHReadable.New.IsArrow`, `GRHReadable.New.LevelPlaces.LevelForm.normSqAt`, `GRHReadable.New.Modulus.flipScalar`, `GRHReadable.New.Modulus.levelOfSubgroup`, `GRHReadable.New.Modulus.normNegOne`, `GRHReadable.New.Patching.BaseLevel`, `GRHReadable.New.Patching.BaseLevel.Eigensystem`, `GRHReadable.New.Patching.BaseLevel.FormEnd`, `GRHReadable.New.Patching.BaseLevel.diagOp`, `GRHReadable.New.Patching.BaseLevel.formsOfLevel`, `GRHReadable.New.Patching.BaseLevel.repOff`, `GRHReadable.New.Patching.EllAdicIntegers`, `GRHReadable.New.Patching.Isotypic`, `GRHReadable.New.Patching.TaylorWilesPlaces`, `GRHReadable.New.Patching.eigenformsAt`, `GRHReadable.New.Rows.FixesColsOff`, `GRHReadable.New.Rows.cartanProduct`, `GRHReadable.New.Rows.evalForm`, `GRHReadable.New.Rows.maxOpNorm`, `GRHReadable.New.Rows.mixedCartanLeftInv`, `GRHReadable.New.Rows.rowStabilizer`, `GRHReadable.New.Rows.traceChar`, `GRHReadable.New.Seesaw.IsSplitSquarefree`, `GRHReadable.New.Seesaw.arrowProduct`, `GRHReadable.New.Seesaw.flipSum`, `GRHReadable.New.Seesaw.gluedGram`, `GRHReadable.New.Seesaw.integralAway`, `GRHReadable.New.Seesaw.stringFrame`, `GRHReadable.New.Seesaw.stringSign`, `GRHReadable.New.Space.kernelTerm`, `GRHReadable.New.Space.orbitalIntegrand`, `GRHReadable.New.Space.tripleKernel`, `GRHReadable.New.cuspConst`, `GRHReadable.New.flipCoords` and 4 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Cuspidality`, `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.AutomorphicForms.UnipotentRadical`, `Lib.Adelic.TraceFormula.Convergence`, `Lib.Adelic.TraceFormula.OrbitalUnfolding`, `Lib.ClassField.HeckeCharacter.TameModulus`, `Lib.DiscreteSeries.Rigidity.KernelFixes`, `Lib.DiscreteSeries.Theta.LocalCorrespondence`, `Lib.GLn.Dual`, `Lib.GaloisRep.Main.AllRanks`, `Lib.GaloisRep.TaylorWiles`, `Lib.Weil.DualPair.Flip`, `Lib.Weil.DualPair.GaloisLaw`, `Lib.Weil.DualPair.HolomorphicData`, `Lib.Weil.DualPair.KernelLaws`, `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.DualPair.TwoEdges`, `Lib.Weil.Lift`, `Lib.Weil.Periods.ConstantTerm`, `Lib.Weil.Periods.Equivariant`, `New.Determinant.Chain.SquareLaw`, `New.OneLift.ComparisonOperator.OneExchange`, `New.Spanning.MainTerm.SiegelTopBound`, `New.UpperBound.Seesaw.AdmissibleCombinations`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110` and `GRHReadableT111` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT145`, `GRHReadableT146`, `GRHReadableT148`, `GRHReadableT149`, `GRHReadableT150`, `GRHReadableT151`, `GRHReadableT153`, `GRHReadableT154`, `GRHReadableT156` and `GRHReadableT157`; the proofs of `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`, `GRHReadable.New.Filling.IsFillingData.norm_floorForm_div_massRatio_le`, `GRHReadable.New.Filling.linkSecondMoment_isOpenElement_le`, `GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le` and `GRHReadable.New.Selmer.exists_isKummerMap_notMem_span`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_0c.hex_18.Def_GRHReadableT111

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Rigidity.KernelFixes
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The idempotent e_λ, the operator π(e_λ), and rigidity of highest vectors of type Λ

The file studies the function `e_λ = New.HCParam.dsKernel l = deg_λ · conj c_λ` on `U(diag ε)`,
where `l = 2λ`, and the operator `π(f) = New.integratedRep π f = ∫ f(g) π(g) dg`. In the main
results `λ` has gap `500 n³ + A` (`New.HCParam.HasLargeGap`), `π` has growth `‖g‖ ^ A` and an
invariant positive definite sesquilinear form `B` on `X` (`New.IsUnitaryRep`), and the `gl n`-module
`ρ` on a complex space `M` is its derivative along a linear map `ι : M → X` (`New.IsDerivedAction`).

* `New.coeff_eq_dsCoeff_of_isKHighest` (rigidity): a `K`-highest vector `x` of weight
  `Λ = New.HCParam.lowestKType l` with Casimir value at least
  `κ_λ = New.HCParam.casimirValue l = |λ|² − |ρ|²` (ρ here the half-sum of positive roots) has the
  matrix coefficient `B x (π g x) = B x x c_λ(g)`.
* `New.integratedRep_fix_of_isKHighest`: if `‖g‖ ^ A f` is integrable and `f * e_λ = e_λ`, then
  `π(f)` fixes such a vector.
* `New.exists_integration_by_parts`, `New.integratedRep_dsKernel_casimir`: integration by parts, and
  `π(e_λ) Ω = κ_λ π(e_λ)`.
* `New.re_integratedRep_dsKernel_pos`, `New.integratedRep_eq_zero_of_notMem_rootCone`: a condition
  under which `π(e_λ)` does not kill a vector, and one under which it does.
* `New.HCParam.HasLargeGap.isIdempotentKernel_dsKernel`,
  `New.HCParam.HasLargeGap.exists_bump_conv_dsKernel`: `e_λ` is a minimal idempotent, reproduced by
  a bump function.

`ρ.casimirK 1` is the Casimir operator `Ω = ∑ E_ab E_ba` of all of `gl n` (all signs equal).

Notions from other files:
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.
* `New.HCParam.dsCoeff`, `New.HCParam.DsModule`: The function c_λ, and the module U(𝔤)c_λ it
  generates under right derivatives (action `New.HCParam.dsAction`, generator
  `New.HCParam.dsGenerator`).
* `New.weightMinors`, `New.HCParam.kTypeNormSq`: The coefficient m_ν of a highest vector of weight ν
  (a product of principal minors), and ∫_K |m_ν|².
* `New.HCParam.rootCone`: The cone of the positive roots for the order given by l.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.Theta.LocalCorrespondence` and `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for
sources.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.GRHReadable.New.GlModule _root_.Submodule _root_.WithLp _root_.GRHReadable.New.HCParam

-- `n` indexes the signs `ε`, `π` is a representation of `U(diag ε)` on `X`, and `f` is a function
-- on `U(diag ε)`
variable {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {A : ℕ} {X : Type*} {l : HCParam (n := n) ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)

/-! ### The operator `π(f)` -/

variable {π f} [Nonempty n]
  {M Y W : Type*} [AddCommGroup M] [Module ℂ M]
  {B : X →L⋆[ℂ] X →L[ℂ] ℂ} {ι : M →ₗ[ℂ] X} {v : M} {c : ℝ} {ρ : GlModule n M}
  (hu : IsUnitaryRep A π B) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (hf : Integrable fun g : USign ε ↦ f g * ‖g.val.val‖ ^ A)

attribute [local fun_prop] IsUnitaryRep.continuous

variable [CompleteSpace X]

/-! ### The kernel `e_λ`, its bump function, and the operator `π(e_λ)` -/

/-- Let `λ = l / 2` have gap `500 n³ + A`, let `π` be a representation of `U(diag ε)` with invariant
positive form `B` and growth exponent `A` (`New.IsUnitaryRep`), and let `ρ` be its derivative along
`ι`. Let `v` be `K`-highest of weight `Λ = New.HCParam.lowestKType l` and `x = ι v`. If
`B x (π z x) > 0` for every positive definite `z` in `U(diag ε)`, then `Re B x (π(e_λ) x) > 0`,
where `e_λ = New.HCParam.dsKernel l` is the function `g ↦ deg_λ · conj(c_λ(g))` and
`π(e_λ) x = ∫ e_λ(g) π(g) x dg`. -/
theorem re_integratedRep_dsKernel_pos (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B)
    (hd : IsDerivedAction π ι ρ) (hv : l.IsKHighest ρ l.lowestKType v)
    (h_pos : ∀ z : USign ε, z.val.val.PosDef → 0 < B (ι v) (π z (ι v))) :
    0 < (B (ι v) (integratedRep π l.dsKernel (ι v))).re := by
  -- Average the integrand over `g ↦ k₁⁻¹ g k₂`, `k₁, k₂ ∈ K`. At `g = κ z` the average is, by
  -- `dsCoeff_polar`, `h_left` and `h_right`, a mean over `K` of positive numbers.
  set Λ : HCParam ε := l.lowestKType
  set x : X := ι v
  -- Averaging over `K` against `conj (weightMinors Λ)` in the second argument of `B`, or against
  -- `weightMinors Λ` in the first, multiplies `x` by `Λ.kTypeNormSq`.
  have h_right (w : X) (g : USign ε) :
      ∫ k : maxCompactU ε, weightMinors Λ k.val.val.valᴴ * B w (π (g * k) x) ∂haarK ε =
        Λ.kTypeNormSq * B w (π g x) := by
    simpa [rep_apply_apply, -map_mul, conj_weightMinors] using
      hv.integral_conj_weightMinors_mul hu hd hg.isKDominant_lowestKType (B w ∘L π g)
  have h_left (w : X) :
      ∫ k : maxCompactU ε, weightMinors Λ k * B x (π k.val⁻¹ w) ∂haarK ε =
        Λ.kTypeNormSq * B x w := by
    simpa [← integral_conj, hu.conj_symm, hu.form_apply_eq_form_inv_apply _ w, -map_mul,
      RingHom.map_mul, conj_weightMinors] using congrArg conj (h_right w 1)
  let μ : Measure (maxCompactU ε × maxCompactU ε) := (haarK ε).prod (haarK ε)
  let Φ (g : USign ε) : ℂ := B x (l.dsKernel g • π g x)
  have kernel_int : Integrable fun g : USign ε ↦ l.dsKernel g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ A :=
    hg.integrable_dsKernel_mul_norm_pow A A.le_succ
  have Φ_int : Integrable Φ := (B x).integrable_comp (integrable_smul_rep hu kernel_int x)
  have h_invariant (k : maxCompactU ε × maxCompactU ε) :
      Measure.map (fun g : USign ε ↦ ↑k.1⁻¹ * (g * k.2)) volume = volume :=
    ((measurePreserving_mul_right _ k.2.val).mul_left _ (k.1⁻¹).val).map_eq
  -- The average of `Φ` over `K × K` is integrable, with the same integral as `Φ`.
  obtain ⟨avg_int, avg_eq⟩ := integral_skew_product h_invariant (Φ_int.comp_snd μ)
  have h_avg : B x (integratedRep π l.dsKernel x) =
      ∫ g : USign ε, ∫ k, Φ (↑k.1⁻¹ * (g * k.2)) ∂μ := by
    rw [avg_eq]
    simp [Φ, map_integratedRep hu kernel_int]
  refine (re_integral_pos avg_int fun g ↦ ?_).trans_eq (congrArg re h_avg.symm)
  change 0 < (∫ k, Φ (↑k.1⁻¹ * (g * k.2)) ∂μ).re
  obtain ⟨κ, z, hz, rfl, -⟩ := exists_polar g
  have conj_pos (u : USign ε) : (u.val.valᴴ * z.val.val * u.val.val).PosDef :=
    hz.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2 u.val.isUnit)
  -- `dsCoeff_polar` writes `Φ (k₁⁻¹ κ z k₂)` as the mean over `u ∈ K` of `Ψ (k₁, k₂) u`.
  let Ψ (k : maxCompactU ε × maxCompactU ε) (u : maxCompactU ε) : ℂ :=
    l.formalDegree * (weightMinors Λ (u.val.val.valᴴ * κ.val.val.valᴴ * k.1) *
      weightMinors Λ (k.2.val.val.valᴴ * u) /
        weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u) / Λ.kTypeNormSq) *
      B x (π (k.1⁻¹ * κ * z * k.2) x)
  have h_polar (k : maxCompactU ε × maxCompactU ε) :
      ∫ u, Ψ k u ∂haarK ε = Φ (↑k.1⁻¹ * (κ * z * k.2)) := by
    have h_coeff : conj (l.dsCoeff ↑(↑k.1⁻¹ * (κ * z * k.2) : USign ε)) =
        (∫ u : maxCompactU ε, weightMinors Λ (u.val.val.valᴴ * κ.val.val.valᴴ * k.1) *
          weightMinors Λ (k.2.val.val.valᴴ * u) /
            weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u) ∂haarK ε) / Λ.kTypeNormSq := by
      simpa [mul_assoc, maxCompactU.coe_inv, conj_weightMinors, ← integral_conj, hz.1.eq,
        RingHom.map_mul] using congrArg conj (dsCoeff_polar hg (k.1⁻¹ * κ) k.2⁻¹ hz)
    simp only [Φ, Ψ, dsKernel, h_coeff, map_smul, smul_eq_mul]
    simp only [integral_mul_const, integral_const_mul, integral_div, mul_assoc]
  have Ψ_int : Integrable Ψ.uncurry (μ.prod (haarK ε)) :=
    integrable_of_compactSpace (by fun_prop (disch :=
      simp [conj_pos, GeneralLinearGroup.det_ne_zero, weightMinors_pos, ne_of_gt]))
  -- For fixed `u`, substitute `(κ u k₁, u k₂)` for `(k₁, k₂)` and use `h_left`, `h_right`.
  have h_inner (u : maxCompactU ε) :
      ∫ k, Ψ k u ∂μ = Λ.kTypeNormSq * l.formalDegree *
        (weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u))⁻¹ *
          B x (π (u⁻¹ * z * u) x) := by
    let c : ℂ := l.formalDegree / weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u) /
      Λ.kTypeNormSq
    have h_subst (k₁ k₂ : maxCompactU ε) : Ψ ((κ * u, u) * (k₁, k₂)) u = c *
        (weightMinors Λ k₂.val.val.valᴴ *
          (weightMinors Λ k₁ * B x (π k₁.val⁻¹ (π (u⁻¹ * z * u * k₂) x)))) := by
      simp [Ψ, c, rep_apply_apply, -map_mul, ← maxCompactU.coe_inv, mul_assoc, div_eq_inv_mul,
        Matrix.mul_inv_rev]
      ring
    rw [← integral_mul_left_eq_self _ (κ * u, u), integral_prod_symm _
      (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))]
    simp only [h_subst, integral_const_mul, h_left, mul_left_comm _ (ofReal Λ.kTypeNormSq), h_right]
    simp [c, field]
  -- Each factor on the right of `h_inner` is positive, `u⁻¹ z u` being positive definite.
  have h_inner_pos (u : maxCompactU ε) : 0 < ∫ k, Ψ k u ∂μ := by
    simp [h_inner, h_pos, conj_pos, -map_mul, maxCompactU.coe_inv, weightMinors_pos]
  simp_rw [← h_polar, integral_integral_swap Ψ_int]
  exact re_integral_pos Ψ_int.integral_prod_right fun u ↦ (pos_iff.1 (h_inner_pos u)).1

/-! ### Rigidity of highest vectors -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

section RealConvolution

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.CompactlySupported _root_.Asymptotics

namespace New

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ} {α : GInf E s → ℂ}

/-- Uniform continuity of averages. Let α be integrable on G_∞, K an open subgroup of G_f and ε > 0.
Let z be close enough to 1, with real part z_∞. If (a) F is measurable, bounded and right
K-invariant and (b) |F(gx)| ≤ C for all real x with α(z_∞⁻¹x) ≠ α(x), then
|R(α)F(gz) − R(α)F(g)| ≤ ε|C|. The neighbourhood of 1 does not depend on F, C or g. -/
lemma eventually_norm_realConv_sub_le (K : OpenSubgroup (Gf E n)) (hα : Integrable α) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ z : G E s in nhds 1, ∀ {F : G E s → ℂ} (C : ℝ), IsBoundedMeasurable F → HasLevel F K →
      ∀ g : G E s,
      (∀ x : GInf E s, α (z.1⁻¹ * x) ≠ α x → ‖F (g * (x, 1))‖ ≤ C) →
      ‖realConv α F (g * z) - realConv α F g‖ ≤ ε * ‖C‖ := by
  -- Near 1 the finite part a of z lies in K and drops out, and the real part u moves α by less
  -- than ε in L¹.
  have h_L1 : ∀ᶠ u : GInf E s in nhds 1, ∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖ < ε :=
    (tendsto_integral_norm_translate_sub hα).eventually_lt_const hε
  filter_upwards [continuousAt_snd K.mem_nhds_one, continuousAt_fst h_L1]
    with ⟨u, a⟩ ha hu F C hF h_level g hC
  have h_split : g * (u, a) = g * (u, 1) * (1, a) := by simp [mul_assoc]
  calc ‖realConv α F (g * (u, a)) - realConv α F g‖
      = ‖realConv α F (g * (u, 1)) - realConv α F g‖ := by
        rw [h_split, hasLevel_realConv K h_level a ha]
    _ ≤ (∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) * ‖C‖ :=
        norm_realConv_mul_sub_le hF hα g u (norm_nonneg C) fun x hx ↦
          (hC x hx).trans C.le_norm_self
    _ ≤ ε * ‖C‖ := mul_le_mul_of_nonneg_right (le_of_lt hu) (norm_nonneg C)

/-- If F on G is measurable, bounded and right invariant under an open subgroup of G_f, and α is
integrable on G_∞, then R(α)F is continuous. -/
theorem continuous_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (h_level : HasLevel F K) (hα : Integrable α) : Continuous (realConv α F) := by
  obtain ⟨C, hC⟩ := hF.bounded
  -- At `g`, the difference `R(α)F(gz) - R(α)F(g)` is `o(C)` as `z → 1`.
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h_small : (fun z : G E s ↦ realConv α F (g * z) - realConv α F g) =o[nhds 1]
      fun _ : G E s ↦ C := by
    refine .of_bound fun ε hε ↦ ?_
    filter_upwards [eventually_norm_realConv_sub_le K hα hε] with z hz
    exact hz C hF h_level g fun x _ ↦ hC (g * (x, 1))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, ← map_mul_left_nhds_one g]
  exact Filter.tendsto_map' (h_small.tendsto_zero_of_tendsto tendsto_const_nhds)

/-- If F on G is measurable, bounded, left Γ-invariant and right invariant under an open
subgroup of G_f, and α is integrable on G_∞, then R(α)F is automorphic (continuous,
Γ-invariant, with a level) and bounded. -/
theorem Space.isAutomorphic_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (hF_rat : V.Γ.FixesLeft F) (hF_level : HasLevel F K) (hα : Integrable α) :
    V.IsAutomorphic (realConv α F) ∧ IsBoundedMeasurable (realConv α F) := by
  obtain ⟨C, hC⟩ := hF.bounded
  -- The bound is `C` times the L¹ norm of `α`; the invariances pass under the integral.
  have h_bound (g : G E s) : ‖realConv α F g‖ ≤ ∫ x, ‖α x‖ * C :=
    norm_integral_le_of_norm_le (hα.norm.mul_const C) (by simp [mul_le_mul, hC])
  have h_rat : V.Γ.FixesLeft (realConv α F) := fun γ hγ g ↦ by
    simp only [realConv, mul_assoc γ, hF_rat γ hγ]
  have h_cont : Continuous (realConv α F) := continuous_realConv K hF hF_level hα
  exact ⟨⟨h_cont, h_rat, K, hasLevel_realConv K hF_level⟩, .of_continuous ⟨_, h_bound⟩ h_cont⟩

/-- Let α be an idempotent kernel on G_∞ (`New.IsIdempotentKernel`: continuous, integrable,
α(g⁻¹) = conj(α(g)), α(1) ≠ 0, and ∫ α(z) α(x⁻¹z⁻¹y) dz = α(x⁻¹) α(y) / α(1)). Let K be an open
subgroup of G_f, and F on G bounded, measurable, left invariant under the subgroup `V.Γ` and right
invariant under K. Then R(α)F(g) = ∫_{G_∞} α(x) F(gx) dx is a form of type α (automorphic, bounded
and fixed by R(α)) fixed by right translation by K, that is an element of
`New.levelSpace (V.formRep α) K`. -/
theorem Space.exists_form_eq_realConv (K : OpenSubgroup (Gf E n)) (hF : IsBoundedMeasurable F)
    (hF_rat : V.Γ.FixesLeft F) (hF_level : HasLevel F K) (hα : IsIdempotentKernel α) :
    ∃ y : levelSpace (V.formRep α) K.toSubgroup, (y.val : G E s → ℂ) = realConv α F := by
  obtain ⟨h_aut, h_bdd⟩ := isAutomorphic_realConv K hF hF_rat hF_level hα.integrable
  -- R(α) fixes R(α)F because α * α = α.
  have h_fix : realConv α (realConv α F) = realConv α F := by
    simpa [Prod.mul_def, hα.convolution_self] using
      realConv_realConv hF hα.integrable hα.integrable 1
  exact ⟨⟨⟨realConv α F, h_aut, h_bdd.bounded, fun _ ↦ h_fix⟩,
    mem_levelSpace_formRep_iff.2 (hasLevel_realConv K hF_level)⟩, rfl⟩

end New

end RealConvolution

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.UnipotentRadical
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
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

section Cuspidal

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.GRHReadable.Set _root_.Set _root_.Matrix.Norms.L2Operator _root_.Metric _root_.NumberField

namespace New

section Radical

variable {E n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {a : Matrix n n (𝔸 E)}

/-- A point `g` lies in the radical of `a` if and only if it fixes `a` and `uᴴ J g v = uᴴ J v` for
all `v`, `u` orthogonal to `a`, where `J` is the standard form. -/
theorem mem_unipotentRadical_iff {g : G E s} :
    g ∈ unipotentRadical s a ↔ g.adeleMatrix * a = a ∧
      ∀ v u : Matrix n n (𝔸 E), aᴴ * (stdForm E s * v) = 0 → aᴴ * (stdForm E s * u) = 0 →
        uᴴ * (stdForm E s * (g.adeleMatrix * v)) = uᴴ * (stdForm E s * v) :=
  mk_one_mem_dilationGroup_iff (x := g.toUnitary)

/-- The radical is closed in the adelic unitary group. -/
instance isClosed_unipotentRadical (a : Matrix n n (𝔸 E)) :
    IsClosed (unipotentRadical s a : Set (G E s)) := by
  -- It is an intersection of solution sets of equations between continuous functions.
  rw [← SetLike.setOfPred_mem_eq (unipotentRadical s a)]
  simp only [mem_unipotentRadical_iff, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_const).inter <| isClosed_iInter fun v ↦
    isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const

/-- If at every infinite place `w` the component `r w` of a real point `r` is a dilation by the
factor `1` along the component of `a`, then `(r, 1)` lies in the adelic radical of `a`. -/
theorem mk_one_mem_unipotentRadical {r : GInf E s}
    (hr : ∀ w : InfinitePlace E, (r w, 1) ∈ dilationGroup (m := n) (a.map (evalInf w))) :
    ((r, 1) : G E s) ∈ unipotentRadical s a := by
  -- Both equations are trivial at the finite places and are those of `hr` at the infinite ones.
  have h_inf (w : InfinitePlace E) (v : Matrix n n (𝔸 E)) :
      (G.adeleMatrix ((r, 1) : G E s) * v).map (evalInf w) = (r w : Matrix n n ℂ) * v.map
        (evalInf w) :=
    Matrix.map_mul
  have h_fin (v : Matrix n n (𝔸 E)) :
      (G.adeleMatrix ((r, 1) : G E s) * v).map (RingHom.snd _ (𝔸f E)) = v.map
        (RingHom.snd _ (𝔸f E)) :=
    Matrix.map_mul.trans (one_mul _)
  choose h_fixes h_trivial using fun w ↦ mk_one_mem_dilationGroup_iff.1 (hr w)
  refine mem_unipotentRadical_iff.2 ⟨matrix_ext_𝔸 (fun w ↦ ?_) (h_fin a),
    fun v u hv hu ↦ matrix_ext_𝔸 (fun w ↦ ?_) ?_⟩
  · rw [h_inf, h_fixes]
  · rw [← conjTranspose_map_evalInf_mul_signMatrix_mul,
    ← conjTranspose_map_evalInf_mul_signMatrix_mul, h_inf]
    exact h_trivial w _ _ (by simp [conjTranspose_map_evalInf_mul_signMatrix_mul, hv])
      (by simp [conjTranspose_map_evalInf_mul_signMatrix_mul, hu])
  · rw [Matrix.map_mul, Matrix.map_mul, h_fin, ← Matrix.map_mul, ← Matrix.map_mul]

end Radical

/-- For E a CM field, let `GInf E s` be the product of the unitary groups U(diag s) over the
infinite places, and `A` a family of non-zero matrices with (A w)ᴴ diag(s) A w = 0. A cusp kernel
`e` of order `B` is a minimal idempotent with ‖x‖^(B+1)e(x) integrable, ‖x‖^B e(x) bounded and α ∗
e = e for some compactly supported continuous α. It annihilates every bounded continuous `Ψ` that is
left invariant under each `r` whose components `r w` fix the columns of `A w` and satisfy vᴴ diag(s)
(r w) u = vᴴ diag(s) u for v, u orthogonal to them: `∫ e(x) Ψ(y x) dx = 0` for all `y`.

A case of Harish-Chandra's theorem that the K-finite coefficients of a discrete series have
vanishing constant terms. -/
theorem IsCuspKernel.integral_mul_eq_zero {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] {B : ℕ} {e : GInf E s → ℂ} (he : IsCuspKernel B e)
    {A : InfinitePlace E → Matrix n n ℂ}
    (hA_iso : ∀ w : InfinitePlace E, (A w)ᴴ * (signMatrix s * A w) = 0)
    (hA_ne : ∀ w : InfinitePlace E, A w ≠ 0) (Ψ : BoundedContinuousFunction (GInf E s) ℂ)
    (hΨ : ∀ r : GInf E s, (∀ w : InfinitePlace E, (r w, 1) ∈ dilationGroup (m := n) (A w)) →
      ∀ x : GInf E s, Ψ (r * x) = Ψ x)
    (y : GInf E s) : ∫ x : GInf E s, e x * Ψ (y * x) = 0 := by
  -- `P`: the pairs (r, c) such that r dilates `A` by c at every place. Under such an r the
  -- height `H`, read at one place, drops by log ‖c‖.
  let P : Subgroup (GInf E s × ℂˣ) :=
    ⨅ w : InfinitePlace E, (dilationGroup (A w)).comap (.prodMap (Pi.evalMonoidHom _ w) (.id _))
  have mem_P {r : GInf E s} {c : ℂˣ} : (r, c) ∈ P ↔ ∀ w, (r w, c) ∈ dilationGroup (A w) := mem_iInf
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  let H (x : GInf E s) : ℝ := log ‖(((x w₀)⁻¹ : USign s) : Matrix n n ℂ) * A w₀‖
  let size (x : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(x w : Matrix n n ℂ)‖
  have H_cont : Continuous H := .log (by fun_prop) fun x ↦
    norm_ne_zero_iff.2 (coe_uSign_mul_ne_zero (hA_ne w₀) (x w₀)⁻¹)
  have H_lip (x z : GInf E s) : |H (x * z) - H x| ≤ size z ^ (B + 1) :=
    calc |H (x * z) - H x| ≤ ‖(z w₀ : Matrix n n ℂ)‖ := abs_log_norm_inv_mul_sub_le (hA_ne w₀) _ _
      _ ≤ size z := (le_prod_opNorm z).2 w₀
      _ ≤ size z ^ (B + 1) := le_self_pow₀ (le_prod_opNorm z).1 B.succ_ne_zero
  refine DiscreteSeries.integral_idempotentKernel_mul_eq_zero H (fun x ↦ size x ^ (B + 1)) P
    he.toIsIdempotentKernel he.integrable_moment H_cont H_lip (fun ⟨r, c⟩ hr x ↦ ?_)
    (fun W hW ↦ ?_) Ψ (fun r hr ↦ hΨ r (mem_P.1 hr)) y
  · exact log_norm_inv_mul_of_mem_dilationGroup (hA_ne w₀) (mem_P.1 hr w₀) (x w₀)
  · -- Dilations by 1 + δ exist in every conjugate of the ball of radius δ, place by place.
    obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1 hW
    have h_norm : 1 < ‖(1 + δ : ℂ)‖ := (Complex.re_le_norm _).trans_lt' (by simpa)
    let c : ℂˣ := .mk0 (1 + δ) (mod_cast by positivity)
    refine ⟨c, (log_pos h_norm).ne', fun x ↦ ?_⟩
    have h_place (w : InfinitePlace E) : ∃ z : USign s,
        dist (z : Matrix n n ℂ) 1 ≤ δ ∧ (x w * z * (x w)⁻¹, c) ∈ dilationGroup (A w) :=
      DiscreteSeries.exists_conj_mem_dilationGroup (hA_iso w) (x w) hδ
    choose z z_near z_dil using h_place
    exact ⟨z, hδW (dist_pi_le_iff'.2 z_near), mem_P.2 z_dil⟩

namespace Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  (W : Space E n s) {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ} {a : Matrix n n (𝔸 E)} {g : G E s}
  {C : ℝ}

/-- The mean along a unipotent radical vanishes. Let `N` be the radical of an isotropic adelic
matrix `a` that vanishes at no infinite place, let `Γ` be the group of rational points of `W`, and
let `Γ ∩ N` have finite covolume in `N`. If the bounded continuous function `F` is fixed by right
convolution with a cusp kernel `e` and `F (g ·)` is left invariant under `Γ ∩ N`, the integral of
`F (g v y)` over `v ∈ (Γ ∩ N) \ N` is zero for every real `y`. Integrals over the quotient are taken
against `Subgroup.quotMeasure`, the Haar measure of `N` weighted by a cutoff for `Γ ∩ N`. -/
theorem integral_unipotentRadical_eq_zero (he : IsCuspKernel B e)
    (ha_iso : aᴴ * (stdForm E s * a) = 0) (ha_ne : ∀ w : InfinitePlace E, a.map (evalInf w) ≠ 0)
    (h_fin : IsFiniteMeasure ((W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar))
    (h_cont : Continuous F) (hC : ∀ x : G E s, ‖F x‖ ≤ C) (h_fix : realConv e F = F)
    (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft fun x : G E s ↦ F (g * x)) (y : GInf E s) :
    ∫ v : unipotentRadical s a, F (g * ((v : G E s) * (y, 1)))
      ∂(W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar = 0 := by
  -- The mean Ψ(x) of F(g v x) is fixed by convolution with e, since F is, and killed by it, being
  -- invariant under the real radical.
  set N : Subgroup (G E s) := unipotentRadical s a
  let ν : Measure N := (W.Γ.subgroupOf N).quotMeasure .haar
  have h_unimodular : (Measure.haar : Measure N).IsMulRightInvariant :=
    isMulRightInvariant_of_finite_covolume h_fin
  have mean_cont : Continuous fun x : GInf E s ↦ ∫ v : N, F (g * ((v : G E s) * (x, 1))) ∂ν :=
    continuous_of_dominated (by fun_prop) (fun _ ↦ .of_forall fun _ ↦ hC _) (integrable_const C)
      (.of_forall (by fun_prop))
  let Ψ : BoundedContinuousFunction (GInf E s) ℂ := .ofNormedAddCommGroup _ mean_cont
    (C * ν.real univ) fun x ↦ norm_integral_le_of_norm_le_const (.of_forall fun _ ↦ hC _)
  have hΨ (x : GInf E s) : Ψ x = ∫ v : N, F (g * ((v : G E s) * (x, 1))) ∂ν := rfl
  have h_assoc (v : G E s) (x z : GInf E s) : v * (x, 1) * (z, 1) = v * (x * z, 1) := by
    rw [mul_assoc, Prod.mk_mul_mk x, one_mul]
  -- F is fixed by convolution with e; exchange the two integrals.
  have Ψ_fix : Ψ y = ∫ x : GInf E s, e x * Ψ (y * x) :=
    calc Ψ y = ∫ v : N, 1 * realConv e F (g * ((v : G E s) * (y, 1))) ∂ν := by simp [hΨ, h_fix]
      _ = ∫ x : GInf E s, e x * ∫ v : N, 1 * F (g * ((v : G E s) * (y, 1)) * (x, 1)) ∂ν :=
          integral_mul_realConv (.of_continuous ⟨C, hC⟩ h_cont) he.integrable (integrable_const 1) _
      _ = ∫ x : GInf E s, e x * Ψ (y * x) := by simp only [hΨ, one_mul, mul_assoc g, h_assoc]
  rw [← hΨ, Ψ_fix]
  refine he.integral_mul_eq_zero (fun w ↦ ?_) ha_ne Ψ (fun r hr x ↦ ?_) y
  · simp [conjTranspose_map_evalInf_mul_signMatrix_mul, ha_iso]
  · -- (r, 1) lies in `N`, and ν is right invariant on functions invariant under the lattice.
    let u : N := ⟨(r, 1), mk_one_mem_unipotentRadical hr⟩
    have h_lattice (γ : W.Γ.subgroupOf N) (v : N) :
        F (g * (((γ • v : N) : G E s) * (x, 1))) = F (g * ((v : G E s) * (x, 1))) := by
      obtain ⟨⟨γ, hγN⟩, hγΓ⟩ := γ
      simpa [Subgroup.smul_def, mul_assoc] using h_inv γ ⟨hγΓ, hγN⟩ ((v : G E s) * (x, 1))
    calc Ψ (r * x) = ∫ v : N, F (g * (((v * u : N) : G E s) * (x, 1))) ∂ν := by
          simp only [hΨ, u, Subgroup.coe_mul, h_assoc]
      _ = Ψ x := (identDistrib_orbitMeasure_mul_right u
          (F := fun v : N ↦ F (g * ((v : G E s) * (x, 1)))) h_lattice (by fun_prop)).integral_eq

omit [Nonempty n] in
/-- Let `Γ` be the group of rational points of `W`. If the radical `N` of `a` lies in `(Γ ∩ N) K`
with `K` compact, then `Γ ∩ N` has finite covolume in `N`. -/
theorem isFiniteMeasure_quotMeasure_of_isCompact {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K) :
    IsFiniteMeasure ((W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar) := by
  refine isFiniteMeasure_quotMeasure_of_cocompact (G := unipotentRadical s a) .haar
    ⟨Subtype.val ⁻¹' K, hK.preimage_val, fun u ↦ ?_⟩
  obtain ⟨γ, ⟨hγΓ, hγN⟩, hγu⟩ := h_cover u u.property
  exact ⟨⟨γ, hγN⟩, hγΓ, hγu⟩

omit [Nonempty n] in
/-- Let `Γ` be the group of rational points of `W`, and let the radical `N` of `a` lie in
`(Γ ∩ N) K` with `K` compact. If a continuous function `f`, left invariant under `Γ ∩ N`, has
integral zero over `(Γ ∩ N) \ N` and stays within `D` of a number `c` on `K`, then `‖c‖ ≤ D`. -/
theorem norm_le_of_integral_eq_zero {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K)
    {f : G E s → ℂ} (h_cont : Continuous f) (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft f)
    (h_zero : ∫ v : unipotentRadical s a, f v
      ∂(W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar = 0)
    {c : ℂ} {D : ℝ} (hD : ∀ x ∈ K, dist (f x) c ≤ D) : ‖c‖ ≤ D := by
  -- All values of `f` on `N` are within `D` of `c`, and their mean is zero.
  set ν : Measure (unipotentRadical s a) :=
    (W.Γ.subgroupOf (unipotentRadical s a)).quotMeasure .haar
  have h_fin : IsFiniteMeasure ν := W.isFiniteMeasure_quotMeasure_of_isCompact hK h_cover
  have h_near (v : unipotentRadical s a) : f v ∈ closedBall c D := by
    obtain ⟨γ, hγ, hγv⟩ := h_cover v v.property
    simpa only [mem_closedBall, h_inv γ hγ v] using hD _ hγv
  have h_mean : ⨍ v : unipotentRadical s a, f v ∂ν ∈ closedBall c D :=
    (convex_closedBall c D).average_mem isClosed_closedBall (.of_forall h_near) <|
      .of_bound (by fun_prop) (‖c‖ + D) (.of_forall fun v ↦ norm_le_of_mem_closedBall (h_near v))
  simpa [average_eq, h_zero] using h_mean

/-- A bound by the oscillation. Let `a` be isotropic and vanish at no infinite place, and let its
radical `N` lie in `(Γ ∩ N) K`, with `Γ` the rational points of `W` and `K` compact. Let `F` be
bounded, continuous and fixed by right convolution with a cusp kernel `e`, with `F (g ·)` left
invariant under `Γ ∩ N`. If `F (g x y)` is within `D` of `F (g y)` for all `x ∈ K`, with `y` real,
then `‖F (g y)‖ ≤ D`. -/
theorem norm_le_of_dist_le (he : IsCuspKernel B e) (ha_iso : aᴴ * (stdForm E s * a) = 0)
    (ha_ne : ∀ w : InfinitePlace E, a.map (evalInf w) ≠ 0) {K : Set (G E s)} (hK : IsCompact K)
    (h_cover : ∀ u ∈ unipotentRadical s a, ∃ γ ∈ W.Γ ⊓ unipotentRadical s a, γ * u ∈ K)
    (h_cont : Continuous F) (hC : ∀ x : G E s, ‖F x‖ ≤ C) (h_fix : realConv e F = F)
    (h_inv : (W.Γ ⊓ unipotentRadical s a).FixesLeft fun x : G E s ↦ F (g * x)) (y : GInf E s)
    {D : ℝ} (hD : ∀ x ∈ K, dist (F (g * (x * (y, 1)))) (F (g * (y, 1))) ≤ D) :
    ‖F (g * (y, 1))‖ ≤ D := by
  refine W.norm_le_of_integral_eq_zero hK h_cover (f := fun x ↦ F (g * (x * (y, 1))))
    (by fun_prop) (fun γ hγ x ↦ by simpa only [mul_assoc] using h_inv γ hγ (x * (y, 1))) ?_ hD
  exact W.integral_unipotentRadical_eq_zero he ha_iso ha_ne
    (W.isFiniteMeasure_quotMeasure_of_isCompact hK h_cover) h_cont hC h_fix h_inv y

end Space

end New

end Cuspidal

/-!
## Unipotent radical elements and bounded adelic matrices

Algebra for the reduction step, which moves an adelic point of a unipotent radical close to `1` by a
rational element. The algebra is done for square matrices over a commutative ring `R` with
involution and a hermitian unit `J`.

* `New.Reduction.IsIntBounded`: adelic matrices that are integral at the finite places and of
  operator norm at most `r` at the infinite ones, with the behaviour of the bound under `star`,
  multiples, products and differences.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Cuspidality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

open _root_.GRHReadable.New.Reduction (radicalElem )

/-- The constant `κ = 8 f n · rd + 48 n⁶ f² N + 1` in the bound
`New.Space.IsForm.norm_le_of_firstMinimum_lt`, where `f` is the number of infinite places, `rd` the
root discriminant of `E`, and `N` a natural number (in the bound, a nonzero natural number in the
different of `E`). -/
noncomputable def cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) : ℝ :=
  8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E +
    (48 * Fintype.card n ^ 6 * Core.numInfPlaces E ^ 2 * N + 1)

lemma one_le_cuspConst (E n : Type) [Field E] [CMType E] [Fintype n] (N : ℕ) :
    1 ≤ cuspConst E n N := by
  rw [cuspConst, rootDiscr, ← add_assoc]
  bound

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

namespace Space

variable {W : Space E n s} {X Y : Matrix n n E}

/-- Moving the point of `V` by `g` conjugates the embedding of the rational points by `g`. -/
lemma ratEmbed_move (V : Space E n s) (g : G E s) (γ : U V.J) :
    (V.move g).ratEmbed γ = g⁻¹ * V.ratEmbed γ * g := by
  apply ext_adeleMatrix
  rw [adeleMatrix_mul, adeleMatrix_mul, V.adeleMatrix_ratEmbed γ, (V.move g).adeleMatrix_ratEmbed γ]
  simp [move, mul_assoc, adeleMatrix]

end Space

/-- Pairing from both ends: if the square of a product of `k` real numbers is below `c ^ k` with
`0 ≤ c`, then at some pair of opposite indices `i`, `i.rev` with `m i ≤ m i.rev`, the two
numbers have a product below `c`. -/
lemma exists_le_rev_and_mul_rev_lt {k : ℕ} {m : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h_prod : (∏ i : Fin k, m i) ^ 2 < c ^ k) :
    ∃ i : Fin k, m i ≤ m i.rev ∧ m i * m i.rev < c := by
  obtain ⟨i, hi⟩ : ∃ i : Fin k, m i * m i.rev < c := by
    by_contra! h_ge
    refine h_prod.not_ge ?_
    calc c ^ k = ∏ _ : Fin k, c := (Fin.prod_const _ c).symm
      _ ≤ ∏ i : Fin k, m i * m i.rev := by
          gcongr with i
          exact h_ge i
      _ = (∏ i : Fin k, m i) ^ 2 := by rw [prod_mul_distrib, Fin.rev_bijective.prod_comp, sq]
  rcases le_total (m i) (m i.rev) with h_le | h_le
  · exact ⟨i, h_le, hi⟩
  · exact ⟨i.rev, by rwa [Fin.rev_rev], by rwa [Fin.rev_rev, mul_comm]⟩

/-- The square matrix whose rows, numbered by `e`, are the independent vectors `y 0, …, y j`, the
last one repeated, has rank `j + 1`. -/
lemma rank_of_apply_min {K ι : Type*} [Field K] [Fintype ι] {k : ℕ} (e : ι ≃ Fin k)
    {y : Fin k → ι → K} (hy : LinearIndependent K y) (j : Fin k) :
    (of fun a : ι ↦ y (min (e a) j)).rank = j + 1 := by
  have h_rows : Set.range (of fun a : ι ↦ y (min (e a) j)).row = y '' Set.Iic j := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a ↦ ?_) (Set.image_subset_iff.2 ?_)
    · exact ⟨min (e a) j, min_le_right (e a) j, rfl⟩
    · exact fun l hl ↦ ⟨e.symm l, funext fun i ↦ by simp [min_eq_left (Set.mem_Iic.1 hl)]⟩
  rw [rank_eq_finrank_span_row, h_rows, Set.image_eq_range,
    finrank_span_eq_card (b := fun l : Set.Iic j ↦ y l) (hy.comp _ Subtype.val_injective)]
  simp

/-- Minkowski's basis of a space of rank `k`. Let `1 ≤ κ` and `8 f k · rd ≤ κ`, where `f` is the
number of infinite places and `rd` is the root discriminant of `E`. The lattice of `W` contains a
basis, ordered by length, whose lengths have product at most `κ ^ k`. -/
lemma Space.exists_basis_prod_norm_le (W : Space E n s) {k : ℕ} (hk : Fintype.card n = k) {κ : ℝ}
    (hκ : 1 ≤ κ) (h_discr : 8 * (Core.numInfPlaces E * Fintype.card n) * rootDiscr E ≤ κ) :
    ∃ y : Fin k → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin k, y j ∈ W.baseLattice) ∧
      (Monotone fun j : Fin k ↦ ‖W.archCoords (y j)‖) ∧
      ∏ j : Fin k, ‖W.archCoords (y j)‖ ≤ κ ^ k := by
  subst hk
  -- The lattice and the lengths of `W` are by definition those of the frame `W.x`.
  obtain ⟨y, hy_indep, hy_mem, hy_mono, h_prod⟩ := Core.minkowski_second_theorem W.x
  refine ⟨y, hy_indep, hy_mem, hy_mono,
    le_of_pow_le_pow_left₀ (n := 2 * Core.numInfPlaces E) (by positivity) (by positivity) ?_⟩
  have discr_pos : 0 < rootDiscr E := rootDiscr_pos E
  -- The frame of a space has adelic determinant of absolute value `1`.
  calc (∏ j : Fin (card n), ‖W.archCoords (y j)‖) ^ (2 * Core.numInfPlaces E)
      ≤ (2 * (Core.numInfPlaces E * card n) * rootDiscr E) ^ (Core.numInfPlaces E * card n) := by
        rwa [ideleAbs_det_x, one_mul, prod_pow] at h_prod
    _ ≤ κ ^ (Core.numInfPlaces E * card n) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ κ ^ (card n * (2 * Core.numInfPlaces E)) := pow_le_pow_right₀ hκ (by nlinarith)
    _ = (κ ^ card n) ^ (2 * Core.numInfPlaces E) := pow_mul ..

/-- If lattice vectors `y j` of length at most `r` span `E ^ n`, the length of every nonzero lattice
vector times `r` is at least `1`. -/
lemma Space.one_le_norm_mul_of_span_eq_top (W : Space E n s) {ξ : n → E} (hξ : ξ ∈ W.baseLattice)
    (hξ_ne : ξ ≠ 0) {ι : Type*} {y : ι → n → E} (h_span : span E (Set.range y) = ⊤)
    (hy_mem : ∀ j : ι, y j ∈ W.baseLattice) {r : ℝ} (hy_le : ∀ j : ι, ‖W.archCoords (y j)‖ ≤ r) :
    1 ≤ ‖W.archCoords ξ‖ * r := by
  -- Otherwise `ξ` is orthogonal to every `y j`, and the form is nondegenerate.
  by_contra! h_lt
  have h_orth : dotProductBilin E E (star ξ) ∘ₗ W.J.mulVecLin = 0 :=
    LinearMap.ext_on_range h_span fun j ↦ form_eq_zero_of_norm_mul_lt_one hξ (hy_mem j)
      (h_lt.trans_le' (mul_le_mul_of_nonneg_left (hy_le j) (norm_nonneg _)))
  refine hξ_ne (star_eq_zero.1 (dotProduct_eq_zero _ fun v ↦ ?_))
  obtain ⟨u, rfl⟩ : ∃ u : n → E, W.J *ᵥ u = v := mulVec_surjective_iff_isUnit.2 W.isUnit_J v
  exact LinearMap.congr_fun h_orth u

end New

/-! ## Rapid decay, finite dimension at each level, and projection to type `e` -/

section FiniteDimension

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {V : Space E n s} {e : GInf E s → ℂ} {F : G E s → ℂ} {B : ℕ}

/-- Conjugation by a real point `z` multiplies the distance to `1` by at most `‖z‖ ^ 2`, where `‖z‖`
is the product over the infinite places of the operator norms. -/
lemma dist_conj_one_le [Nonempty n] (z x : GInf E s) :
    dist (z⁻¹ * x * z) 1 ≤ (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) ^ 2 * dist x 1 := by
  -- At each place `z⁻¹ x z - 1 = z⁻¹ (x - 1) z`, and `z⁻¹` has the norm of `z`.
  refine dist_pi_le_iff'.2 fun w ↦ ?_
  calc dist ((z⁻¹ * x * z) w) 1
      = ‖(((z w)⁻¹ : USign s) : Matrix n n ℂ) * ((x w : Matrix n n ℂ) - 1) * z w‖ :=
      (dist_eq_norm ((z⁻¹ * x * z) w : Matrix n n ℂ) 1).trans (by simp [mul_sub, sub_mul])
    _ ≤ ‖(z w : Matrix n n ℂ)‖ * ‖(x w : Matrix n n ℂ) - 1‖ * ‖(z w : Matrix n n ℂ)‖ :=
      norm_mul_le_of_le (norm_mul_le_of_le (U.norm_inv (z w)).le le_rfl) le_rfl
    _ = ‖(z w : Matrix n n ℂ)‖ ^ 2 * dist (x w) 1 := by
      rw [← dist_eq_norm, mul_right_comm, ← sq]
      rfl
    _ ≤ (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) ^ 2 * dist x 1 := by
      gcongr
      exacts [(le_prod_opNorm z).2 w, dist_le_pi_dist x 1 w]

/-- The product over the infinite places of the operator norms is submultiplicative. -/
lemma prod_opNorm_mul_le (z v : GInf E s) :
    ∏ w : InfinitePlace E, ‖((z * v) w : Matrix n n ℂ)‖ ≤
      (∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖ := by
  rw [← Finset.prod_mul_distrib]
  gcongr with w
  exact norm_mul_le _ _

/-- Small oscillation. For a cusp kernel `e` and `j ≥ 0` there is `δ₀ > 0` with the following
property. If a bounded continuous function `f` is fixed by `e` and `|f (g v)| ≤ C ‖v‖ ^ j` for all
real `v`, where `‖v‖` is the product over the infinite places of the operator norms, then
`|f (g u) - f g| ≤ C / 2` for the real `u` within `δ₀` of `1`. -/
lemma exists_norm_sub_le_half (he : IsCuspKernel B e) (j : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (f : G E s → ℂ) (T C : ℝ) (g : G E s) (u : GInf E s) (_ : Continuous f)
      (_h_bound : ∀ x : G E s, ‖f x‖ ≤ T) (_h_fix : realConv e f = f) (_hC_nonneg : 0 ≤ C)
      (_h_growth : ∀ v : GInf E s,
        ‖f (g * (v, 1))‖ ≤ C * (∏ w : InfinitePlace E, ‖(v w : Matrix n n ℂ)‖) ^ j)
      (_h_near : dist u 1 ≤ δ₀), ‖f (g * (u, 1)) - f g‖ ≤ C / 2 := by
  -- The bump `α` reproduces `e`, so `f = R(α) f`. The constant `c` bounds the norm on
  -- `Ω = Z_1 · supp α`, and translation by `Z_{δ₀}` moves `α` by at most `c ^ (-j) / 2` in `L¹`.
  let size (z : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(z w : Matrix n n ℂ)‖
  obtain ⟨α, -, hα⟩ := he.exists_realConv_realConv_eq
  let Ω : Set (GInf E s) := image2 (fun u x ↦ u * x) (Metric.closedBall 1 1) (tsupport α)
  obtain ⟨c, one_le_c, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ y ∈ size '' Ω, y ≤ c :=
    (((isCompact_closedBall 1 1).mul α.hasCompactSupport).bddAbove_image (by fun_prop)).exists_ge 1
  obtain ⟨r, hr_pos, h_translate⟩ : ∃ r : ℝ, 0 < r ∧ ∀ ⦃u : GInf E s⦄, dist u 1 ≤ r →
      ∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖ < (c ^ j)⁻¹ / 2 :=
    Metric.nhds_basis_closedBall.eventually_iff.1
      ((tendsto_integral_norm_translate_sub α.integrable).eventually_lt_const (by positivity))
  refine ⟨min r 1, by positivity, fun f T C g u h_cont h_bound h_fix hC h_growth h_near ↦ ?_⟩
  have h_fix_α : realConv α f = f := by
    simpa only [h_fix] using hα f (.of_continuous ⟨T, h_bound⟩ h_cont)
  have h_le (v : GInf E s) (hv : α (u⁻¹ * v) ≠ α v) : ‖f (g * (v, 1))‖ ≤ C * c ^ j := by
    suffices hvΩ : v ∈ Ω by grw [h_growth v, ← hc _ (mem_image_of_mem size hvΩ)]
    rcases hv.ne_or_ne 0 with h_left | h_right
    · exact ⟨u, h_near.trans inf_le_right, _, subset_closure h_left, mul_inv_cancel_left u v⟩
    · exact ⟨1, Metric.mem_closedBall_self zero_le_one, v, subset_closure h_right, one_mul v⟩
  calc ‖f (g * (u, 1)) - f g‖ = ‖realConv α f (g * (u, 1)) - realConv α f g‖ := by rw [h_fix_α]
    _ ≤ (∫ x : GInf E s, ‖α (u⁻¹ * x) - α x‖) * (C * c ^ j) :=
        norm_realConv_mul_sub_le (.of_continuous ⟨T, h_bound⟩ h_cont) α.integrable g u
          (by positivity) h_le
    _ ≤ (c ^ j)⁻¹ / 2 * (C * c ^ j) := by grw [h_translate (h_near.trans inf_le_left)]
    _ = C / 2 := by field_simp

end New.Space

end FiniteDimension
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

section
section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [DecidableEq n]

/-! ### Places and letters -/

/-- If none of the places `u i` is `w` or `w̄`, then every element of K₀ = `New.stdLevel` supported
at `w` and `w̄` lies in `levelOf u H`, the subgroup of elements of K₀ whose reductions at the `u i`
form an element of `H`. -/
lemma maxCompactAt_le_levelOf {ι : Type*} {u : ι → FinPlace E} {w : FinPlace E}
    {H : Subgroup ((i : ι) → GL n (ResField (u i)))} (hw : w ∉ (Set.range u).conjClosure) :
    maxCompactAt n w ≤ levelOf u H :=
  le_trans (b := stdLevel E n ⊓ Gf.trivialOn n (.range u)) (fun k hk ↦ by
    -- no `u i` is `w` or its conjugate, so `k` is trivial at every `u i`
    have h_ne (i : ι) : u i ≠ w ∧ star (u i) ≠ w :=
      ⟨fun h_eq ↦ hw (.inl ⟨i, h_eq⟩), fun h_eq ↦ hw (.inr ⟨i, by simp [← h_eq]⟩)⟩
    simp_all [Subgroup.mem_inf]) inf_trivialOn_le_levelOf

end

/-! ### Forms of a level and the class sum metric -/

end

namespace LevelPlaces

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

/-- The chosen places are pairwise distinct, and none is the conjugate of itself or of another. -/
instance isConjApart_chosenPlace : IsConjApart P.chosenPlace where
  injective := P.apart.injective.comp Sum.inl_injective
  star_ne _ _ := P.apart.star_ne (.inl _) (.inl _)

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- A form is fixed by the elements of `New.stdLevel E n`, the stabiliser of the standard lattice,
that reduce to `1` at all places of `S`. -/
lemma LevelForm.algFormRep_eq_self_of_mem {k : Gf E n} (hk : k ∈ levelOf S.placeAt ⊥) :
    algFormRep κ e k φ.val = φ.val := by
  simp [levelSpace_levelOf_apply φ.prop _ 1 (mem_levelOf.mp hk).2]

/-- Evaluation at g, as a complex-linear map on the forms of the level. -/
def _root_.GRHReadable.New.Rows.evalForm (g : Gf E n) : S.LevelForm H χ κ e →ₗ[ℂ] WeylIndex n κ → ℂ where
  toFun φ := φ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma _root_.GRHReadable.New.Rows.apply_eq_evalForm (g : Gf E n) : φ g = Rows.evalForm g φ := rfl

end InnerProduct

namespace LevelForm

section Sizes

variable (φ φ' : S.LevelForm H χ κ e) (σ : ℂ ≃+* ℂ) {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

/-! ### Archimedean and l-adic sizes of inner products -/

/-- For σ ∈ Aut ℂ, the number ‖φ‖²_σ: the class sum of the squared Gram norms of the vectors
σ(φ(g)). -/
def normSqAt : ℝ :=
  classSum stdRatPoints (levelOf S.placeAt H) fun g : Gf E n ↦ weylNormSq (σ ∘ φ g)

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
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.Convergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convergence of the geometric side

Let `k` be a function on the real points that decays against a high power of the norm, and let `φ`
be a test function on the finite points. The sums of `(k ⊗ φ)(x⁻¹ γ x)` over rational points `γ`
converge absolutely, with a bound by a power of the height of `x`. High in a cusp, short lattice
vectors span an isotropic subspace `A`, and the bound improves: for the `γ` that move `A`, the
points `x⁻¹ γ x` are large at infinity, and, if `k` is a cusp kernel, the terms of the `γ` that keep
`A` cancel along the unipotent radical. So the sum over the `γ` whose characteristic polynomial lies
in a given set is bounded uniformly in `x` and in the set, and the sum over the `γ` with irreducible
polynomial is bounded absolutely. These are known arguments for convergence in a simple trace
formula (cf. Flicker and Kazhdan).

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic point. `G E s` is the unitary
  group `GInf E s × Gf E n`, and `V.ratEmbed` embeds the rational unitary group `U V.J` in it.
* `New.Space.height`: `V.height x` is the inverse of the first minimum, cut off at `1`, of the space
  `V.move x` whose point is moved by `x`.
* `New.IsCuspKernel B k`: `k` is a minimal idempotent kernel on the real points with decay of order
  `B`, an integrable moment and a compactly supported function that reproduces it.

## Main definitions and results

* `New.Space.exists_tsum_enorm_kernelTerm_le_height`: the bound by a power of the height.
* `New.Space.exists_norm_tsum_polyTerm_le`: the uniform bound for a set of polynomials.
* `New.Space.exists_tsum_enorm_irreducibleTerm_le`: the absolute bound for irreducible polynomials.
-/

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Fintype _root_.Matrix.Norms.L2Operator

noncomputable section

namespace New

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} (V : Space E n s)

/-- The term of the rational point `γ`, with the weight `a γ`, in the kernel of `k ⊗ φ` at the
pair of points `g, x`: the weight times the value of `k ⊗ φ` at `g⁻¹ γ x`. -/
def kernelTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (a : U V.J → ℂ) (g : G E s) (γ : U V.J)
    (x : G E s) : ℂ :=
  a γ * (k (g⁻¹ * V.ratEmbed γ * x).1 * φ (g⁻¹ * V.ratEmbed γ * x).2)

section

omit [Nonempty n]

/-- For measurable `k` and a test function `φ`, each term of the kernel is measurable in the pair
of points. -/
@[fun_prop] lemma measurable_kernelTerm {k : GInf E s → ℂ} (φ : TestFunction (Gf E n))
    (a : U V.J → ℂ) (γ : U V.J) (hk : Measurable k) :
    Measurable fun ((g, x) : G E s × G E s) ↦ V.kernelTerm k φ a g γ x := by
  have h_cont : Continuous (φ : Gf E n → ℂ) := φ.property.1.continuous
  fun_prop [kernelTerm]

end

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.OrbitalUnfolding
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kernels of levels as forms, and unfolding of orbital integrals

This file shows that the conjugate of the kernel of a level `K` is a form of type `e`. It expands
the kernel of `e ⊗ (a ⋆ 1_K)` in an orthonormal basis of forms. It writes `vol K` times the trace
on forms as the integral over `[G] = Γ \ G` of the kernel on the diagonal. It introduces classes
of pairs (finite frame, rational matrix) and orbital integrals, and it unfolds the term of an
irreducible characteristic polynomial into orbital integrals. It ends with triple kernels, the
rotation of triples and the trace property of this rotation.

## Main definitions and results

* `New.Space.exists_kernel_form`, `New.Space.partialKernel_convIndicator_eq_sum`: the conjugate of
  the kernel of a level `K` is a form, and the kernel of `e ⊗ (a ⋆ 1_K)`, for `a` in the group
  algebra of `G_f`, expands in an orthonormal basis.
* `New.Space.volume_mul_trace_eq`: the volume of the level times the trace on forms is the integral
  over `Γ \ G` of the kernel on the diagonal.
* `New.frameClass`, `New.Space.orbitalIntegral_unfold`: classes of pairs (finite frame, rational
  matrix) index the conjugacy classes of all spaces at once, and for irreducible `R` the term of `R`
  unfolds into orbital integrals.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which are the bounded automorphic
  functions on `G` fixed by `e`; a level `K` is an open subgroup of the standard compact subgroup.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

noncomputable section

/-! ## The kernel of a level is a form -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype

/-! ## Orbital integrals and the comparison of traces -/

open _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Complex _root_.MulAction _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Real _root_.ConjAct _root_.ENNReal
open scoped _root_.Matrix.Norms.L2Operator _root_.InnerProductSpace _root_.ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

/-- The term `(k ⊗ φ)(x⁻¹ γ x)` of a rational point `γ`. -/
def orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) (x : G E s) : ℂ :=
  k (x⁻¹ * V.ratEmbed γ * x).1 * φ (x⁻¹ * V.ratEmbed γ * x).2

/-- The term of `γ` is measurable if the kernel `k` on the real group is. -/
@[fun_prop] lemma measurable_orbitalIntegrand (hk : Measurable k) (φ : TestFunction (Gf E n))
    (γ : U V.J) : Measurable (V.orbitalIntegrand k φ γ) := by
  have hφ : Measurable φ.1 := φ.2.1.continuous.measurable
  fun_prop [orbitalIntegrand]

/-! ### The kernel -/

/-! ### Unfolding -/

/-! ### Two lemmas on matrices, and triple kernels -/

/-- The integrand of `I_γ` with `e` written as a triple convolution, at a triple `(x, y, u)` with
`x` in `G` and `y`, `u` in the real group. For the kernel `p(a, b) = e(a⁻¹ b)` on the real group
its factor at infinity is `p(x, x y) p(x y, x y u) p(x y u, γ x)`. -/
def tripleKernel (e : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J)
    (p : G E s × GInf E s × GInf E s) : ℂ :=
  e p.2.1 * (e p.2.2 * e (p.2.2⁻¹ * (p.2.1⁻¹ * (p.1⁻¹ * V.ratEmbed γ * p.1).1))) *
    φ (p.1⁻¹ * V.ratEmbed γ * p.1).2

/-- The triple kernel of `γ` is measurable if the kernel `e` on the real group is. -/
@[fun_prop] lemma measurable_tripleKernel (φ : TestFunction (Gf E n)) (he : Measurable e)
    (γ : U V.J) : Measurable (V.tripleKernel e φ γ) := by
  have hφ : Measurable φ.1 := φ.2.1.continuous.measurable
  fun_prop [tripleKernel]

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaLiftConvergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

omit [CompleteSpace X] in
/-- Translating the argument of the lift on the right by `k` translates the datum: the lift of `y`
with datum `φ` at `h k` is the lift with datum `K.ω (1, k) φ` at `h`. -/
lemma lift_mul_right (h k : G E t) : lift K φ y (h * k) = lift K (K.ω (1, k) φ) y h := by
  simp [lift, rep_apply_apply]

namespace ThetaKernel

section

omit [CompleteSpace X]

/-- The lift is left invariant under the rational points `T.Γ`. -/
lemma fixesLeft_lift : T.Γ.FixesLeft (lift K φ y) :=
  fun γ hγ h ↦ by simp [← K.rat_mul (one_mem _) hγ _ h, lift]

/-- Equivariance of the theta lift: for a theta kernel and y automorphic on the group of S, the
lift of y with datum φ, at hl, equals the lift of g ↦ y(gk) with datum ω(k, l)φ, at h. -/
lemma lift_equivariant (hy : S.IsAutomorphic y) (φ : X) (k : G E s) (l h : G E t) :
    lift K φ y (h * l) = lift K (K.ω (k, l) φ) (fun g : G E s ↦ y (g * k)) h := by
  obtain ⟨hy_cont, hy_rat, -⟩ := hy
  -- Translate the variable of integration by `k`; the integrand is left invariant under `S.Γ`.
  have h_rat : S.Γ.FixesLeft fun g : G E s ↦ K.θ (K.ω (g, h * l) φ) * y g :=
    fun γ hγ g ↦ by simp only [K.theta_rat_mul γ hγ g, hy_rat γ hγ g]
  obtain ⟨h_shift, -⟩ := integral_comp_mul_right k h_rat
  calc lift K φ y (h * l) = ∫ g, K.θ (K.ω (g * k, h * l) φ) * y (g * k) ∂S.quotMeasure :=
      h_shift.symm
    _ = lift K (K.ω (k, l) φ) (fun g : G E s ↦ y (g * k)) h := by simp [lift, rep_apply_apply]

/-- For `y` automorphic, the lift with datum `ω (k, 1) φ` is the lift of `g ↦ y (g k⁻¹)` with
datum `φ`. -/
lemma lift_omega_left (hy : S.IsAutomorphic y) (k : G E s) :
    lift K (K.ω (k, 1) φ) y = lift K φ fun g : G E s ↦ y (g * k⁻¹) := by
  funext h
  have h_eq : lift K (K.ω (k, 1) φ) y (h * 1) =
      lift K (K.ω (k⁻¹, 1) (K.ω (k, 1) φ)) (fun g : G E s ↦ y (g * k⁻¹)) h :=
    K.lift_equivariant hy (K.ω (k, 1) φ) k⁻¹ 1 h
  simpa [lift, rep_apply_apply] using h_eq

end

/-- For `y` automorphic of rapid decay for `S` (`S.rapidFunctions`), the integrand
`θ (ω (g, h) φ) y (g)` of the lift is bounded in `g`: there are `C` and `A` with
`|θ (ω (g, h) φ) y (g)| ≤ ht(h)^A |C| ‖φ‖` for all `φ`, `g` and `h`. -/
lemma exists_norm_theta_mul_le (hy : y ∈ S.rapidFunctions) :
    ∃ (C : ℝ) (A : ℕ), ∀ (φ : X) (g : G E s) (h : G E t),
      ‖K.θ (K.ω (g, h) φ) * y g‖ ≤ T.height h ^ A * |C| * ‖φ‖ := by
  -- The kernel grows like a power `A` of both heights; the decay of `y` absorbs the height of `g`.
  obtain ⟨C, A, h_growth⟩ := K.moderate_growth
  obtain ⟨-, hy_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  obtain ⟨D, h_decay⟩ : ∃ D : ℝ, ∀ g : G E s, ‖y g‖ * S.height g ^ A ≤ D := hy_rapid A
  refine ⟨|C| * D, A, fun φ g h ↦ ?_⟩
  have hg_pos : 0 < S.height g := S.height_pos g
  have hh_pos : 0 < T.height h := T.height_pos h
  calc _ ≤ |C| * ‖φ‖ * (S.height g * T.height h) ^ A * ‖y g‖ := by
        grw [norm_mul, h_growth, le_abs_self C]
    _ = T.height h ^ A * (|C| * (‖y g‖ * S.height g ^ A)) * ‖φ‖ := by ring
    _ ≤ T.height h ^ A * |(|C| * D)| * ‖φ‖ := by grw [h_decay, ← le_abs_self (|C| * D)]

/-- For y automorphic of rapid decay for S and each h in the group of T, the value at h of the
theta lift of y is a continuous linear functional of the datum φ. -/
lemma exists_clm_lift (hy : y ∈ S.rapidFunctions) :
    ∃ L : G E t → X →L[ℂ] ℂ, ∀ (φ : X) (h : G E t), lift K φ y h = L h φ := by
  -- `L h` is the strong integral over `g` of the functionals `y g • K.θ ∘L K.ω (g, h)`.
  refine ⟨fun h ↦ strongIntegral S.quotMeasure fun g ↦ y g • K.θ ∘L K.ω (g, h), fun φ h ↦ ?_⟩
  simp [strongIntegral_apply, mul_comm (y _), integrable_theta_mul, hy, lift]

/-- The theta lift of an automorphic function `y` of rapid decay for `S`, with any datum `φ`, is a
continuous function on the group of `T`. -/
lemma continuous_lift (hy : y ∈ S.rapidFunctions) : Continuous (lift K φ y) := by
  -- The value at `h` is the value at `1` of the lift with datum `K.ω (1, h) φ`, and the value at
  -- `1` is a continuous linear functional of the datum.
  obtain ⟨L, hL⟩ : ∃ L : G E t → X →L[ℂ] ℂ, ∀ (ψ : X) (h : G E t), lift K ψ y h = L h ψ :=
    K.exists_clm_lift hy
  have h_value (h : G E t) : lift K φ y h = L 1 (K.ω (1, h) φ) := by
    rw [← hL, ← lift_mul_right, one_mul]
  have h_orbit : Continuous fun h : G E t ↦ K.ω (1, h) φ := by fun_prop
  rw [funext h_value]
  exact (L 1).continuous.comp h_orbit

end ThetaKernel

end Lift

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelLaws
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities

This file proves the formal laws of the theta kernel θ^{S,T}_{a,b}[Ψ,P](g,h) =
`New.modKernel` S T a b 𝔪 Ψ P g h. Here S and T are spaces of ranks n and n′, and a and b are
characters of [U(1)]. Ψ is a function on n′ × n matrices over O_E/𝔪, and P is a polynomial whose
variables are indexed by an infinite place and a matrix position (row, column). The kernel is
`New.pairTheta` of the datum `New.modDatum`; the laws cover bilinearity, twisting, integral
translations, seesaw identities, negation, passing to a smaller ideal and relabelling.

## Main definitions and results

* `New.exists_conj_modKernel_eq_mul_modKernel_neg`, `New.exists_stdKernel_neg_left`: the complex
  conjugate of a kernel is a kernel for the negated first space, up to a factor of modulus one.
* `New.modKernel_mul_stdLevel_left`, `New.modKernel_mul_stdLevel_right`: right translation by the
  lattice stabiliser `New.stdLevel` acts on Ψ through its reduction `New.Modulus.reductionGL`, up to
  a scalar; `New.modDatum_factor`, `New.modKernel_factor`: passing to a smaller ideal.
* `New.modKernel_block_right`, `New.modKernel_sum_right`, `New.modKernel_sum_left`,
  `New.Rows.modKernelStdSpace_block`: seesaw identities, the kernel of a direct sum at block
  diagonal elements is a product; `New.stdKernel_sum_right`, `New.stdKernel_sum_left`: the same with
  standard characters; `New.stdKernel` S T 𝔪 is `New.modKernel` S T (stdChar s) (stdChar s') 𝔪, with
  s, s′ the signs of S, T.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄; `𝔪.ResidueRing` is O_E/𝔪 and `𝔪.places` the set of primes dividing 𝔪.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.negSource` (`Lib.Weil.DualPair.FiniteAction`): the change of coordinates x ↦ (1, u⁻¹) x from
  Hom(S⁻,T) to Hom(S,T); `negSource.map` pulls data on Hom(S,T) back to data on Hom(S⁻,T).

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

section KernelLaws

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Weil _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Modulus _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Pi _root_.Ideal.Quotient

variable {E : Type} [Field E] [CMType E]
  {n n' n₁ n₂ : Type _} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-- The theta kernel θ^{S,I}_{a,b}[Ψ, P](g, (1, h)), where I is the standard space I_{n′} of rank n′
and h lies in its finite adelic unitary group. -/
abbrev modKernelStdSpace (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : Gf E n') : ℂ :=
  modKernel S (stdSpace E n') a b 𝔪 Ψ P g (1, h)

/-! ### Bilinearity, twisting, integral translations and seesaw identities -/

/-! ### Negation -/

/-- The unit of O_E/𝔪 that is the reduction of the chosen element of norm −1 of Ô. -/
def Modulus.normNegOne : 𝔪.ResidueRingˣ := Weil.normNegOne.map 𝔪.reduction.toMonoidHom

/-! ### Passing to a smaller ideal -/

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

end New

end KernelLaws

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.TameModulus
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters on determinants, local values and characters tame for a modulus

This file evaluates characters of U(1)(𝔸), the norm-one ideles of the CM field E, on determinants of
elements of K₀ = `New.stdLevel E n`. Here `New.stdLevel E n` is the stabiliser of the standard
lattice in the finite adelic unitary group `New.Gf E n`. A character of weight `e` and residue
characters `ψ` (`New.AutChar.HasWeight`) takes at `det k`, for `k` in K₀, the product of the `ψ w`
at the determinants of the reductions of `k`. Local values are read through `New.atPlaces P`, the
map to the components at the places of a finite set `P`, and through `New.Exchange.localChar P ξ k`,
the character `ξ |·| ^ (k / 2)` of the product of the completions at `P`. For a modulus 𝔪
(`New.Modulus`, an ideal of O_E prime to its conjugate), the reduction K₀ → GL_n(O_E/𝔪) is onto, and
a character tame for 𝔪 is given on determinants of K₀ by a character of O_E/𝔪.

## Main definitions and results

* `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel`,
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel`: on determinants of `stdLevel E n`, a tame
  character is its local character at the ramified places, and `New.WeilData.upsilonU1` is trivial.
* `New.Rows.exists_reductionGL_eq`, `New.Rows.liftMod`: reduction `New.Modulus.reductionGL` :
  K₀ → GL_n(O_E/𝔪) is onto, with lifts supported at the places dividing 𝔪 and their conjugates.
* `New.Modulus.charOfTamePart`: the character of O_E/𝔪 with given components at the residue fields.
* `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.apply_det`: ν is tame for 𝔪 with character χ;
  then ν(det k) = χ(det(k mod 𝔪)) for k in K₀.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1; K₀ = G_f ∩
  GL_n(Ô) is the stabiliser of the standard lattice.
* `New.G.det`: The determinant, from the adelic unitary group of signs s (pairs of an archimedean
  and a finite part) to the adeles x of E with x x̄ = 1.
* `New.Exchange.SplitTameChar.semilocalChar`: The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an
  idele supported on S, extended by 0 to non-invertible elements.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-! ## Characters of given weight on determinants of integral unitary points -/

/-!
## Values of the local characters at determinants

* `New.Exchange.spaceChar_rankTwist`: in even rank the two twists by the splitting character cancel.
-/

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulChar _root_.NumberField _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Rows _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Modulus _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.AutChar _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- The level cut out by a subgroup H of GL_n(O_E/𝔪): the elements of K_0 (`New.stdLevel`) whose
reduction modulo 𝔪 lies in H, as a subgroup of G_f. -/
abbrev Modulus.levelOfSubgroup (𝔪 : Modulus E) (H : Subgroup (GL n 𝔪.ResidueRing)) :
    Subgroup (Gf E n) :=
  (Subgroup.comap (reductionGL 𝔪) H).map (stdLevel E n).subtype

/-- If `a ∈ 𝔪`, the principal level of `a` (the elements of `K₀` congruent to `1` modulo `a`) lies
in the level `𝔪.levelOfSubgroup H` of every subgroup `H`. -/
lemma Modulus.principalLevel_le_levelOfSubgroup (ha : a ∈ 𝔪.ideal) :
    principalLevel n a ≤ 𝔪.levelOfSubgroup H := by
  -- An element of level `a` reduces to `1` modulo `𝔪`, because `a` reduces to `0`.
  intro k hk
  have hk_int : k ∈ stdLevel E n := hk.left
  have h_red : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = 0 := by simpa [← RingHom.mem_ker] using ha
  have h_one : 𝔪.reductionGL ⟨k, hk_int⟩ = 1 := map_eq_one_of_mem_principalLevel hk h_red
  exact ⟨⟨k, hk_int⟩, H.ker_le_comap _ h_one, rfl⟩

/-- `𝔪.levelOfSubgroup H` is a level: it lies in `K₀` and is open. -/
instance instIsLevelLevelOfSubgroup : IsLevel (𝔪.levelOfSubgroup H) where
  le := map_subtype_le _
  -- it contains the open principal level of the norm of `𝔪`
  isOpen := isOpen_mono (principalLevel_le_levelOfSubgroup 𝔪.ideal.absNorm_mem)
    (isOpen_principalLevel (by simp [ne_bot, absNorm_eq_zero_iff]))

/-! ### Tame characters -/

end

end New

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Theta.LocalCorrespondence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of joint harmonics, Howe's argument and the local theta correspondence

This file works in the polynomial (Fock) model of a dual pair of unitary groups. For matching
parameters, a joint harmonic is built as a product of minors along layers. For an oscillator pair,
the projection of a joint harmonic by the discrete series kernel is then nonzero, is fixed by
`π'(f)` for functions `f` that reproduce the kernel of the second group, and generates all projected
polynomial vectors under bump functions of the second group.

## Main definitions and results

* `New.IsLayering`: finitely many layers, each a list of rows paired with columns, of weight `ν`.
* `New.IsMatch.isLayering`: for matching parameters (`New.IsMatch`) the sets of variables
  `New.FockDualPair.Layer` are layers of weight `New.HCParam.lowestKType l`.
* `New.IsMatch.exists_isJointHarmonic`: hence a joint harmonic (`New.IsJointHarmonic`) exists.
* `New.IsJointHarmonic.howe_argument`: in the polynomial (Fock) model with its row action
  `T.oscRows` and column action `T.swap.oscRows`, a subspace that is stable under the columns,
  contains a joint harmonic (`New.IsJointHarmonic`) and contains certain images of the row operators
  is the whole space.
* `New.OscillatorPair.re_inner_integratedRep_pos`: for a joint harmonic `Φ` and `Φ₁ = π(e_λ) Φ`,
  with `e_λ` the discrete series kernel, `⟨Φ, Φ₁⟩` has positive real part.
* `New.OscillatorPair.integratedRep_integratedRep_eq_self`: `π'(f) Φ₁ = Φ₁` for every `f` of
  suitable decay that reproduces `e_λ'`; the proof compares the Casimir operators of the two groups
  on `Φ` and uses `New.integratedRep_fix_of_isKHighest`.
* `New.OscillatorPair.exists_bump_integratedRep_eq`: every `π(e_λ) P` is obtained from `Φ₁` by a
  bump function of the second group; the proof rests on `New.IsJointHarmonic.howe_argument`.

Notions from other files:
* `New.HCParam.IsKHighest`: each matrix unit `E a a` acts on `x` by `ν a`, and `x` is killed by the
  compact raising operators, the `E a b` with `ε a = ε b` and `l b < l a`.
* `New.IsJointHarmonic`: `l` and `l'` match (`New.IsMatch`), and `Φ ≠ 0` is highest for rows and
  columns, of the weights of the two lowest `K`-types, and harmonic along rows and columns.
* `New.OscillatorPair`: two commuting oscillator representations on one Fock space, one acting on
  the rows and one on the columns.
* `New.pairSign`: the sign `σ * ε r * ε' c` of the variable in row `r` and column `c`, with
  `σ = T.globalSign`; `T.varSign (r, c)` is this sign.
* `New.FockDualPair.IsMatchedPair`: the row `r` is matched with the column `c`: with `n = card R`,
  `n' = card C`, `γ = T.rowShift`, `γ' = T.columnShift` and `a = l r - 2γ + n'`, one
  has `a = -(l' c - 2γ' + n)` and `|n - n'| < σ * ε r * ε' c * a`.
* `New.HCParam.lowestKType`: the integer vector Λ = λ+ρ−2ρ_c for a parameter l = 2λ, the highest
  weight of the lowest K-type.

## Relation to the literature

Known result: Theta correspondence of discrete series for real unitary dual pairs, with joint
harmonics. Only matched parameters with large gaps on Fock space are treated. The joint harmonic
exists and is unique up to scalar, and its projection is fixed by the partner's `π'(f)` for every
`f` of suitable decay that reproduces the partner's discrete series kernel. The projection of every
polynomial vector is a compactly supported smoothing, under the second group, of the projected joint
harmonic. Source: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke
Math. J. 61 (1990) 913-937; R. Howe, Transcending classical invariant theory, J. Amer. Math. Soc. 2
(1989); A. Paul, First occurrence for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999)
636-657, Theorem 2.7.
-/

/-!
## Products of minors along layers and existence of joint harmonics

Existence of joint harmonics in the Fock model `T` of a dual pair of unitary groups. Polynomials in
the variables `X (T.varEquiv (r, c))` carry two actions. `New.FockDualPair.oscRows` is an action of
`gl R` (rows `r`, signs `ε`). `New.FockDualPair.vacuumWeight` is the weight of the vacuum `1`.
`New.FockDualPair.IsTermwiseHarmonic` forbids, in a monomial, two variables in one column from rows
of opposite signs; for `T.swap` it is the same with rows and columns exchanged.

A matched pair (row `r`, column `c`) occurs in `|New.FockDualPair.relWeight l r|` layers, one at
each level below that number. The signs cut the variables into four quadrants; the layers of one
pair of signs are nested and give the leading minors of that quadrant.
-/

/-!
## Howe's argument in Fock space

The proof is an induction on the degree with the Fischer inner product, ending in the uniqueness of
the joint harmonic.
-/

/-!
## The projected joint harmonic and the local theta correspondence

The analytic part of the local theta correspondence. Let `π`, `π'` be an oscillator pair on Fock
space (`New.OscillatorPair`), `Φ` a joint harmonic of parameters `l`, `l'`
(`New.IsJointHarmonic`), and `Φ₁ = π(e_λ) Φ`, where `π(f) = ∫ f g • π g` is
`New.integratedRep π f`, `e_λ` is `New.HCParam.dsKernel l` (the signs come from the type of `l`),
and a polynomial is read as a vector of Fock space by `New.Fock.polyVector`.

The results are stated for the projection `π(e_λ)` of the first group, which acts on the rows; those
for the second group follow by `New.OscillatorPair.swap`. To work with `-λ` in place of `λ`, apply
them to the parameters `-l` and `-l'`; the kernel `e_{-λ}` is the conjugate of `e_λ`.
-/

namespace New.OscillatorPair

variable {R C I : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype I]
  [DecidableEq I] {η : I → ℤˣ} {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'}
  {Φ : MvPolynomial I ℂ} {T : FockDualPair (R := R) (C := C) ε ε' I}
  {π : USign ε →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}
  {π' : USign ε' →* Fock.fockSpace η →L[ℂ] Fock.fockSpace η}

open _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator

/-- For an oscillator pair π, π' on Fock space and a joint harmonic Φ of parameters `l = 2λ` and
`l' = 2λ'`, the real part of ⟨Φ, π(e_λ)Φ⟩ is positive. Here `π(e_λ)` is the operator `∫ e_λ g • π g`
of the discrete series kernel `e_λ` (`New.HCParam.dsKernel`). -/
theorem re_inner_integratedRep_pos (hp : OscillatorPair T π π') [Nonempty R] [Nonempty C]
    (hΦ : IsJointHarmonic T l l' Φ) :
    0 < (fockInner Φ (integratedRep π l.dsKernel Φ)).re := by
  -- `Φ` is highest of weight `Λ` and `⟨Φ, π z Φ⟩ > 0` for positive definite `z`
  obtain ⟨h_ne, -, h_harmonic, h_highest, -⟩ := hΦ.isJointHighest
  exact re_integratedRep_dsKernel_pos (hΦ.hasLargeGap le_rfl) hp.unitary_rep hp.derives h_highest
    fun z ↦ hp.inner_pos Φ z h_ne h_harmonic

end New.OscillatorPair
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.Dual
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Kronecker _root_.Sum _root_.GRHReadable.New.«GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

/-- A chosen left inverse, with integer entries, of the matrix of `mixedCartan n kp km`. -/
noncomputable def mixedCartanLeftInv {Φ : Type} (n : Type) [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] (kp km : Φ → ℕ → ℕ) :
    Matrix (WeylIndex n (mixedWeight n kp km)) (WeylIndex n kp × WeylIndex n km) ℤ :=
  (mixedCartan n kp km).hasLeftInv.choose

variable [DecidableEq n] [DecidableEq N] [DecidableEq m] (ε : N ⊕ m ≃ n)

/-- The product of a vector of weight `kp` in the letters `N` and a vector of weight `km` in the
letters `m`, for the splitting `ε : N ⊕ m ≃ n` of the letters, moved by `g`: apply the Schur
matrix of the `N`-columns of `g` to the first and that of the `m`-columns of the inverse
transpose of `g` to the second, take the tensor product, and apply the left inverse of
`mixedCartan`. -/
noncomputable def cartanProduct (g : Φ → GL n R) :
    (WeylIndex N kp → R) →ₗ[R] (WeylIndex m km → R) →ₗ[R] WeylIndex n (mixedWeight n kp km) → R :=
  ((vecMulVecBilin R R).compl₁₂ (schur kp fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)).mulVecLin
      (schur km fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
    (((mixedCartanLeftInv n kp km).map (↑)).mulVecLin ∘ₗ
      LinearMap.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap R R p.1 p.2)

end New.Rows

/-!
## The invariant integral pairing of opposite weights

`New.IsHCParam κ e l` says that `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`.
`New.ofAlgForm` passes from vector-valued algebraic forms to functions on the adelic group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Lift
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- A chosen joint harmonic polynomial at the place `w` for the signs `t`, `s`, the weights `γ w`,
`-γ' w` and the parameters `l' w`, `-l w`; an arbitrary polynomial if none exists. See
`isJointHarmonic_jointHarmonicAt`. -/
def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) : MvPolynomial (n' × n) ℂ :=
  Classical.epsilon (IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w))

/-- The product over the infinite places `w` of the chosen polynomials `jointHarmonicAt`, each in
the variables of `w`. -/
def jointHarmonic {E : Type} [Field E] [NumberField E] (γ γ' : InfinitePlace E → ℤ)
    (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (s : n → ℤˣ) (t : n' → ℤˣ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, rename (w, ·) (jointHarmonicAt γ γ' l l' s t w)

variable {γ γ' l l'}

section Correspond

omit [CMType E] [WeilData E]

/-- Let `w` be an infinite place of `E`. Suppose the doubled parameters `l' w` and `-l w` match
(`New.IsMatch`) for the standard dual pair datum `.std t s (γ w) (-γ' w)`, which has rows with signs
`t`, columns with signs `s`, and weights `γ w` and `-γ' w`. Then the chosen polynomial
`jointHarmonicAt γ γ' l l' s t w` is a joint harmonic for this datum (`New.IsJointHarmonic`): it is
nonzero, highest for the row and column actions with the weights of the two lowest `K`-types, and
termwise harmonic for the datum and for its swap. -/
theorem isJointHarmonic_jointHarmonicAt {w : InfinitePlace E}
    (h_match : IsMatch (.std t s (γ w) (-γ' w)) (l' w) (-l w)) :
    IsJointHarmonic (.std t s (γ w) (-γ' w)) (l' w) (-l w) (jointHarmonicAt γ γ' l l' s t w) :=
  Classical.epsilon_spec h_match.exists_isJointHarmonic

end Correspond

variable {Ω}

/-! ### Products of joint harmonics are edges -/

section Oscillator

variable {π : InfinitePlace E → USign s →* fockSpace η →L[ℂ] fockSpace η}
  {π' : InfinitePlace E → USign t →* fockSpace η →L[ℂ] fockSpace η}
  {Φ : InfinitePlace E → MvPolynomial ι ℂ} [Nonempty n]

section

omit [WeilData E]

/-- Let `π w` be unitary representations of growth `A` of the unitary group of signs `s : n → ℤˣ` on
the Fock space of signs `η : ι → ℤˣ`, let `k w` be continuous functions with integrable moment of
order `A`, and let `T` be a continuous linear map from `fockSpace (realSigns E η)` to a Banach space
`X`, and let `v w` be vectors of `fockSpace η`. The integral over the real points `x : GInf E s` of
the image under `T` of the pure tensor (`piTensor`) of the vectors `k w (x w) • π w (x w) (v w)`
converges, and equals the image under `T` of the pure tensor of the local integrals
`integratedRep (π w) (k w) (v w)`. -/
theorem integral_piTensor_eq_integratedRep {A : ℕ}
    (hπ : ∀ w : InfinitePlace E, IsUnitaryRep A (π w) fockInner)
    (k : InfinitePlace E → USign s → ℂ) (k_cont : ∀ w : InfinitePlace E, Continuous (k w))
    (hk : ∀ w : InfinitePlace E, Integrable fun g : USign s ↦ k w g * ‖(g : Matrix n n ℂ)‖ ^ A)
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : fockSpace (realSigns E η) →L[ℂ] X) :
    let F (x : GInf E s) : X := T (piTensor fun w : InfinitePlace E ↦ k w (x w) • π w (x w) (v w))
    Integrable F ∧ ∫ x : GInf E s, F x =
      T (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (k w) (v w)) := by
  -- Bound the integrand by a product of integrable functions of one place each; then evaluate at a
  -- point `z`, where the integral of a product over the places is the product of the integrals.
  have π_cont (w : InfinitePlace E) (x : fockSpace η) : Continuous (π w · x) := (hπ w).continuous x
  let F₀ (x : GInf E s) : fockSpace (realSigns E η) := piTensor fun w ↦ k w (x w) • π w (x w) (v w)
  have h_factor (w : InfinitePlace E) : Integrable fun g : USign s ↦ ‖k w g • π w g (v w)‖ :=
    (integrable_smul_rep (hπ w) (hk w) (v w)).norm
  have F₀_int : Integrable F₀ := ((Integrable.fintype_prod h_factor).const_mul _).mono'
    (by fun_prop) (.of_forall fun _ ↦ piTensor.le_opNorm _)
  have F₀_eq : ∫ x, F₀ x = piTensor fun w ↦ integratedRep (π w) (k w) (v w) := ext fun z ↦ by
    -- the value of `piTensor` at `z` is the product of the values of its factors
    let ev (w : InfinitePlace E) : fockSpace η →L[ℂ] ℂ := valueAt fun i ↦ z (w, i)
    calc (∫ x, F₀ x) z = ∫ x : GInf E s, ∏ w, k w (x w) • ev w (π w (x w) (v w)) :=
        ((valueAt z).integral_comp_comm F₀_int).symm
      _ = ∏ w, ∫ g, k w g • ev w (π w g (v w)) :=
        integral_fintype_prod_eq_prod fun w g ↦ k w g • ev w (π w g (v w))
      _ = ∏ w, ev w (integratedRep (π w) (k w) (v w)) := by
        simp only [map_integratedRep (hπ _) (hk _)]
  exact ⟨T.integrable_comp F₀_int, (T.integral_comp_comm F₀_int).trans (congrArg T F₀_eq)⟩

/-- Let `Ω (x, 1)` act on pure tensors place by place through the oscillator pairs `π w`, `π' w` for
the dual pair data `T w`, and let joint harmonics `Φ w` for the parameters `l w`, `l' w` exist. Here
`typeKernel l s` is the product over the places of the kernels `dsKernel (l w)`, each the formal
degree times the conjugate discrete series coefficient. For a continuous linear `L`,
`x ↦ typeKernel l s x • L (Ω (x, 1) v)` is integrable at a pure tensor `v`, and its integral is `L`
of the tensor of the vectors `π w (dsKernel (l w)) (v w)`, where `π w (f)` is the operator
`∫ f(g) π w g dg`. -/
theorem integral_typeKernel_smul_piTensor {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w))
    (v : InfinitePlace E → fockSpace η) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (L : fockSpace (realSigns E η) →L[ℂ] X) :
    Integrable (fun x : GInf E s ↦ typeKernel l s x • L (Ω (x, 1) (piTensor v))) ∧
      ∫ x : GInf E s, typeKernel l s x • L (Ω (x, 1) (piTensor v)) =
        L (piTensor fun w : InfinitePlace E ↦ integratedRep (π w) (dsKernel (l w)) (v w)) := by
  have h_moment (w : InfinitePlace E) :
      Integrable fun g : USign s ↦ dsKernel (l w) g * ‖(g : Matrix n n ℂ)‖ ^ card ι :=
    ((hΦ w).hasLargeGap le_rfl).integrable_dsKernel_mul_norm_pow _ (Nat.le_succ _)
  -- `typeKernel l s x` is the product of the scalars `dsKernel (l w) (x w)`.
  simpa [← hΩ_left, ContinuousMultilinearMap.map_smul_univ] using
    integral_piTensor_eq_integratedRep (fun w ↦ (hp w).unitary_rep) _ (by fun_prop) h_moment v L

omit [DecidableEq ι] in
/-- If the parameters `l w`, `l' w` have joint harmonics, the kernel of type `-l` is a cusp
kernel. -/
theorem isCuspKernel_typeKernel_neg_of_isJointHarmonic {T : InfinitePlace E → FockDualPair s t ι}
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w)) :
    IsCuspKernel 0 (typeKernel (-l) s) :=
  isCuspKernel_typeKernel (l := -l) fun w ↦ ((hΦ w).hasLargeGap (Nat.zero_le _)).neg

end

variable [Nonempty n']

omit [WeilData E] in
/-- Let `s`, `t` be the signs of two real unitary groups over the infinite places of `E`. At each
place `w`, let `π w`, `π' w` be commuting oscillator representations of `U(diag s)`, `U(diag t)` on
the rows and columns of the dual pair data `T w`, and let `Φ w` be a joint harmonic for `T w` of
parameters `l w`, `l' w`. If `Ω (x, 1)` maps each pure tensor `⊗ v w` to `⊗ π w (x w) (v w)`, then
for `Φ₀ = ⊗ polyVector η (Φ w)` the integral over `GInf E s` of `⟨Φ₀, Ω (x, 1) Φ₀⟩ * conj
(typeKernel (-l) s x) / typeKernel (-l) s 1` is not zero. -/
theorem integral_fockInner_mul_typeKernel_ne_zero {T : InfinitePlace E → FockDualPair s t ι}
    (hp : ∀ w : InfinitePlace E, OscillatorPair (T w) (π w) (π' w))
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (T w) (l w) (l' w) (Φ w))
    (hΩ_left : ∀ (v : InfinitePlace E → fockSpace η) (x : GInf E s),
      Ω (x, 1) (piTensor v) = piTensor fun w : InfinitePlace E ↦ π w (x w) (v w)) :
    let Φ₀ : fockSpace (realSigns E η) := piTensor fun w : InfinitePlace E ↦ polyVector η (Φ w)
    ∫ x : GInf E s, fockInner Φ₀ (Ω (x, 1) Φ₀) *
      (conj (typeKernel (-l) s x) / typeKernel (-l) s 1) ≠ 0 := by
  -- Up to the normalisation, it is a product of local pairings, each with positive real part.
  intro Φ₀
  let pΦ (w : InfinitePlace E) : fockSpace η :=
    integratedRep (π w) (dsKernel (l w)) (polyVector η (Φ w))
  have h_conj (x : GInf E s) : conj (typeKernel (-l) s x) = typeKernel l s x := by
    simp [typeKernel, conj_dsKernel_neg (hΦ _).hasGap_row]
  have h_pairing : ∫ x : GInf E s, fockInner Φ₀ (Ω (x, 1) Φ₀) * typeKernel l s x =
      ∏ w, fockInner (polyVector η (Φ w)) (pΦ w) := by
    simpa only [smul_eq_mul, mul_comm, Φ₀, fockInner_piTensor] using
      (integral_typeKernel_smul_piTensor hp hΦ hΩ_left _ (fockInner Φ₀)).right
  simp_rw [h_conj, ← mul_div_assoc, integral_div, h_pairing]
  refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ ↦ ?_)
    (isCuspKernel_typeKernel_neg_of_isJointHarmonic hΦ).apply_one_ne_zero
  exact ne_zero_of_re_pos ((hp w).re_inner_integratedRep_pos (hΦ w))

end Oscillator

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

/-- The datum φ is an arrow e → e' for the theta kernel K: forms of type e on S are rapid, and their
lifts by φ are forms of type e' on T. -/
def IsArrow (φ : X) : Prop :=
  ∀ y : S.Form e, y.val ∈ S.rapidFunctions ∧ T.IsForm e' (lift K φ y)

variable {K e e'}

namespace IsArrow

attribute [local semireducible] _root_.GRHReadable.New.formLift in
/-- If some datum φ is an arrow e → e', then for any datum φ' a form z of type e' whose underlying
function is the lift of y by φ' is the value of `New.formLift` at φ' and y. -/
lemma eq_formLift_of_coe_eq (hφ : IsArrow K e e' φ) {y : S.Form e} (z : T.Form e')
    (hz : z.val = lift K φ' y.val) : z = formLift K e e' φ' y := by
  -- Each of the two left inverses in `formLift` undoes the inclusion of its submodule: `y` is
  -- rapid, and `z` is a form of type `e'`.
  let R : Submodule ℂ (G E s → ℂ) := S.rapidFunctions.toSubmodule
  have h_rapid : R.subtype.leftInverse y.val = ⟨y.val, (hφ y).left⟩ :=
    leftInverse_apply_of_inj (ker_subtype R) ⟨y.val, (hφ y).left⟩
  have h_lift : z.val = K.liftBilin φ' (R.subtype.leftInverse y.val) := by rwa [h_rapid]
  exact (leftInverse_apply_of_inj (ker_subtype _) z).symm.trans (congrArg _ h_lift)

/-- If the datum φ is an arrow from type e to type e' (forms of type e are rapid and lift to forms
of type e'), then the function underlying `formLift K e e' φ y` is the theta lift of y by φ. -/
lemma coe_formLift (hφ : IsArrow K e e' φ) (y : S.Form e) : formLift K e e' φ y = lift K φ y :=
  congrArg Subtype.val (hφ.eq_formLift_of_coe_eq ⟨lift K φ y, (hφ y).right⟩ rfl).symm

/-- If φ is an arrow e → e', then for k, k' in the finite groups of S, T and a form y of type e,
the right translate by k' of the lift of y by φ is the lift by ω(k, k')φ of the right translate of
y by k. -/
lemma formRep_formLift (hφ : IsArrow K e e' φ) (k : Gf E n) (k' : Gf E n') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) =
      formLift K e e' (K.ω ((1, k), 1, k') φ) (S.formRep e k y) := by
  refine hφ.eq_formLift_of_coe_eq _ (funext fun g ↦ ?_)
  rw [formRep_apply, hφ.coe_formLift]
  exact K.lift_equivariant y.prop.toIsAutomorphic φ (1, k) (1, k') g

/-- Let φ be an arrow and k, k' finite points with ω(k, k')φ = cφ'. Then the translate by k' of
the lift of a form y by φ is c times the lift by φ' of the translate of y by k. -/
lemma formRep_formLift_of_eq_smul (hφ : IsArrow K e e' φ) {k : Gf E n} {k' : Gf E n'} {c : ℂ}
    (hω : K.ω ((1, k), 1, k') φ = c • φ') (y : S.Form e) :
    T.formRep e' k' (formLift K e e' φ y) = c • formLift K e e' φ' (S.formRep e k y) := by
  simp [hφ.formRep_formLift k, hω]

end IsArrow

end Arrow

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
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

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

namespace New.Patching

open _root_.NumberField _root_.Filter _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Gf _root_.GRHReadable.New.GaloisRep _root_.Algebra _root_.Fintype
open scoped _root_.Classical

section

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- The valuation ring of `ℚ̄_ℓ`, as a new type. -/
def EllAdicIntegers : Type := intQpBar ℓ
  deriving CommRing, Algebra _ (PadicAlgCl ℓ)

/-- `EllAdicIntegers` maps to `ℂ` by the inverse of the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ`. -/
instance instAlgebraEllAdicIntegersComplex : Algebra EllAdicIntegers ℂ := (ιℓ.symm.toRingHom.domRestrict _).toAlgebra

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E}

/-! ### Local eigenspaces and isotypic spaces -/

variable (V κ)

/-- The forms that, if `w` is split, are fixed by `maxCompactAt n w` and have `T_{w,j} f = t j • f`
for all `j`; all forms if `w` is not split. -/
def eigenformsAt (w : FinPlace E) (t : ℕ → ℂ) : Submodule ℂ (V.forms κ) :=
  ⨅ hw : w.IsSplit,
    sphericalAt (V.formTranslation κ) w ⊓
      ⨅ j : ℕ, (heckeSplit (V.formTranslation κ) hw j).eqLocus (t j • .id)

/-- Isotypic spaces. For a system `t` of eigenvalues at all places, take the space (possibly zero)
of forms that lie in `eigenformsAt V κ w (t w)` for all but finitely many `w`; `Isotypic V κ` is
the type of all these spaces. For `x : Isotypic V κ`, `x.val` is the space and
`x.heckeEigenvalues` a system that defines it. -/
def Isotypic : Type :=
  {x : Submodule ℂ (V.forms κ) //
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w)}

end

/-! ### Independence and the attached Galois representation -/

end New.Patching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

Base data `D` consist of a finite set `D.places` of places and a space `D.forms` of forms of a fixed
type at `D.places`. The forms of principal level at finitely many further places make up a
finite-dimensional space with an integral lattice. Functions on the systems of eigenvalues act on
this space, by a scalar on the forms of each system. Those that keep integral forms make up a closed
integral Hecke algebra. At the auxiliary places, translations and the action of `GL_N` over the
residue fields give operators that commute with this algebra.

## Main definitions and results

* `New.Patching.TaylorWilesPlaces`: Frobenius data at places `w j` whose residue fields have
  order ≡ 1 mod m.
* `New.Patching.BaseLevel.formsOfLevel`: the forms of that type and principal level at `L`, with the
  lattice `New.Patching.BaseLevel.ellIntegralForms` of integral forms and the algebra
  `New.Patching.BaseLevel.integralEnd` that keeps it.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the functions whose
  operator keeps integral forms, and their action; `New.Patching.BaseLevel.isClosed_heckeAlgebra`:
  they form a closed set for the product topology on functions from systems to `PadicAlgCl ℓ`.
* `New.Patching.BaseLevel.localOperators`: the operators that come from translations at one place
  `w j`. They commute with the Hecke algebra.
* `New.Patching.BaseLevel.residueRep`: the action of the groups `GL_N` over the residue fields,
  `N = |n|`; its fixed forms are those of base level
  (`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`).
* `New.Patching.BaseLevel.exists_higman_operator`: for a finite group `Δ` embedded in the product of
  the groups `GL_N` over the residue fields at the places `w j` (all off level), an operator `Ψ`
  with `∑ g⁻¹ Ψ g = c`.

Notions from other files:
* `New.levelOf`: The elements of K₀ = `stdLevel E n` whose reductions modulo the places w_i lie in a
  subgroup H of ∏_i GL_n(k_{w_i}); for H = ⊥ this is the principal level at these places.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Patching.Isotypic`: An isotypic space of forms: for a system t of Hecke eigenvalues at the
  finite places, the forms that are Hecke eigenforms with eigenvalues t at almost all places.
* `New.Patching.localFormRep`: The action of GL_N(E_w), N = |n|, on forms at a split place w.

## Relation to the literature

Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers. Here
the setting is integral forms of principal level on a definite unitary group, with any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness holds
only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles, Ann. Math.
141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008), §3.
-/

noncomputable section

/-!
## Auxiliary places, base level and integral forms

* `New.Patching.TaylorWilesPlaces`, `New.Patching.BaseLevel`: the auxiliary places and the base
  data.
* `New.Patching.BaseLevel.ellIntegralForms`, `New.Patching.BaseLevel.formsOfLevel`,
  `New.Patching.BaseLevel.integralEnd`: the integral forms, the forms of level `L`, and the
  endomorphisms of the latter that keep integral forms.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of
  eigenvalues that occur, and the places at which all of them have their eigenvalues.
-/

namespace New.Patching

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Module _root_.Algebra _root_.NormedField

variable {ℓ : ℕ} (E J : Type)
  {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E) (m : ℕ)

/-- Auxiliary places as in the Taylor–Wiles method: for each index `j` a Frobenius datum at a
finite place `w j` of `E`, such that no two of these places are equal or conjugate and `m` divides
`q_j − 1`, where `q_j` is the order of the residue field at `w j`. -/
structure TaylorWilesPlaces (E J : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ)
    [Algebra E Ω] where
  /-- For each index `j`, the Frobenius datum at the place `w j`. -/
  frobData : J → FrobeniusDatum E
  /-- No two of the places `w j` are equal or conjugate. -/
  apart : IsConjApart (frobData · |>.place)
  /-- `m` divides `q_j − 1` for each `j`. -/
  dvd_q_sub_one (j : J) : m ∣ (frobData j).place.q - 1

variable {E J}

attribute [instance] TaylorWilesPlaces.apart

/-! ### The base level and deeper levels -/

/-- Base data: a finite set `places` of places; a space `forms` of forms of fixed type at `places`;
a common multiple m of the orders of all stabilisers Γ ∩ gK₀g⁻¹. Here Γ is the group of rational
points and K₀ = `stdLevel E n`. -/
structure BaseLevel where
  /-- The finite set of places of the level. -/
  places : Finset (FinPlace E)
  /-- The space of forms of weight `κ` that have the given type at `places`. -/
  forms : Submodule ℂ (V.forms κ)
  /-- `forms` is kept by every operator that commutes with the maximal level at the places of
  `places` and their conjugates. -/
  map_mem_forms (T : V.forms κ →ₗ[ℂ] V.forms κ) :
    (∀ k : stdLevel E n, Commute (V.formTranslation κ (componentOn n places k)) T) → forms ≤
      forms.comap T
  /-- Some open subgroup acts on `forms` by a character, through its components at the places of
  `places` and their conjugates. -/
  exists_level :
    ∃ (K : Subgroup (Gf E n)) (χ : K →* ℂ),
      K.IsOpen ∧ forms ≤ levelSpace ((V.formTranslation κ).comp (componentOn n places)) K χ
  /-- `m` is a multiple of the order of each stabiliser `Γ ∩ g K₀ g⁻¹`, where `Γ` is the group of
  rational points and `K₀ = stdLevel E n`. -/
  card_aut_dvd (g : Gf E n) : Nat.card (classAut V.Γf (stdLevel E n) g) ∣ m

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- The action of G_f on forms of weight κ on V by right translation through the components at the
places outside `D.places` and its conjugates. -/
abbrev repOff : Gf E n →* V.forms κ →ₗ[ℂ] V.forms κ :=
  (V.formTranslation κ).comp (componentOn n (Set.conjClosure D.places)ᶜ)

/-- The forms in `D.forms` that are fixed by the components off `D.places` and its conjugates of the
principal level subgroup of K₀ at the places L. -/
abbrev formsOfLevel : Submodule ℂ ↥(V.forms κ) :=
  D.forms ⊓ levelSpace D.repOff (levelOf L ⊥)

/-- Systems of eigenvalues of level L: the isotypic spaces that contain a nonzero form of
`New.Patching.BaseLevel.formsOfLevel`. -/
def Eigensystem : Set (Isotypic V κ) :=
  {x : Isotypic V κ | ∃ f ∈ x.val ⊓ D.formsOfLevel L, f ≠ 0}

/-- The `New.Patching.EllAdicIntegers`-algebra of ℂ-linear endomorphisms of the space of forms
`New.Patching.BaseLevel.formsOfLevel` attached to the base data D and the family of finite places
L. -/
@[reducible]
def FormEnd [ThePrime ℓ] [PadicIso ℓ] : Type := End ℂ (D.formsOfLevel L)
  deriving Semiring, Ring, Algebra EllAdicIntegers

end BaseLevel

end New.Patching

/-!
## Scalar action of systems and the integral Hecke algebra

For base data `D` (`New.Patching.BaseLevel`) and finitely many places `L`,
`New.Patching.BaseLevel.formsOfLevel` is the space of forms in `V.forms κ` with two properties. At
`D.places` they satisfy the level condition of `D`. Off `D.places` and its conjugates they have
principal level at `L` and maximal level elsewhere.

* The space has finite dimension and is spanned by its isotypic parts
  (`New.Patching.BaseLevel.formsOfLevel_le_of_eigensystem`), so operators can be compared there
  (`New.Patching.BaseLevel.formEnd_ext`).
* The space has only finitely many systems, and almost every place is off the level
  (`New.Patching.BaseLevel.eventually_isOffLevel`).
* `New.Patching.BaseLevel.diagOp`, `New.Patching.BaseLevel.systemAction`: a function `t` from
  systems to `PadicAlgCl ℓ` acts on the part `x` by the scalar `ιℓ.symm (t x)`.
-/

namespace New.Patching.BaseLevel

open _root_.NumberField _root_.Module _root_.Filter _root_.LinearMap _root_.Submodule _root_.GRHReadable.New.Gf _root_.DFinsupp

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {c : ℕ} {D : BaseLevel (n := n) V κ c} {J : Type} [Finite J]
  {L : J → FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

/-! ### Functions on systems as operators -/

open scoped _root_.Classical in
/-- For a function `t` from systems to `PadicAlgCl ℓ`, a chosen endomorphism of the space of forms
acting on the isotypic space of each system `x` by the scalar `ιℓ.symm (t x)`. -/
@[irreducible]
def diagOp : End ℂ (V.forms κ) :=
  DFinsupp.lsum ℕ (fun x ↦ ιℓ.symm (t x) • x.1.1.subtype) ∘ₗ
    (DFinsupp.lsum ℕ fun x : D.Eigensystem L ↦ x.1.1.subtype).leftInverse

/-! ### The Hecke algebra -/

end New.Patching.BaseLevel

/-!
## Operators at the auxiliary places

Fix base data `D : New.Patching.BaseLevel` (a type of forms at a finite set of places, a multiple
`c` of the orders of all stabilisers) and auxiliary split places `w j` given by
`Q : New.Patching.TaylorWilesPlaces`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Flip
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-- For a unit c of Ô with c̄c = −1 (hypothesis `hc`) and signs t′ = −t (hypothesis `ht`), the
change of coordinates x ↦ (1, cα/ᾱ) ε_s xᴴ ε_t, where ε_s, ε_t are the standard diagonal forms of
the signs (`New.flipCoords_apply`). On points it goes from signs t′_i s_j to signs s_j t_i. It
carries functions from signs s_j t_i to signs t′_i s_j. -/
def flipCoords : CoordChange E (.id ℂ) (homSigns t s) (homSigns s t') where
  φ := starCoordEquiv (.prodComm ..) (flipIdele c ∘ homSigns t s)
  realEquiv :=
    starCoordEquiv (.prodCongr 1 (.prodComm ..)) fun i ↦ .map (castRingHom ℂ) (homSigns t s i.2)
  finEquiv := starCoordEquiv (.prodComm ..) fun _ ↦ c.map (Ô E).subtype
  apply_adelicSum := by
    -- In the finite part the factors `star α` and `star α⁻¹` cancel.
    simp [adelicSum, val_scaleIdele_fst, val_scaleIdele_snd, ← mul_assoc, mul_comm,
      starCoordEquiv, val_flipIdele, _root_.funext_iff, Prod.ext_iff]
    grind [star_mul', star_one, α.mul_inv]
  beta_realEquiv := by
    -- Conjugation exchanges the two sums in the exponent, and `t' = -t` changes their signs.
    have key (u v : ℤˣ) (z : ℂ) : (u : ℂ) * v * ((u : ℂ) * v * z) = z := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp
    simp [ht, realHeisenberg, signMatrix, dotProduct, Finset.sum_comm (γ := a), pairSign,
      mulVec_diagonal, sum_prod_type, starCoordEquiv, key]
    have key2 (u v : ℤˣ) (p q : ℂ) :
        starRingEnd ℂ p * (v : ℂ) * (u : ℂ) * q = (u : ℂ) * v * q * starRingEnd ℂ p := by ring
    ring_nf
    simp only [key2]
    ring_nf
    simp
  vac_realEquiv := by
    have key (u : ℤˣ) (p q : ℂ) : (u : ℂ) * p * ((u : ℂ) * q) = q * p := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [mul_comm]
    simp [dotProduct, Finset.sum_comm (γ := a), realVac, starCoordEquiv, sum_prod_type, key]
  selfDualAddChar_finEquiv := by
    -- The sign from `star c * c = -1` is made up for by `selfDualAddChar_star`.
    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, ← selfDualAddChar_star, star_half, starCoordEquiv, sum_prod_type]
  dot_finEquiv := by
    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, starCoordEquiv, sum_prod_type]
  finEquiv_mem x := by
    -- Both the unit `c` and conjugation preserve `Ô E`.
    erw [Submodule.smul_mem_iff' _ c]
    simp [intVectors, stdLattice]
    grind [star_star, star_mem_Ô]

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

section KernelFlip

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.New.Gf _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Exchange

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E]
  (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

/-- The scalar matrix ū / u in the finite adelic unitary group `Gf E n` of rank n, where u is α
times the chosen idele generating 𝔪. The index type n defaults to `Unit`: a bare `𝔪.flipScalar`
is the rank-one case `𝔪.flipScalar Unit`. -/
noncomputable def Modulus.flipScalar (n := Unit) [Fintype n] [DecidableEq n] : Gf E n :=
  scalarFin n (divStar (star (𝔪.generator * α)))

end KernelFlip

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.GaloisLaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ### The scale is a unitary adele times a unit -/

variable {σ}

/-! ### Maps that scale finite translations -/

namespace Space.ScalesTranslations

variable {V : Space E n s} {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V} {f : 𝒮 V}

/-- For `R` disjoint from its conjugate, the scale `b` is a unitary adele times a unit of `Ô` that
is `1` on `R`. -/
lemma exists_eq_unitary_mul_unit (hL : V.ScalesTranslations σ b L) {R : Set (FinPlace E)}
    (hR : R.IsConjDisjoint) :
    ∃ (u : unitary (𝔸f E)) (a : (Ô E)ˣ), b = u.val * a.val ∧ idem R * a.val = idem R :=
  exists_unitary_mul_unit hR (v_eq_one_of_map_selfDualAddChar hL.map_selfDualAddChar)

end Space.ScalesTranslations

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.HolomorphicData
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.FockDualPair end GRHReadable.New.FockDualPair
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic data, functions of a level, and theta kernels modulo 𝔪 as level multipliers

This file sets up vocabulary for holomorphic automorphic functions on a unitary group over the CM
field E. It covers holomorphic data in the Fock space, adelic holomorphy, rapidly decreasing
functions of a given level, and additive characters of matrices modulo 𝔪. It also proves that
multiplication by a theta kernel `New.modKernel` preserves level N. Here the kernel's finite datum
is a function on matrices modulo 𝔪, and 𝔪 is generated by N. This needs the character `b` to have a
tame part that is trivial off the places of 𝔪.

## Main definitions and results

* `New.Rows.holomorphicData`: Fock vectors all of whose matrix coefficients on the first group are
  holomorphic of weight u. `New.Rows.prod_mem_holomorphicData` and
  `New.Rows.mem_holomorphicData_of_highestVector` give such vectors.
* `New.Rows.IsAdelicHol`: adelic functions holomorphic in the archimedean variable.
  `New.Rows.isAdelicHol_pairTheta` passes from a holomorphic vector to its theta kernel.
* `New.Rows.rapidOfLevel`: rapidly decreasing automorphic functions (members of `V.rapidFunctions`)
  of a given level. The set is closed under conjugation, and `New.Rows.mul_sum_mem_rapidOfLevel`
  treats products with linear combinations.
* `New.Rows.mul_modKernel_mem_rapidFunctions`, `New.Rows.mul_modKernel_mem_rapidOfLevel`:
  multiplying by the kernel in the first variable keeps rapid decay, and keeps the level `N` if `N`
  generates the modulus.

Notions from other files:
* `New.PairFock`: The Fock space for the signs s′_i s_j of the pair, at all infinite places.
* `New.Space`: A hermitian space over E; its automorphic functions live on the adelic group `New.G`,
  and `New.Space.IsRapid` is decay faster than every power of the height.
* `New.pairTheta`: The theta kernel θ(ω_{a,b}(g,h)f) of two hermitian spaces; `New.modKernel` is
  this kernel for the datum made of a function on matrices modulo 𝔪 and the Fock vector of a
  polynomial.
* `New.AutChar.HasWeight b e ψ`: The character b has weight e at the infinite places and tame part
  ψ, given by a character of each residue field.

## Relation to the literature

Known result: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Proves a special
case: highest vectors, such as products of leading minors, that are killed by each mixed
second derivative ∂²/∂x_{ca}∂x_{cb} with a, b of opposite signs have matrix coefficients that extend
holomorphically with an explicit weight. This hypothesis is stronger than pluriharmonic in the sense
of Kashiwara–Vergne, where only the sums over c must vanish. Source: M. Kashiwara, M. Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, Invent. Math. 44 (1978) 1–48, III 6.3,
7.2; M. G. Davidson, The harmonic representation of U(p,q) and its connection with the generalized
unit disk, Pacific J. Math. 129 (1987) 33–55.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

/-!
## Holomorphic data, adelic holomorphy, functions of a level, characters

Conventions: `New.IsHolOfWeight s o u` is holomorphy of weight u for the Borel subgroup of the order
o. `New.IsPosFirstOrder s o` says that o is injective and puts the indices of sign +1 first.
`New.realPairWeil γ e` is the real Weil representation of the pair for characters of weights γ and
e.
-/

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.Submodule _root_.Int _root_.Finset.Int _root_.GRHReadable.New.FockDualPair

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ) [Fintype n'] [DecidableEq n']
  (s' : n' → ℤˣ) (o : n → ℤ) (u : InfinitePlace E → n → ℤ) (V : Space E n s)
  (γ e : InfinitePlace E → ℤ) (a : 𝓞 E) (F : G E s → ℂ)

/-- The additive character y ↦ ψ(tr(yu)) of matrices modulo 𝔪 attached to the matrix u, with ψ
the chosen primitive additive character of O_E/𝔪. -/
def traceChar [WeilData E] {𝔪 : Modulus E} (u : Matrix n n' 𝔪.ResidueRing)
    (y : Matrix n' n 𝔪.ResidueRing) : ℂ :=
  𝔪.primAddChar (y * u).trace

variable {s}

variable {s' o u V γ e a F}

/-- For an element u of the archimedean group, the maximum over infinite places of the operator
norm of the matrix of u at that place. -/
abbrev maxOpNorm {E : Type} [Field E] [NumberField E] (u : GInf E s) : ℝ :=
  ‖fun w : InfinitePlace E ↦ ((u w).val : Matrix n n ℂ)‖

end New.Rows

/-!
## Theta kernels modulo 𝔪 as level multipliers

`modKernel S T a b 𝔪 Ψ Q` is the theta kernel of the spaces `S`, `T` and the characters `a`, `b` for
the function `Ψ` on matrices modulo `𝔪` and the Fock vector of the polynomial `Q`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.TwoEdges
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of the opposite space
V⁻ = `New.Seesaw.flipSpace V` and V''. -/
abbrev flipSum (V : Space E ι ε) (V'' : Space E ι'' ε'') : Space E (ι ⊕ ι'') (-ε ⊕ᵥ ε'') :=
  (flipSpace V).sum V''

/-- The bounded bilinear map combining data on Hom(V,V') and Hom(V',V'') into one datum on
Hom(V', V⁻ ⊕ V''), the first being carried to Hom(V', V⁻) by a scaled adjoint. -/
def arrowProduct : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V'.hom V'') →L[ℂ] 𝒮 (V'.hom (flipSum V V'')) :=
  (V'.hom (flipSum V V'')).boxProd (homSigns_sum_target signs_comp_refl) (V₂ := V'.hom V'') ∘L
    (flipCoords star_normNegOne_mul_self rfl).map (V₁ := V.hom V') (V := V'.hom (flipSpace V))

@[simp]
lemma ratCoordMatrix_flipSpace : (flipSpace V).ratCoordMatrix g.neg = V.ratCoordMatrix g := by
  simp [ratCoordMatrix_eq, ← star_mul, flipSpace_x, ← smul_eq_diagonal_mul, ← map_inv,
    ← smul_eq_mul_diagonal, Matrix.mul_assoc, ← mul_smul]

/-! ### Compatibility of the joining map with `θ`, translations and the Weil action -/

@[simp]
lemma arrowProduct_vacElem :
    arrowProduct (V.hom V').vacElem (V'.hom V'').vacElem = (V'.hom (flipSum V V'')).vacElem := by
  simp [arrowProduct]

/-! ### The joining map on finite parts -/

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Equivariant
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The character `ψ_U` and the function `𝒲_φ`

Let `Y` be a grading of the hermitian space `V` (`New.Grading`): a splitting of its basis into a
set `X` and a string of `s` vectors. It gives the Bessel group `R = U ⋊ H`
(`New.Grading.besselGroup`). Here `U` (`New.Grading.unipotent`) is the group of points whose matrix
in rational coordinates, minus `1`, raises grades, and `H` is the unitary group of the standard
definite space on `X`, embedded by `New.Grading.inclX`. Write `U^{≥2}` for the points whose matrix
minus `1` raises grades by at least `2`.

This file defines the projection `R → H` (`New.Grading.leviPart`) and the function
`ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` (`New.Grading.unipotentChar`). It shows that `ψ_U` is a character on
`U^{≥2}(𝔸)`, trivial on rational points and invariant under conjugation by `H(𝔸)`. It defines
`ψ_U`-equivariant functions on `[R]` (`New.Grading.IsEquivariant`) and the function `𝒲_φ`
(`New.Grading.sourceFn`) of an algebraic form `φ`. It shows that `𝒲_φ` is `ψ_U`-equivariant when `s`
is odd, since then `U = U^{≥2}`, and that it is the only such function with its values on `H`.

Notions from other files:
* `New.Grading.gradeOf`: the grade of a basis index, `0` on `X` and `s - 1 - 2 i` on the string
  vector `i`.
* `New.HasDegreeGe w' w d x`: the matrix `x` raises grades by at least `d`, that is `x b a = 0`
  whenever `w' b < w a + d`.
* `New.Grading.shift`: the rational endomorphism `𝔢` of `V` that sends each string vector to a
  multiple of the next one and kills `X` and the last string vector.
* `New.algFormCoeff 1 t φ`: the function `h ↦ t (conjWeylRep κ e h_∞⁻¹ (φ h_fin))` on `H(𝔸)` of an
  algebraic form `φ` and a linear functional `t` on its values.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` for sources.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix
noncomputable section
namespace New.Grading
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-! ### The factor in `H` of an element of `R = U ⋊ H` -/

/-- The factor `h ∈ H` of an element `u h` of `R = U ⋊ H`: the continuous homomorphism `R → H`
given by `New.Grading.exists_besselGroup_proj`, a retraction of `New.Grading.inclX` with kernel
`U`. -/
def leviPart : Y.besselGroup →* G E (1 : X → ℤˣ) := Y.exists_besselGroup_proj.choose

@[fun_prop]
lemma continuous_leviPart : Continuous Y.leviPart := by
  obtain ⟨h_cont, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_cont

/-! ### The character `ψ_U` -/

variable [WeilData E]

/-- The function `ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` on `G`, where `ψ` is the standard additive character,
`ȷ` is the element of the Weil data, `𝔢 = Y.shift`, and `u` stands for its matrix in rational
coordinates. -/
def unipotentChar (u : G E ε) : ℂ :=
  stdAddChar E (↑(WeilData.j / 2 : E) * (Y.shift * V.ratCoordMatrix u).trace)

omit [Fintype X] in
@[fun_prop]
lemma continuous_unipotentChar : Continuous Y.unipotentChar := by
  have h_mat : Continuous V.ratCoordMatrix := V.isEmbedding_ratCoordMatrix.continuous
  exact continuous_subtype_val.comp (continuous_stdAddChar.comp (by fun_prop))

/-! ### Equivariant functions and the function `𝒲_φ` -/

end New.Grading

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.ConstantTerm
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

namespace New.Seesaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Subtype _root_.GRHReadable.New.WeilData

variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] {t : n → ℤˣ} {t₀ : n₀ → ℤˣ} {m : Type*} {g : G E t} {g₀ : G E t₀}
  {u : unitary (𝔸 E)} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}

/-- In rational coordinates the element of the unitary group of Hom(U, V₀) given by a pair (g, g₀)
is the Kronecker product of g₀ and the transpose of g⁻¹. -/
@[simp]
lemma ratCoordMatrix_onHom :
    (U.hom V₀).ratCoordMatrix (G.onHom (g, g₀)) =
      V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by
  simp [hom, ratCoordMatrix_eq, ← mul_kronecker_mul, Matrix.mul_assoc]

end New.Seesaw

/-!
## Constant terms along maps of positive degree and the unfolded function

The graded spaces are `V = X ⊕ J_s`, `V' = X' ⊕ J_s'` (`New.Grading`). From the splitting of the
constant term on, `s' = s - 1`. An entry `(b, a)` of a map `V → V'` has degree `d b - gradeOf a`,
for weights `d` on `V'`; the transformation laws ask that the weights `d` be odd under
`Y'.stringReversal`, which sends each index to its dual index for the Gram matrix, of opposite
grade.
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

variable [CommRing R]

/-! ### Consequences of the square law -/

/-! ### The matched function of a function, and blocks of invertible matrices -/

/-- The embedding `g ↦ g ⊕ 1` of `GL b R` in `GL n R`, in the order of the basis given by `e`. -/
abbrev blockInlGL (e : b ⊕ a ≃ n) : GL b R →* GL n R :=
  (reindexGL e).toMonoidHom.comp (blockGL (R := R).comp (MonoidHom.inl (GL b R) (GL a R)))

/-- The function on `a × n` matrices that is `0` off the matrices `invLastRows e γ` (the rows `a`
of `γ⁻¹`) and has the value `χ (det γ) Ψ (firstCols e γ)` at `invLastRows e γ`, for a chosen `γ`.
The choice is immaterial if `Ψ` transforms by `χ⁻¹ ∘ det` on the right. -/
def matchOf (χ : MulChar R ℂ) (e : b ⊕ a ≃ n) (Ψ : Matrix n b R → ℂ) : Matrix a n R → ℂ :=
  extend (invLastRows e) (fun γ : GL n R ↦ χ γ.val.det * Ψ (firstCols e γ)) 0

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
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.OneExchange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One exchange, and class sums at the level of a row stabilizer

The exchange identity compares class sums of theta kernels on a definite space `E^n` with integrals
over `[U(V')]`. For `W = E^b ⊕ W'` and an invariant datum it confines the twist to the kernel of
`(V', E^b)`, two spaces of equal rank. (`E^b` is the standard definite space with basis indexed by
`b`.) If `F` is invariant under a row stabilizer, the datum is a product for `z` in the stabilizer,
and the class sum at full level unfolds to the class sum of this product at the level of the
stabilizer.

## Main definitions and results

* `New.Rows.rowStabilizer`: the invertible A with the columns of 1 off e and w · φ(A) = w.
* `New.Rows.columnDatum`: the factor that depends only on the columns e.
* `New.Rows.columnDatum_mul_ite_eq_ite_mem_rowStabilizer`: for F left invariant under
  `New.Rows.rowStabilizer`, the function χ(det z) F(z⁻¹ y), cut down to z in the stabilizer, is a
  product.
* `New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul`: from the exchange identity for matched
  data on `E^b ⊕ W'`, with the constant `c`: for an invariant datum `Ψ'`, `c` times the class sum
  of the kernel of `χ (det x'') Ψ' (x''⁻¹ x')` is the integral of the kernel of `(V', E^b)` with
  datum `χ ∘ det` times the kernel of `(V', W')` with datum `Ψ'`.
  `New.Rows.mul_stdClassSum_eq_integral_mul_modKernel` sums this over the classes of `U(E^b)`.
* `New.Rows.stdClassSum_rowStabilizer_eq`: a class sum at full level equals a class sum at the level
  of a row stabilizer, with a datum supported on matrices of a special shape.

Notions from other files:
* `New.AutChar`: an automorphic circle-valued character of U(1)(𝔸). `HasWeight` e ψ gives its
  exponents e at the infinite places and its tame parts ψ at the finite places.
* `New.modKernelStdSpace` W α β 𝔪 Ψ P g h: the theta kernel of the pair of W and the standard
  definite space, with the twisting characters α and β, the datum Ψ modulo 𝔪 and the polynomial P,
  at the adelic point g and at the point with real part 1 and finite part h.
* `New.stdLevel`: the level K₀, the stabilizer of the standard lattice.
* `New.Fock.polyVector` ε P: the Fock vector P(ζ(x)) exp(-|x|²/2), where ζ conjugates the
  coordinates of positive sign. For a pair with signs s and t, `homSigns` s t gives the products of
  the signs as those of the coordinates, and `realSigns` repeats them at every infinite place.
* `New.Modulus`: a modulus, a nonzero ideal 𝔪 of O_E prime to its complex conjugate, that is, never
  divisible by both w and w̄; `New.Modulus.ResidueRing` is the residue ring O_E/𝔪.
* `New.Exchange.IsTameFor`: `IsTameFor 𝔪 ν e χ` says that 𝔪 ≠ (1), that ν has weight e and that its
  tame part is ramified exactly at the places dividing 𝔪 and gives the character χ modulo 𝔪.
* `New.Rows.liftMod`: a chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places
  dividing 𝔪 and their conjugates.
* `New.Space` E n s: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.G` E s: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `New.Gf` E n is G_f.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`
and `New.Determinant.Exchange.ExplicitMatching` for related work.
-/

noncomputable section

/-!
## The function χ(det z) F(z⁻¹ y) on a row stabilizer as a product

`New.inclMatrix R e` is the N × r matrix whose column j is the unit vector e j.
-/

section RowStabilizer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MulAction

namespace New.Rows

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N]

/-- The columns of the square matrix z outside the image of e are those of the identity matrix. -/
abbrev FixesColsOff (e : r ↪ N) (z : Matrix N N R) : Prop :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

/-- The subgroup of the A in GL_N(R) such that (a) the columns of A outside the image of e are those
of 1, and (b) w · φ(A) = w. Condition (a) says that A fixes the projection
`1 - inclMatrix R e * (inclMatrix R e)ᵀ` under left multiplication. Condition (b) says that φ(A)
fixes w under right multiplication, hence the passage through the opposite group. -/
def rowStabilizer (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N) : Subgroup (GL N R) :=
  -- the set is the intersection of two stabilizers, for left and for right multiplication
  Subgroup.copy (s := {A : GL N R | FixesColsOff e A.1 ∧ w * A.1.map φ = w})
    (stabilizer (GL N R) (1 - inclMatrix R e * (inclMatrix R e)ᵀ) ⊓
      ((stabilizer (Matrix N N S)ᵐᵒᵖˣ w.row).comap Units.opEquiv.symm.toMonoidHom).unop.comap
        (GeneralLinearGroup.map φ))
    rfl

end New.Rows

end RowStabilizer

/-!
## Rapid decay of kernels, one exchange, and class sums at row stabilizers

`New.modKernel S T a b 𝔪 Ψ P` is the theta kernel of the pair `(S, T)` for a function `Ψ` on
matrices modulo `𝔪` and a polynomial `P`; `New.stdClassSum K` is the class sum of level `K` on the
standard definite space `stdSpace`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.SiegelTopBound
attribute [-instance] _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel's formula as an upper bound, and domination of class sums by the density at the last entry

Finite-place estimate of the filling theorem: global sums are bounded by integrals over the product
of the completions at a finite set `T` of places, stable under conjugation.

* `New.Filling.adelicFrequency`, `New.Filling.localFrequency`: passage between skew-adjoint
  frequencies at `T` and self-adjoint finite adeles, through multiplication by `-ϖ⁻¹` and `-ϖ`,
  where `ϖ = S.deltaE` generates the different.
* `New.Filling.normDensity_indicator_eq_mul`: the density of a test function that is `Ψ` at `T` and
  the indicator of the lattice off `T` splits into an integral of Gauss sums of the lattice and the
  density of `Ψ` at `T`.
* `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure`: this density is
  at most `1 + b⁻⁶` times the volume of the lattice times the integral of `Ψ` over the sphere of `β`
  at `T`.
* `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`: Siegel's formula bounds the sum of a
  step function over rational points with last entry `t` by a constant times its integral over the
  sphere of `t`.
* `New.Filling.IsFillingData.exists_step_sum_fiberPairing`: for any matrix `R`, the positive part of
  the real part of the sum of the fiber pairings against `R` is, on the top quadric, the restriction
  of a compactly supported invariant step function.
* `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`: the squared
  norms of class sums with one last entry `t` are bounded by `(1 + b⁻⁶) * S.scaledSiegelConst` times
  archimedean densities and densities at `T`, divided by the normalized mass.

The `IsFillingData` results assume `S` admissible, `S.ideleM⁻¹` integral off `T` and `F` filling
data. Conventions: `Φ v` is the embedding of the CM type at `v`. The last entry of `γ` is the
product of the last frame vector with its image under `γ`.

Notions from other files:
* `New.Floors.IntegralPlace`: A structure on `LocProd T`, the product of the completions at `T`: an
  open compact self-dual subring `R` of volume one, a character `ψ`, a trace-one element `τ`, a skew
  unit and the modulus `modulus`.
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b and ϖ, κ_v, N, `besselDegree`, the
  second moments, the number of Bessel coordinates, an index and the mass.
* `New.Filling.latticeStabilizer`: The group `K` of integral points of the finite adelic unitary
  group; `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`, the kernel of
  reduction modulo `M`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling


open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder

section

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

section Factorisation

variable (S T) in
/-- A skew frequency `b` at the places of `T`, as a self-adjoint finite adele: extend by zero and
multiply by `-ϖ⁻¹`, where `ϖ = S.deltaE` generates the different. -/
noncomputable def adelicFrequency (b : skewAdjoint (LocProd T)) : selfAdjoint (𝔸f E) :=
  ⟨(-S.deltaE.val⁻¹ : E) * adeleOfLocal T b.1, by
    simp [selfAdjoint.mem_iff, ← adeleOfLocal_star, skewAdjoint.star_val_eq,
      ← coe_star_ringOfIntegers, S.star_deltaE]⟩

variable (S T) in
/-- The part at the places of `T` of a self-adjoint finite adele, multiplied by `-ϖ`, where `ϖ =
S.deltaE` generates the different. -/
noncomputable def localFrequency (z : selfAdjoint (𝔸f E)) : skewAdjoint (LocProd T) :=
  ⟨evalPlaces T ((-S.deltaE.val : E) * z.1), by
    simp [skewAdjoint.mem_iff, star_evalPlaces, ← coe_star_ringOfIntegers, S.star_deltaE]⟩

@[fun_prop] lemma continuous_adelicFrequency : Continuous (S.adelicFrequency T) :=
  .subtype_mk (by fun_prop) _

@[fun_prop] lemma continuous_localFrequency : Continuous (S.localFrequency T) :=
  .subtype_mk (by fun_prop) _

end Factorisation

end

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleCombinations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDecidablePredNatMemSetPartnerExponents _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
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

/-- A basis matrix (the basis vectors are its columns), for `X = X' ⊕ Unit` and a string of `s`
vectors, indexed by `ι` through `e`; write `π̄ = star π` and `ā = star a`. For odd `s`: the vectors
of `X'` are unchanged, the last vector `y` of `X` is replaced by `y / π̄ + u z / (π π̄)` with `z`
the middle vector of the string, and each string vector is multiplied by `u`. For even `s`:
diagonal, `1` on `X`, `u a⁻¹` on the first half of the string and `u ā` on the second half. -/
def gradedLatticeBasis (e : (X' ⊕ Unit) ⊕ Fin s ≃ ι) (a π : Rˣ) (u : unitary R) : Matrix ι ι R :=
  reindex e e
    (fromBlocks (if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1) 0
      (of fun b : Fin s ↦
        0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0)
      (diagonal fun b : Fin s ↦
        (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)))

namespace Seesaw

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_l` is
integral (has norm at most `1`), for every prime `l` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1}
  mul_mem' hx hy l _ hl ι := by
    simpa using (mul_le_of_le_one_left (norm_nonneg _) (hx l hl ι)).trans (hy l hl ι)
  one_mem' := by simp
  add_mem' hx hy l _ hl ι := by
    grw [map_add, IsUltrametricDist.norm_add_le_max, hx l hl ι, hy l hl ι, max_self]
  zero_mem' := by simp
  neg_mem' := by simp

open scoped _root_.Classical in
/-- The element `N` of `E` factors as `π π̄` for the finite idele `π`, which is a uniformiser at the
places of `P` and a unit at all other places, and no place of `P` has its conjugate in `P`. -/
structure IsSplitSquarefree (P : Finset (FinPlace E)) (N : E) (π : (𝔸f E)ˣ) : Prop where
  /-- In the finite adeles `N = π π̄`. -/
  algebraMap_eq_mul_star : algebraMap E (𝔸f E) N = π * star (π : 𝔸f E)
  /-- The idele `π` is a uniformiser at the places of `P` and a unit at the others. -/
  v_apply (w : FinPlace E) : v ((π : 𝔸f E) w) = if w ∈ P then WithZero.exp (-1) else 1
  /-- No place of `P` has its conjugate in `P`. -/
  star_notMem : ∀ w ∈ P, star w ∉ P

end Seesaw

end New

end LatticeAndTorsionDefs

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

namespace New.Seesaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Exchange

variable {R X ι : Type _} [DecidableEq X] {s N : ℕ} [CommRing R]

/-- A form on `X ⊕ Unit` plus a string of `s` vectors, by blocks: identity on `X`; string vectors
paired antidiagonally to `1`, with `-p` in the middle; for odd `s` the vector of `Unit` has norm
`q` and pairs to `-1` with the middle vector (for even `s` it is a unit vector orthogonal to the
string). -/
def gluedGram {K : Type*} [CommRing K] (p q : K) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) K :=
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  fromBlocks (diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then q else 1)) C Cᵀ
    (of fun b c ↦ if b = c.rev then (if b = c then -p else 1) else 0)

/-- For odd `s`, the reversal `c ↦ s - 1 - c` of `Fin s` fixes exactly the middle index. -/
lemma eq_rev_iff_of_odd (hs : Odd s) (c : Fin s) : c = c.rev ↔ c = ⟨s / 2, by grind⟩ := by grind

/-- For even `s`, the reversal `c ↦ s - 1 - c` of `Fin s` has no fixed point. -/
lemma ne_rev_of_not_odd (hs : ¬ Odd s) (c : Fin s) : c ≠ c.rev := by grind

/-- A ring homomorphism carries `gluedGram p q` to the form with parameters `(f p, f q)`. -/
lemma map_gluedGram {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p q : K) :
    (gluedGram p q).map f = gluedGram (X := X) (s := s) (f p) (f q) := by
  ext ((i | i) | b) ((j | j) | c) <;> simp [gluedGram, apply_ite f, diagonal_apply]

/-- The matrices `gluedGram p 0` and `gluedGram 0 p` multiply to `1`. -/
lemma gluedGram_mul_eq_one [Fintype X] {K : Type*} [CommRing K] (p : K) :
    gluedGram (X := X) (s := s) p 0 * gluedGram 0 p = 1 := by
  -- The product is computed block by block, by cases on whether there is a middle vector; `A r`,
  -- `C` and `J r` name the blocks of `gluedGram`.
  let J (r : K) : Matrix (Fin s) (Fin s) K :=
    of fun b c ↦ if b = c.rev then (if b = c then -r else 1) else 0
  let A (r : K) : Matrix (X ⊕ Unit) (X ⊕ Unit) K :=
    diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then r else 1)
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  change fromBlocks (A 0) C Cᵀ (J p) * fromBlocks (A p) C Cᵀ (J 0) = 1
  suffices (A 0 * A p + C * Cᵀ = 1 ∧ A 0 * C + C * J 0 = 0 ∧ Cᵀ * C + J p * J 0 = 1) ∧
      Cᵀ * A p + J p * Cᵀ = 0 by
    simp only [fromBlocks_multiply, this, fromBlocks_one]
  by_cases hs : Odd s
  · constructor
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, ← ext_iff, mul_apply, one_apply, diagonal]
      grind
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, ← ext_iff, mul_apply, diagonal, ← Fin.rev_eq_iff]
      grind
  · simp [A, C, J, hs, ne_rev_of_not_odd hs, ← ext_iff, mul_apply, one_apply, diagonal]
    grind

/-- A ring homomorphism carries the graded Gram matrix with parameter `r` to the one with `f r`. -/
lemma map_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S] (f : S →+* R) (r : S) :
    (gradedGram e r).map f = gradedGram e (f r) := by
  simp [gradedGram, ← ext_iff, reindex_equiv e, apply_ite f, one_apply]

/-- The image of the graded Gram matrix `New.gradedGram e N`, with `N` a natural number, under a
ring homomorphism `f` into a star ring is hermitian. -/
lemma isHermitian_map_gradedGram_natCast (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] (f : S →+* R) :
    ((gradedGram e (N : S)).map f).IsHermitian := by
  -- The blocks are `1`, `0`, `0` and a symmetric matrix with entries fixed by `star`.
  rw [map_gradedGram, map_natCast]
  refine (isHermitian_one.fromBlocks (by simp) (.ext fun b c ↦ ?_)).submatrix e.symm
  have h_rev : c = b.rev ↔ b = c.rev := by rw [eq_comm, Fin.rev_eq_iff]
  have h_eq : c = b ↔ b = c := eq_comm
  change star (if c = b.rev then (if c = b then -(N : R) else 1) else 0) =
    if b = c.rev then (if b = c then -(N : R) else 1) else 0
  simp only [h_rev, h_eq, apply_ite star, star_neg, star_natCast, star_one, star_zero]

variable [Fintype X] [Fintype ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`; write `π̄ = star π` and
`ā = star a`. The columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors, changed as
follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of `Unit` becomes
`y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first half of the
string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`, then `Bᴴ J B`
is `gluedGram N 0`, reindexed by `e`. It agrees with `J` except that, for odd `s`, the vector of
`Unit` has norm `0` and pairs to `-1` with the middle vector. -/
lemma gram_gradedLatticeBasis_eq_gluedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] {f : S →+* R} (a : Rˣ) {π : Rˣ} (u : unitary R)
    (hN : f (N : S) = π * star (π : R)) :
    (gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f * gradedLatticeBasis e a π u =
      reindex e e (gluedGram (N : R) 0) := by
  -- The blocks of the basis are `T`, `0`, `Z`, `D`; the form is `G` on the string.
  let T : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
    if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1
  let Z : Matrix (Fin s) (X ⊕ Unit) R := of fun b : Fin s ↦
    0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0
  let D : Matrix (Fin s) (Fin s) R := diagonal fun b : Fin s ↦
    (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)
  let G : Matrix (Fin s) (Fin s) R :=
    of fun b c ↦ f (if b = c.rev then (if b = c then -(N : S) else 1) else 0)
  let C : Matrix (X ⊕ Unit) (Fin s) R := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  -- The unit `u` drops out as `ū u = 1`. For even `s` the factors `a⁻¹` and `ā` on partners in
  -- the string cancel; for odd `s` the last vector of `X ⊕ Unit` is glued, by `π π̄ = N`.
  have hu : star (u : R) * u = 1 := Unitary.coe_star_mul_self u
  have h_X : Tᴴ * T + Zᴴ * G * Z = diagonal (1 ⊕ᵥ fun _ ↦ if Odd s then 0 else 1) := by
    by_cases hs : Odd s
    · simp [T, Z, G, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff,
        mul_apply]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [T, Z, G, hs, ne_rev_of_not_odd hs, diagonal, ← ext_iff, one_apply, mul_apply]
  have h_mixed : Zᴴ * G * D = C ∧ Dᴴ * G * Z = Cᵀ := by
    by_cases hs : Odd s
    · simp [Z, D, G, C, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff, mul_apply]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [Z, C, ne_rev_of_not_odd hs, ← ext_iff, mul_apply]
  have h_string : Dᴴ * G * D =
      of fun b c ↦ if b = c.rev then (if b = c then -(N : R) else 1) else 0 := by
    simp [D, G, apply_ite star, diagonal, ← ext_iff, mul_apply]
    grind [star_mul, star_one, Units.mul_inv, map_natCast]
  have h_basis : gradedLatticeBasis e a π u = reindex e e (fromBlocks T 0 Z D) := rfl
  have h_form : (gradedGram e (N : S)).map f = reindex e e (fromBlocks 1 0 0 G) := by
    simp [gradedGram, G, ← ext_iff, reindex_equiv e, apply_ite f, one_apply]
  have h_blocks : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      fromBlocks (Tᴴ * T + Zᴴ * G * Z) (Zᴴ * G * D) (Dᴴ * G * Z) (Dᴴ * G * D) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have h_gram : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      gluedGram (N : R) 0 := by
    simp only [h_blocks, h_X, h_mixed, h_string, gluedGram, C]
  simp [h_basis, h_form, ← h_gram]

variable [DecidableEq ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`. For units `a`, `π` and a
unitary `u` of `R`, the columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors,
changed as follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of
`Unit` becomes `y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first
half of the string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`,
then `Bᴴ J B` is unimodular over every subring `O` of `R`: it is hermitian and lies in `GL(O)`. -/
lemma isUnimodular_gradedLatticeBasis_gram {s N : ℕ} (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*}
    {O : Subring R} [CommRing S] [StarRing R] {f : S →+* R} {a π : Rˣ} {u : unitary R}
    (hN : f (N : S) = π * star (π : R)) :
    IsUnimodular O ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f *
      gradedLatticeBasis e a π u) := by
  -- The Gram matrix is `gluedGram N 0`, reindexed by `e`; it and its inverse `gluedGram 0 N` have
  -- entries in `O`.
  let B : Matrix ι ι R := gradedLatticeBasis e a π u
  let J : Matrix ι ι R := (gradedGram e (N : S)).map f
  let H (p q : O) : Matrix ι ι O := reindex e e (gluedGram p q)
  have h_hermitian : (Bᴴ * J * B).IsHermitian :=
    isHermitian_conjTranspose_mul_mul B (isHermitian_map_gradedGram_natCast e f)
  have h_inv : H N 0 * H 0 N = 1 := by simp [H, gluedGram_mul_eq_one]
  have h_gram : (H N 0).map O.subtype = Bᴴ * J * B := by
    simp only [B, J, H, gram_gradedLatticeBasis_eq_gluedGram e a u hN, reindex_apply,
      ← submatrix_map, map_gluedGram, map_natCast, map_zero]
  let w : GL ι O := .mkOfMulEqOne (H N 0) (H 0 N) h_inv
  exact ⟨h_hermitian, GeneralLinearGroup.map O.subtype w, ⟨w, rfl⟩, h_gram⟩

/-- The signs on a string of `s` vectors: `-1` at the first `⌊(s + 1) / 2⌋` indices and `1` at
the others. -/
def stringSign (s : ℕ) (b : Fin s) : ℤˣ := if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- A complex frame for a string of `s` vectors `e_b`, with `σ = stringSign s`. Column `b` is
`(σ b • e_b + e_{s - 1 - b}) / √2`. At the middle index `b = s - 1 - b` these two terms cancel,
as `σ b = -1`, and `e_b / √N` is added. -/
def stringFrame (s N : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun a b : Fin s ↦
    (if a = b then ((stringSign s b / √2 : ℝ) : ℂ) else 0) +
      if a = b.rev then ((√2⁻¹ + if a = b then √N⁻¹ else 0 : ℝ) : ℂ) else 0

/-- On a string of `s` vectors `e_b`, take the form that pairs `e_b` and `e_{s - 1 - b}` to `1`, or
to `-N` if they are equal, with `N` a positive integer. Let `σ = stringSign s` be `-1` at the first
`⌊(s + 1) / 2⌋` indices and `1` at the others. The frame `stringFrame s N` has column `b` equal to
`(σ b • e_b + e_{s - 1 - b}) / √2`, or to `e_b / √N` if `b = s - 1 - b`. Its Gram matrix is the
diagonal matrix `New.signMatrix σ` of the signs `σ b`. -/
lemma gram_stringFrame_eq_signMatrix {s N : ℕ} (hN : 0 < N) :
    (stringFrame s N)ᴴ *
        (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -(N : ℂ) else 1) else 0) *
        stringFrame s N =
      signMatrix (stringSign s) := by
  -- Away from the middle, columns `a` and `a.rev` span a hyperbolic plane, are orthogonal as their
  -- signs are opposite, and have norms `± 1`; the middle column has norm `-N / N = -1`.
  let σ (b : Fin s) : ℂ := stringSign s b
  let t : ℂ := (√2⁻¹ : ℝ)
  let r : ℂ := (√N⁻¹ : ℝ)
  have ht : t * t = 2⁻¹ := by simp [t, ← mul_inv, ← Complex.ofReal_mul]
  have hr : r * r * N = 1 := by simp [r, ← mul_inv, ← Complex.ofReal_mul, hN.ne']
  have hσ_mid (a : Fin s) (ha : a = a.rev) : σ a = -1 := by
    have h_lt : (a : ℕ) < (s + 1) / 2 := by grind
    simp [σ, stringSign, h_lt]
  have hσ_rev (a : Fin s) (ha : a ≠ a.rev) : σ a * σ a.rev = -1 := by
    have h_iff : (a.rev : ℕ) < (s + 1) / 2 ↔ ¬ (a : ℕ) < (s + 1) / 2 := by grind
    simp only [σ, stringSign, h_iff]
    by_cases h_lt : (a : ℕ) < (s + 1) / 2 <;> simp [h_lt]
  have h_col_mid (b : Fin s) (hb : b = b.rev) (i : Fin s) :
      stringFrame s N i b = if i = b then r else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, ← hb, hi, r, σ, hσ_mid b hb, neg_div]
  have h_col (b : Fin s) (hb : b ≠ b.rev) (i : Fin s) :
      stringFrame s N i b = (if i = b then σ b * t else 0) + if i = b.rev then t else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, hb, hi, t, σ, div_eq_mul_inv]
  have h_star (i b : Fin s) : star (stringFrame s N i b) = stringFrame s N i b := by
    simp [stringFrame, apply_ite star]
  ext a b
  suffices h_entry : ∑ i : Fin s, stringFrame s N i a *
      ((if i = i.rev then -(N : ℂ) else 1) * stringFrame s N i.rev b) = if a = b then σ a else 0 by
    rw [Matrix.mul_assoc]
    simpa [mul_apply, h_star, signMatrix, diagonal_apply, ← Fin.rev_eq_iff] using h_entry
  by_cases ha : a = a.rev
  · simp only [h_col_mid a ha, ite_mul, zero_mul, Fintype.sum_ite_eq', ← ha, hσ_mid a ha]
    by_cases hb : b = b.rev
    · -- Both columns are the middle one, and `r * (-N * r) = -1` by `hr`.
      rw [h_col_mid b hb]
      grind
    · -- Column `b` vanishes at the middle index.
      rw [h_col b hb]
      grind
  · simp only [h_col a ha, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq',
      Fin.rev_rev]
    by_cases hb : b = b.rev
    · -- The middle column vanishes at `a` and `a.rev`.
      simp only [h_col_mid b hb]
      grind
    · -- The entry is `2 * σ a * t * t = σ a` if `b = a` (`ht`), `(σ a * σ b + 1) * t * t = 0` if
      -- `b = a.rev` (`hσ_rev`), and `0` otherwise.
      simp only [h_col b hb]
      grind

/-- For `N = 1` the frame `stringFrame s N` is unitary. -/
lemma conjTranspose_stringFrame_one_mul_self : (stringFrame s 1)ᴴ * stringFrame s 1 = 1 := by
  ext a b
  simp [stringFrame, stringSign, mul_add, apply_ite star, one_apply, mul_apply,
    Finset.sum_add_distrib]
  split_ifs <;> first | lia | (norm_cast; grind)

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`, and let `N` be a positive integer.
Let `J` be the image under `φ` of `New.gradedGram e N`, the form that is the identity on `X ⊕ Unit`
and pairs string vectors `b` and `s - 1 - b` to `1`, or to `-N` if they are equal. If exactly
`⌊(s + 1) / 2⌋` of the signs `ε i` are `-1`, then `yᴴ J y = diag(ε)` (`New.signMatrix ε`) for some
complex matrix `y`, which is unitary if `N = 1`. -/
lemma exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    (φ : R →+* ℂ) (hN : 0 < N) {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    ∃ y : Matrix ι ι ℂ, yᴴ * (gradedGram e (N : R)).map φ * y = signMatrix ε ∧
      (N = 1 → yᴴ * y = 1) := by
  -- Up to a bijection `f` of the indices the signs are `1` on `X ⊕ Unit` and `stringSign s` on
  -- the string. The frame is the identity on `X ⊕ Unit` and `stringFrame s N` on the string.
  let σ : (X ⊕ Unit) ⊕ Fin s → ℤˣ := 1 ⊕ᵥ stringSign s
  have h_card : negCount σ = (s + 1) / 2 := by
    rw [negCount_sumElim]
    simp [stringSign, negCount, card_fin_lt_of_le (show (s + 1) / 2 ≤ s by lia)]
  obtain ⟨f, rfl⟩ : ∃ f : ι ≃ (X ⊕ Unit) ⊕ Fin s, σ ∘ f = ε :=
    exists_equiv_comp_eq_of_negCount_eq (card_congr e.symm) (hε.trans h_card.symm)
  refine ⟨gradedBlocks e f.symm 1 (stringFrame s N), ?_, fun hN1 ↦ ?_⟩
  · rw [map_gradedGram, map_natCast, gradedGram]
    simp [σ, fromBlocks_conjTranspose, fromBlocks_multiply, gram_stringFrame_eq_signMatrix hN,
      signMatrix, ← ext_iff, reindex_equiv f.symm, diagonal_apply, one_apply]
  · simp [hN1, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_stringFrame_one_mul_self]

end New.Seesaw

/-! ## Integrality away from q and above a prime l -/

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

end
end GRHReadable
end


