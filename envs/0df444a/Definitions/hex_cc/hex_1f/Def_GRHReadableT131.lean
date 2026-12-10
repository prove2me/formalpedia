-- Prove2me | Definitions.hex_cc.hex_1f.Def_GRHReadableT131
-- name    : GRHReadableT131
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:40:04.285772+00:00
-- url     : https://prove2.me/theorems/cc1ff069-57c0-56c4-9e79-174736314091
-- title:
--   Definitions bundle GRHReadableT131 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 44 declarations of that development: 1 definition and 43 theorems. The definitions and types are `GRHReadable.New.Orbital.offOrbitIntegral`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.FormalDegree`, `Lib.DiscreteSeries.Character.OpenOrbitIntegral`, `New.Spanning.Bessel.LargeFunction`, `New.Spanning.Bessel.SchurBound`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Gains`, `New.Spanning.Frames.RealBandLimits`, `New.Spanning.Frames.RealShells`.
--
--   **Imports.** It imports the bundles `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111`, `GRHReadableT112` and `GRHReadableT113` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT148` and `GRHReadableT149`; the proof of `GRHReadable.New.Filling.IsFillingData.norm_floorForm_div_massRatio_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_0c.hex_18.Def_GRHReadableT111
import Definitions.hex_a9.hex_07.Def_GRHReadableT112
import Definitions.hex_f0.hex_71.Def_GRHReadableT113

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.OpenOrbitIntegral
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Orbital integrals of discrete series coefficients and Weyl characters of U(n)

This file begins the computation of the orbital integrals of the discrete series coefficient
`New.HCParam.dsCoeff l` of `G = U(diag ε)` over the compact torus. Here `l = 2λ` is the parameter,
and `ε` is implicit in its type. If `l` has a gap then, at a point `x` of the torus with
`diag ε * x` accretive (`A` accretive: `A + Aᴴ` positive definite), the orbital integral is, up to a
constant of modulus one, a multiple of Weyl's character of `U(n)` of highest weight `λ - ρ`, minus
an error given by an integral over the unitary matrices outside the open orbit `G B`. Here `B` is
the group of invertible matrices that are upper triangular for `l`, that is, `b i j = 0` whenever
`l j < l i`; they are lower triangular when the coordinates are listed with `λ` decreasing. If `o`
reverses the order of `l`, the error is small at `diag(t ^ o i)` for small `t = 2⁻¹ ^ s`, so a
Laurent polynomial that is a multiple of it has no monomial of low level.

## Main definitions and results

* `New.le_norm_weightMinors_twoPowDiagConj`: for unitary `u`, if `f` decreases along `l` by steps of
  at least `|m|` and `h ≤ |l i - l j|`, a lower bound for `New.weightMinors l` at `u* diag(2^f) u`
  by its value at `diag(2^f)` and the entry `u i j`.
* `New.Orbital.orbital_eq_char_sub_offOrbitIntegral`: the formula for the orbital integral described
  above, with the error `New.Orbital.offOrbitIntegral`.
* `New.Orbital.coeff_eq_zero_of_low_level`: if `l` has a gap and `o` reverses its order, a Laurent
  polynomial that is a multiple of this error has no monomial of low level, by the bound
  `New.Orbital.exists_norm_offOrbitIntegral_le`.

Notions from other files:
* `New.HCParam.HasGap`: `l = 2λ` has distinct entries of the parity of `card n - 1`, and those of
  `λ` with different signs `ε` differ by at least `h`.
* `New.paramAddRho`: The integer vector `λ + ρ`, for ρ the half sum of the roots positive for `l`.
* `New.HCParam.dsCoeff`: The function c_λ on complex matrices given by Flensted-Jensen's integral
  `New.HCParam.flenstedJensen`; on K = U(diag ε) ∩ U(n) it is m_Λ with Λ = λ + ρ − 2ρ_c.
* `New.diagTorus`: For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as
  an element of U(diag ε); `New.diagTorusK x` is diag(x) as an element of `maxCompactU 1`, which is
  U(n).
* `New.Orbital.torusEval`: For a tuple x of unit complex numbers, the algebra homomorphism from
  Laurent polynomials to ℂ sending the monomial of exponent ν to ∏ x_a^{ν_a}.

## Relation to the literature

This is part of the known computation of the discrete series character on the compact Cartan
subgroup by orbital integrals, see `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Principal minors of conjugated diagonal matrices

Conventions: `New.weightMinors l g` is the product over `t ∈ ℤ` of the principal minors
`New.principalMinor` of `g` on `{i | t ≤ l i}`, those with `t ≤ 0` divided by `det g`.
-/

section SectorBound

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.ComplexOrder

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n] (u : GL n ℂ) (f : n → ℤ)

/-- For every invertible `u`, the matrix `u* diag(2^f) u` is positive semidefinite. -/
lemma posSemidef_twoPowDiagConj : (twoPowDiagConj u f).PosSemidef := by
  simp [zpow_nonneg, PosSemidef.conjTranspose_mul_mul_same]

/-- The norms of the principal minors of `u* diag(2^f) u` increase with the exponents `f`. -/
lemma norm_principalMinor_twoPowDiagConj_mono {f g : n → ℤ} (hfg : f ≤ g) (p : n → Prop)
    [DecidablePred p] :
    ‖principalMinor (twoPowDiagConj u f) p‖ ≤ ‖principalMinor (twoPowDiagConj u g) p‖ := by
  have h_diff : (twoPowDiagConj u g - twoPowDiagConj u f).PosSemidef := by
    simp [← sub_mul, ← mul_sub, hfg _, PosSemidef.conjTranspose_mul_mul_same]
  exact norm_det_le_norm_det_of_posSemidef ((posSemidef_twoPowDiagConj u f).submatrix _)
    (h_diff.submatrix _)

/-- For unitary `u`, the determinant of `u* diag(2^f) u` is that of `diag(2^f)`. -/
lemma det_twoPowDiagConj (hu : uᴴ = u.val⁻¹) :
    (twoPowDiagConj u f).det = (twoPowDiagConj 1 f).det := by
  simp [hu, det_conj', -det_mul]

/-- For unitary `u`, the inverse of `u* diag(2^f) u` is `u* diag(2^(-f)) u`. -/
lemma inv_twoPowDiagConj (hu : uᴴ = u.val⁻¹) :
    (twoPowDiagConj u f)⁻¹ = twoPowDiagConj u (-f) :=
  inv_eq_left_inv (by simp [mul_assoc, hu, ← mul_assoc (diagonal _), zpow_ne_zero])

lemma det_twoPowDiagConj_ne_zero : (twoPowDiagConj u f).det ≠ 0 := by
  simp [GeneralLinearGroup.det_ne_zero, prod_eq_zero_iff, zpow_ne_zero]

end New

end SectorBound

/-!
## The orbital integral as a Weyl character minus an off-orbit error

The level of an exponent `γ` for `o : n → ℤ` is `o ⬝ᵥ γ`.
-/

section OrbitalOpenOrbit

namespace New.Orbital

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Filter _root_.AddMonoidAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam (n := n) ε} {h : ℕ}

/-- For `l = 2λ` and `J = diag ε`, the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over
the `k` in `U(n)` outside `New.openOrbit ε l` (the open orbit `G B`), for the Haar
measure of mass one, where `m` is `New.weightMinors`. -/
noncomputable def offOrbitIntegral (l : HCParam (n := n) ε) (A : Matrix n n ℂ) : ℂ :=
  ∫ k : USign (1 : n → ℤˣ) in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε l}ᶜ,
    weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k) /
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * A * k)

attribute [local fun_prop] AnalyticAt.fun_zpow

/-- The integral `offOrbitIntegral l A` over the unitary matrices outside the open orbit is
complex analytic in the matrix `A` at every accretive `A` (one with `A + Aᴴ` positive definite). -/
lemma analyticAt_offOrbitIntegral {A : Matrix n n ℂ} (hA : A.IsAccretive) :
    AnalyticAt ℂ (offOrbitIntegral l) A := by
  refine (isAnalyticFamily_of_differentiable ?_).analyticAt_integral _
  -- the integrand is continuous in `k` and differentiable in `z`, as `z` near `A` is accretive
  filter_upwards [hA.setOf_mem_nhds] with z (hz : z.IsAccretive) k
  constructor <;> fun_prop (disch := simp [hz, GeneralLinearGroup.det_ne_zero,
    IsHermitianInvolution.det_ne_zero, IsAccretive.det_ne_zero])

/-- Let `P`, `Q` be Laurent polynomials with `P(x) = Q(x) * offOrbitIntegral l (J x)` at the points
`x` of the torus with `J x` accretive, where `J = signMatrix ε`, evaluation at `x` is `torusEval x`,
and `offOrbitIntegral l A` is the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over the
`k ∈ U(n)` outside `openOrbit ε l`, with `l = 2λ`, `ρ` the half sum of roots positive for `l`, and
`m = weightMinors`. Then for real `z > 0` (written `0 < z` in the order of `ℂ`) and every integer
vector `f`, this identity holds at `x = ε * z ^ f`, by analytic continuation from `|z| = 1`. At that
point `J x = diag (z ^ f)`, and `weightMinors γ J` is the monomial of exponent `γ` at `ε`. -/
lemma eq_mul_offOrbitIntegral_of_pos {P Q : ℂ[n → ℤ]}
    (hP : ∀ x : n → Circle, (signMatrix ε * diagTorus ε x).IsAccretive →
      torusEval x P = torusEval x Q * offOrbitIntegral l (signMatrix ε * diagTorus ε x))
    (f : n → ℤ) {z : ℂ} (hz : 0 < z) :
    ∑ γ ∈ P.coeff.support, P.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ) =
      (∑ γ ∈ Q.coeff.support, Q.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ)) *
        offOrbitIntegral l (diagonal fun i : n ↦ z ^ f i) := by
  -- `T R z` is the value of `R` at `x = ε * z ^ f`, and `D z = signMatrix ε * x`
  let T (R : ℂ[n → ℤ]) (z : ℂ) : ℂ :=
    ∑ γ ∈ R.coeff.support, R.coeff γ * weightMinors γ (signMatrix ε) * z ^ (f ⬝ᵥ γ)
  let D (z : ℂ) : Matrix n n ℂ := diagonal (z ^ f ·)
  have D_acc {z : ℂ} (hz : 0 < z) : (D z).IsAccretive :=
    (PosDef.diagonal fun _ ↦ zpow_pos hz _).isAccretive
  have on_circle (θ : ℝ) (hθ : (D (circleMap 0 1 θ)).IsAccretive) : T P (circleMap 0 1 θ) =
      T Q (circleMap 0 1 θ) * offOrbitIntegral l (D (circleMap 0 1 θ)) := by
    let x : n → Circle := fun i ↦
      ⟨ε i * circleMap 0 1 θ ^ f i, by simp [Submonoid.unitSphere, abs_unit_intCast]⟩
    have hD : signMatrix ε * diagTorus ε x = D (circleMap 0 1 θ) := by
      simp [x, D, signMatrix, diagTorus, ← mul_assoc, ← Int.cast_mul]
    have eval_eq (R : ℂ[n → ℤ]) : torusEval x R = T R (circleMap 0 1 θ) := by
      simp [x, T, torusEval, signMatrix, dotProduct, lift_apply', mul_assoc, mul_zpow,
        prod_mul_distrib, Finsupp.sum, zpow_sum_of_ne_zero, _root_.zpow_mul]
    simpa only [eval_eq, hD] using hP x (by rwa [hD])
  have h_start : 0 < circleMap 0 1 0 := by simp [circleMap]
  have D_cont : ContinuousWithinAt (D ∘ circleMap 0 1) {0}ᶜ 0 := by fun_prop (disch := simp)
  have acc_near : ∀ᶠ θ : ℝ in nhdsWithin 0 {0}ᶜ, (D (circleMap 0 1 θ)).IsAccretive :=
    D_cont.tendsto.eventually (D_acc h_start).setOf_mem_nhds
  -- the circle tends to `1` without meeting it, as its derivative there is not zero
  have near_one : ∃ᶠ z : ℂ in nhdsWithin (circleMap 0 1 0) {circleMap 0 1 0}ᶜ,
      T P z = T Q z * offOrbitIntegral l (D z) :=
    ((hasDerivAt_circleMap 0 1 0).tendsto_nhdsNE (by simp)).frequently
      (acc_near.frequently.mono on_circle)
  have T_an (R : ℂ[n → ℤ]) : AnalyticOnNhd ℂ (T R) (Set.Ioi 0) := fun z (hz : 0 < z) ↦ by
    fun_prop (disch := simp [hz.ne'])
  have D_an {z : ℂ} (hz : 0 < z) : AnalyticAt ℂ D z :=
    ((diagonalLinearMap n ℂ ℂ).toContinuousLinearMap.analyticAt _).comp
      (f := fun z i ↦ z ^ f i) (.pi (by fun_prop (disch := simp [hz.ne'])))
  have rhs_an : AnalyticOnNhd ℂ (fun z ↦ T Q z * offOrbitIntegral l (D z)) (Set.Ioi 0) :=
    fun z hz ↦ (T_an Q z hz).mul ((analyticAt_offOrbitIntegral (D_acc hz)).comp (D_an hz))
  exact (T_an P).eqOn_of_preconnected_of_frequently_eq rhs_an (convex_Ioi _).isPreconnected
    h_start near_one hz

end New.Orbital

end OrbitalOpenOrbit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.FormalDegree
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra's formula for formal degrees and stable orbital integrals

`New.Orbital.formalDegree_eq_weylDimensionPoly` is Harish-Chandra's formula for the formal degree of
a discrete series of `G = U(diag ε)`, and `New.Orbital.neg_one_pow_mul_sum_integral_dsKernel` gives
the stable sum of the orbital integrals of `New.HCParam.dsKernel` over the compact torus, both for a
parameter `l = 2λ` of gap `500 n³ + 10 n⁵`; `New.Orbital.harish_chandra_degree_and_orbital` states
the two together. By `New.Orbital.exists_laurent_orbital_integral` the orbital integral times a
product of roots is a Laurent polynomial; it is identified by comparing monomials of low level
(`New.Orbital.orbital_eq_char_sub_offOrbitIntegral`, `New.Orbital.coeff_eq_zero_of_low_level`).
The formal degree, with its constant, is read off from one coefficient in this comparison. The
orbital integrals converge absolutely by `New.Orbital.integrable_dsCoeff_conj`.

Conventions: `New.HCParam.rootProd l r` is the product of `x_a - x_b` over the pairs with
`r (ε a) (ε b)` and `l b < l a`, and `New.HCParam.lowerCount l r a` counts these `b`;
`New.Orbital.alternant ε κ` is the alternant over the permutations that preserve the signs `ε`;
`New.Orbital.torusEval x` evaluates a Laurent polynomial at a point `x` of the torus.

Notions from other files:
* `New.Orbital.oppositePairs`: The finite set of pairs of indices (a,b) with ε_a = +1 and ε_b = −1.
* `New.weylDimensionPoly`: The product of `λ i - λ j` over the pairs with `λ j < λ i`, divided by
  `∏_{i < card n} i!`, for `l = 2λ`.
* `New.HCParam.formalDegree`: For signs ε and l=2λ, the reciprocal of the integral over U(diag ε) of
  the squared modulus of the matrix coefficient `l.dsCoeff`, for the compact dual measure.
* `New.HCParam.kTypeChar`: `l.compactForm.lowestKType.kTypeChar` is the character of U(n) of
  highest weight λ − ρ.
* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: l=2λ has distinct entries ≡ n−1 mod 2, and
  |λ_i−λ_j| ≥ h whenever ε_i ≠ ε_j; `HasLargeGap A` is the gap h = 500n³+A.

## Relation to the literature

Known result: Discrete series character on the compact Cartan via orbital integrals, and formal
degree. This is done only for U(p,q), for parameters of gap 500n³+10n⁵ and for the explicit
coefficient of the lowest K-type. It gives the formal degree, and the stable sum of elliptic orbital
integrals as a multiple of the conjugate of Weyl's character of the compact form, both exact in the
compact dual measure. Source:
Harish-Chandra, Discrete series for semisimple Lie groups II: explicit determination of the
characters, Acta Math. 116 (1966), Thm 16 (with part I, Acta Math. 113 (1965), Thm 3); Knapp,
Representation Theory of Semisimple Groups (1986), Thm 12.7.
-/

namespace New.Orbital

open _root_.GRHReadable.Finset _root_.Finset _root_.AddMonoidAlgebra _root_.Equiv _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.HCParam

variable {n : Type _} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Let `l` have gap `500 n³ + 10 n⁵`, let `2 κ = l + n - 1` and let `N = 4 n²`. Then
`κ + N • (-l).lowerCount Ne` keeps the order of `l`. -/
lemma add_smul_lowerCount_lt [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {κ : n → ℤ}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ))
    (two_κ : ∀ a : n, l a + card n - 1 = 2 * κ a) (i j : n) (lt : l j < l i) :
    (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) j <
      (κ + (4 * card n ^ 2) • (-l).lowerCount Ne) i := by
  have gap (i j : n) (ne : ε i ≠ ε j) :
      2 * (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) ≤ |l i - l j| := hgap.gap i j ne
  set N : ℕ := 4 * card n ^ 2
  simp only [lowerCount, Pi.add_apply, Pi.neg_apply, neg_lt_neg_iff, nsmul_eq_mul,
    Pi.mul_apply, Pi.natCast_apply]
  -- Either `κ` drops by more than `N n`, which bounds the change of the second term, or by the gap
  -- all indices from `j` to `i` have the same sign, so the count at `j` is at most that at `i`.
  by_cases h_drop : N * card n < κ i - κ j
  · grw [card_le_univ]
    lia
  · have same_sign (a : n) (ha : l j ≤ l a) (ha' : l a ≤ l i) : ε a = ε i := by
      grind [gap a i, gap a j, two_κ i, two_κ j]
    refine add_lt_add_of_lt_of_le (by grind [two_κ i, two_κ j]) ?_
    gcongr 3
    grind

lemma coeff_alternant_self (ε : n → ℤˣ) {κ : n → ℤ} (hκ : κ.Injective) :
    (alternant ε κ).coeff κ = 1 := by
  rw [alternant_apply, Fintype.sum_eq_single 1 fun w hw ↦
    ite_eq_right fun ⟨_, h_eq⟩ ↦ hw (Perm.ext fun a ↦ hκ (congrFun h_eq a))]
  simp

end New.Orbital
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.LargeFunction
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel systems of discrete series type and a Bessel function large at a point

Given a unitary frame that diagonalises the form `New.Shape.J₁`,
`New.Filling.IsDiscreteSeriesBessel` ties an abstract Bessel system `New.BesselSystem` to a discrete
series parameter `l` and a weight `kw` of the subgroup `H = U(X₀)`. Let `𝖴` be the unipotent group
`New.Shape.Form.besselU` and let `R = 𝖴 H` be the Bessel group, realised as the subgroup
`New.Shape.besselGraph` of `G₁ × H`. There is a point `x` of bounded size at which the period of a
discrete series coefficient over `R` is large. For a parameter of large gap, the average of the
coefficient over `R` converges absolutely (`integrable_besselIntegrand`). It is a Bessel function
(`isBesselFunction_besselAverage`) that the kernel of the discrete series reproduces
(`convolve_besselAverage`).

## Main definitions and results

* `New.DiscreteSeries.UnitarySignFrame`: a unitary frame taking `J₁` to the diagonal matrix of signs
  `ε`.
* `New.Filling.IsDiscreteSeriesBessel`: the Bessel system has type `(l, kw)`.
* `New.DiscreteSeries.IsSteep.exists_stationary_point`: a point `x` of bounded length at which the
  period over `R` is large. It carries the stationary position of `U(X₀)` to the standard frame.

Notions from other files:
* `New.Shape.G₁`: the unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on X₀ = ℂ^κ, and one vector z with h(z, z) = −1. Its Gram matrix is
  `splitGram ϱ (middleGram κ 1)`, indexed by `New.Shape.BesselIndex`. Here n = ϱ + 1, k = |κ| and
  r is the dimension of the whole space.
* `New.Shape.besselGraph`: the Bessel group `R = 𝖴 H`, stored as the pairs of an element of G₁ and
  its image in H, with the measure `du dh`.
* `New.simpleRootSum`: the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
* `New.besselLength`: for y in G₁, the infimum of ‖s y‖ + 1 over s in R; it is the length of y.
* `New.HCParam.HasLargeGap l A`: for `l = 2λ` with N coordinates, the entries are distinct, of the
  parity of N − 1, and entries of `λ` at coordinates of opposite sign are 500 N³ + A apart or more.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work. See
`Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

noncomputable section

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Filling _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

namespace DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- The measure on `R` unfolds 𝖴∖G₁ to G₁: for measurable `f ≥ 0`, the integral of `f (x s y)` over
`s` in `R` and then over `y` in G₁ for `besselQuotMeasure`, which computes integrals over 𝖴∖G₁,
is the integral of `f` over G₁. -/
lemma lintegral_unfold_besselGraphMeasure {x : 𝔰.G₁} (f : 𝔰.G₁ → ENNReal) (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g = ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
      f (x * (s.val.fst * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  -- Write `s = k * u` with `k` in `H` and `u` in `𝖴`. The integrals over `u` and `y` unfold to one
  -- over the whole group, where left invariance removes `x * k`; and `H` has total mass `1`.
  have h_orbit :
      ∫⁻ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f (x * (embedH k * (u.val * y))) ∂volume ∂𝔰.besselHaar ∂besselQuotMeasure =
        ∫⁻ g : 𝔰.G₁, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (x * (embedH k * g)) :=
    lintegral_orbitMeasure_lintegral
      (f := fun g : 𝔰.G₁ ↦ ∫⁻ k, f (x * (embedH k * g))) (by fun_prop)
  simp (disch := fun_prop) only [Shape.besselGraphMeasure, lintegral_map, lintegral_prod,
    Shape.besselGraphChart_apply_coe, mul_assoc]
  rw [h_orbit, lintegral_lintegral_swap (by fun_prop)]
  simp [← mul_assoc, lintegral_mul_left_eq_self]

end DiscreteSeries

end New

/-! ## The Bessel integral -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.SchurBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schur's bound for a Bessel function and its derivatives

Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap and `c_λ` the coefficient `dsCoeff`
on `U(diag ε)` of its discrete series; the same letter stands for its pullback
`New.HCParam.dsCoeffInFrame` to `G₁` by the frame. Let `deg` be the formal degree
`New.HCParam.formalDegree`. Write `(F * k) y = ∫ k a⁻¹ • F (y a)` and `e = deg · c_λ`; as
`e a⁻¹ = deg · conj (c_λ a)`, the condition `F * e = F` says that `F` is fixed by the idempotent of
the discrete series. Such a bounded function has right derivatives of all orders, and they are
convolutions with kernels of controlled norm. Schur's bound in `L²(𝖴 ∖ G₁)` follows, `𝖴` being the
unipotent group `besselU`.

Notions from other files:
* `l : New.HCParam ε` is twice a Harish-Chandra parameter; `HasLargeGap A` bounds its gaps below.
* `p : UnitarySignFrame 𝔰 ε` is a unitary frame in which the form of `G₁` is `diag ε`.
* `frameEquiv : G₁ ≃ₜ* U(diag ε)` is conjugation by the frame.
* `Bumps ε` are the smooth compactly supported functions on `U(diag ε)`; `smear f` sends a bump `β`
  to the convolution of the continuous function `f` with `β`.
* `bumpDeriv` is the action of matrices on bumps by differentiation, `adTwist g` precomposes it with
  conjugation by `g`, and `word w` applies the action of the matrix units of the word `w`.
* `New.IsBesselFunction rep F`: `F` is bounded, measurable and transforms by a character under
  `besselU` and by `rep` under `U(κ)`.
* `𝔰.r` is the number of indices `BesselIndex` of `G₁`, and `𝔰.n` is one more than the number of
  hyperbolic planes of the shape `𝔰`.
* `RealPlace.HasSchurBound F rep B C`: `F` has right derivatives of all orders that are again Bessel
  functions, those of order `s ≤ 2 n ^ 2` satisfying Schur's `L²` bound with `B ^ (2 s) C`.
* `besselQuotMeasure` is the measure on `G₁` that represents integration over `besselU ∖ G₁`.

## Relation to the literature

Known result: Smoothness and Schur's orthogonality relations for vectors of a discrete series
representation (Harish-Chandra).
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.CStarRing _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.DiscreteSeries _root_.InnerProductSpace

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε]

section Kernels

variable {l : HCParam ε} {A L : ℕ}

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ = l.dsCoeffInFrame` the
coefficient on `G₁` of its discrete series and `deg = l.formalDegree` the formal degree. Then
`deg · c_λ` is bounded and measurable. -/
lemma isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame (h_gap : l.HasLargeGap A) :
    IsBoundedMeasurable fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g := by
  refine .of_continuous ⟨_, fun g ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_dsCoeff_le_one h_gap _) (norm_nonneg _))⟩
      (isIdempotentKernel_dsCoeffInFrame h_gap).continuous

/-- For the unitary frame `p`, each matrix unit `Matrix.single i j 1` conjugated by it,
`p.matrix⁻¹ * Matrix.single i j 1 * p.matrix`, has norm one. -/
lemma norm_frame_conj_single (i j : 𝔰.BesselIndex) :
    ‖p.matrix⁻¹.val * Matrix.single i j (1 : ℂ) * p.matrix.val‖ = 1 := by
  rw [Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem p.mem_unitary),
    norm_mul_mem_unitary _ p.mem_unitary,
    norm_mem_unitary_mul _ (Unitary.star_mem p.mem_unitary)]
  simp [l2_opNorm_single]

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter with `l.HasLargeGap A` (gap `500 r³ + A`) and
entries bounded by `L`. Let `β` be a bump function whose convolution (`smear`) with `c_λ` is `c_λ`,
the generator of `U(𝔤) c_λ = l.DsModule`. Let `w` be a word of length `s` in the matrix units,
acting through `adTwist p.matrix⁻¹`. The convolution of `c_λ` with the derivative of `β` along `w`
is a vector `x` of step `s` of the filtration of `U(𝔤) c_λ`, with
`‖x‖ ≤ ((r + 1) ^ 4 (L + r + 1 + s)) ^ s`. Here `r = 𝔰.r` is the size of the matrices, and `‖x‖` is
the `L²` norm of `x` times the square root of the formal degree. -/
lemma exists_mem_filtration_smear_word (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {β : Bumps ε}
    (hβ : (smear l.dsCoeffSmooth.val) β = (l.dsGenerator : USign ε → ℂ))
    (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
    ∃ x ∈ l.dsAction.filtration ε l.dsGenerator w.length,
      ‖x‖ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ w.length ∧
      (smear l.dsCoeffSmooth.val) ((bumpDeriv.adTwist p.matrix⁻¹).word w β) =
        (x : USign ε → ℂ) := by
  -- A matrix of norm one moves step `s` of the filtration to step `s + 1` and multiplies the norm
  -- by at most `(r + 1) ^ 4 (L + r + 1 + s)`, since `L + r` bounds the lowest `K`-type.
  induction w with
  | nil => exact ⟨_, GlModule.self_mem_filtration, h_gap.norm_dsGenerator.le, hβ⟩
  | cons q w ih =>
    obtain ⟨x, x_mem, x_le, x_eq⟩ := ih
    -- Apply the conjugated matrix unit of the first letter of the word to `x`.
    let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := p.matrix⁻¹.val * .single q.1 q.2 1 * p.matrix
    obtain ⟨step_mem,
      (step_le : ‖l.dsAction M x‖ ≤ (𝔰.r + 1) ^ 4 * ((L + 𝔰.r : ℕ) + 1 + w.length) * ‖M‖ * ‖x‖)⟩ :=
      (isKHighest_dsGenerator h_gap).norm_apply_le_of_mem_filtration h_gap.isUnitaryCasimirGe
        (abs_lowestKType_le h_gap hL) x_mem M
    refine ⟨l.dsAction M x, step_mem, step_le.trans ?_, rightDeriv_smear _ _ x_eq M⟩
    rw [show ‖M‖ = 1 from norm_frame_conj_single q.1 q.2, mul_one, List.length_cons,
      pow_succ' _ w.length]
    push_cast
    grw [x_le]
    gcongr <;> linarith

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ = l.dsCoeffInFrame` the
coefficient on `G₁` of its discrete series and `deg = l.formalDegree` the formal degree. Then
`deg · c_λ` is idempotent under convolution on `G₁`. -/
lemma convolve_formalDegree_mul_dsCoeffInFrame_self (h_gap : l.HasLargeGap A) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g) =
      fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g := by
  set idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  have idem_ker : IsIdempotentKernel idem := isIdempotentKernel_dsCoeffInFrame h_gap
  ext y
  have h_repro : ∫ a : 𝔰.G₁, idem a⁻¹ * idem (y * (a * 1)) = idem y / idem 1 * idem 1 :=
    idem_ker.integral_inv_mul_translate y 1
  rw [div_mul_cancel₀ _ idem_ker.apply_one_ne_zero] at h_repro
  simpa only [mul_one, convolve, smul_eq_mul] using h_repro

/-- Let `l = 2λ` be a doubled Harish-Chandra parameter, `c_λ = l.dsCoeff` its coefficient on
`U(diag ε)`, `deg = l.formalDegree` the inverse of `∫ |c_λ| ^ 2`, and `β` a bump function on
`U(diag ε)`. The convolution on `G₁` of the pullbacks of `deg · c_λ` and `β` by the frame is the
pullback of `deg` times the convolution (`smear`) of `c_λ` with `β` on `U(diag ε)`. -/
lemma convolve_formalDegree_mul_dsCoeffInFrame_comp_frameEquiv (l : HCParam ε) (β : Bumps ε) :
    convolve (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g)
        (fun g : 𝔰.G₁ ↦ (β : USign ε → ℂ) (frameEquiv g)) =
      fun g : 𝔰.G₁ ↦
        (l.formalDegree : ℂ) * (smear l.dsCoeffSmooth.val) β (frameEquiv g) := by
  -- The frame carries the Haar measure of `G₁` to that of `U(diag ε)`.
  let π : 𝔰.G₁ ≃ₜ* USign ε := frameEquiv
  ext y
  calc ∫ a : 𝔰.G₁, (β : USign ε → ℂ) (π a⁻¹) • ((l.formalDegree : ℂ) * l.dsCoeff (π (y * a)))
    _ = l.formalDegree *
        ∫ a : 𝔰.G₁, (β : USign ε → ℂ) (π a)⁻¹ • l.dsCoeff (π y * π a : USign ε) := by
      simp only [← integral_const_mul, map_mul, map_inv, mul_smul_comm]
    _ = l.formalDegree * (smear l.dsCoeffSmooth.val) β (π y) := by
      simp [smear_apply, π, ← integral_comp_frameEquiv (J := 𝔰.J₁)]

omit [UnitarySignFrame 𝔰 ε] in
/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap, `c_λ` the coefficient on
`U(diag ε)` of its discrete series and `deg = l.formalDegree` the formal degree. The squared norm
of a vector `x` of `U(𝔤) c_λ = l.DsModule`, a space of smooth functions on `U(diag ε)`, is `deg`
times the integral of `|x| ^ 2`. -/
lemma HCParam.HasLargeGap.norm_sq_eq_formalDegree_mul_integral (h_gap : l.HasLargeGap A)
    (x : l.DsModule) :
    ‖x‖ ^ 2 = l.formalDegree * ∫ g : USign ε, ‖(x : USign ε → ℂ) g‖ ^ 2 := by
  have h_inner : ⟪h_gap.toL2 x, rightRegularL2 1 (h_gap.toL2 x)⟫_ℂ = l.formalDegree *
      ∫ g : USign ε, (x : USign ε → ℂ) (g * 1) * starRingEnd ℂ ((x : USign ε → ℂ) g) :=
    h_gap.inner_toL2_rightRegularL2 x x 1
  -- The norm of `U(𝔤) c_λ` is by definition that of the image in `L²`.
  show ‖h_gap.toL2 x‖ ^ 2 = _
  simpa [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using
    congrArg Complex.re h_inner

omit [DecidableEq I] in
/-- Let `l = 2λ` be a doubled Harish-Chandra parameter of large gap with entries bounded by `L`,
`c_λ = l.dsCoeffInFrame` the coefficient on `G₁` of its discrete series, `deg = l.formalDegree` the
formal degree, and `r = 𝔰.r` the size of the matrices of `G₁`. To each word `w` in the matrix units
belongs an integrable kernel `X w`, with `X [] = deg · c_λ` and `X [] * X w = X w`. For a word of
length `s` the number `‖X w‖₂ ^ 2 / deg` is at most `((r + 1) ^ 4 (L + r + 1 + s)) ^ (2 s)`. For
every bounded measurable `F` with `F * X [] = F` the functions `F * X w` are the right derivatives
of `F`: along a curve `γ` with `γ' t = γ t · Z`, the derivative of `F * X w` at `t` is
`∑ Z a b • (F * X ((a, b) :: w)) (γ t)`. -/
theorem exists_derivative_kernels (h_gap : l.HasLargeGap A)
    (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) :
    ∃ X : List (𝔰.BesselIndex × 𝔰.BesselIndex) → 𝔰.G₁ → ℂ,
      (X [] = fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), Integrable (X w)) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex), convolve (X []) (X w) = X w) ∧
      (∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
        (∫ g : 𝔰.G₁, ‖X w g‖ ^ 2) / l.formalDegree ≤
          ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ (2 * w.length)) ∧
      ∀ F : 𝔰.G₁ → EuclideanSpace ℂ I, IsBoundedMeasurable F → convolve F (X []) = F →
        ∀ (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) (γ : ℝ → 𝔰.G₁)
          (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * Z) t →
          HasDerivAt (convolve F (X w) ∘ γ)
            (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
              Z a b • convolve F (X ((a, b) :: w)) (γ t)) t := by
  -- A bump `β` reproduces `c_λ`. Let `bump w` be its derivative along `w`, and
  -- `X w = idem * bump w` with `idem = deg · c_λ`. Then `X w / deg` is a vector of `U(𝔤) c_λ`,
  -- whose norm is bounded letter by letter.
  let idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  obtain ⟨β, hβ : (smear l.dsCoeffSmooth.val) β = (l.dsGenerator : USign ε → ℂ)⟩ :=
    exists_smear_dsCoeffSmooth_eq h_gap l.dsGenerator
  have idem_int : Integrable idem := (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
  have idem_bdd : IsBoundedMeasurable idem :=
    isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap
  let π : 𝔰.G₁ ≃ₜ* USign ε := frameEquiv
  let bump (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) : Bumps ε :=
    (bumpDeriv.adTwist p.matrix⁻¹).word w β
  let smearCoeff : Bumps ε →ₗ[ℂ] USign ε → ℂ := smear l.dsCoeffSmooth.val
  let X (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) (g : 𝔰.G₁) : ℂ :=
    l.formalDegree * smearCoeff (bump w) (π g)
  have bump_int (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
      Integrable ((bump w : USign ε → ℂ) ∘ π) :=
    measurePreserving_frameEquiv.integrable_comp_of_integrable (bump w).prop.integrable
  have X_eq (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
      convolve idem ((bump w : USign ε → ℂ) ∘ π) = X w :=
    convolve_formalDegree_mul_dsCoeffInFrame_comp_frameEquiv l (bump w)
  -- The generator is `dsCoeff`, whose pullback by the frame is `dsCoeffInFrame` by definition.
  have X_nil : X [] = idem := funext fun g ↦ congrArg (_ * ·) (congrFun hβ (π g))
  refine ⟨X, X_nil, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun F hF F_conv w γ Z t hZ ↦ ?_⟩
  · rw [← X_eq]
    exact integrable_convolve idem_int (bump_int w)
  · rw [X_nil, ← X_eq, ← idem_bdd.convolve_assoc idem_int (bump_int w),
      convolve_formalDegree_mul_dsCoeffInFrame_self h_gap]
  · obtain ⟨x, -, x_le, x_eq : smearCoeff (bump w) = (x : USign ε → ℂ)⟩ :=
      exists_mem_filtration_smear_word (p := p) h_gap hL hβ w
    have norm_sq : ‖x‖ ^ 2 = (∫ g : 𝔰.G₁, ‖X w g‖ ^ 2) / l.formalDegree := by
      rw [h_gap.norm_sq_eq_formalDegree_mul_integral, ← integral_comp_frameEquiv (J := 𝔰.J₁)]
      simp [X, π, x_eq, field, mul_pow, integral_const_mul]
    grw [← norm_sq, x_le, pow_mul']
  · -- `F * X w = F * bump w`; differentiate the bump and expand `Z` in matrix units.
    rw [X_nil] at F_conv
    have F_cont : Continuous (F ∘ π.invFun) := by
      simpa only [F_conv] using (hF.continuous_convolve idem_int).comp π.continuous_invFun
    have FX_eq (w : List (𝔰.BesselIndex × 𝔰.BesselIndex)) :
        convolve F (X w) = smear (F ∘ π.invFun) F_cont (bump w) ∘ π := by
      rw [← X_eq, ← hF.convolve_assoc idem_int (bump_int w), F_conv]
      simp [funext_iff, π, convolve, ← integral_comp_frameEquiv]
    rw [FX_eq w]
    refine .congr_deriv (hasDerivAt_smear _ _ F_cont (X := p.matrix⁻¹.val * Z * p.matrix) ?_) ?_
    · simpa [π, frameEquiv, U.conj, mul_assoc] using (hZ.const_mul p.matrix⁻¹.val).mul_const
        p.matrix.val
    · -- Conjugating by the frame twists the action; the letter `(a, b)` acts by a matrix unit.
      show smear _ F_cont (bumpDeriv.adTwist p.matrix⁻¹ Z (bump w)) (π (γ t)) = _
      rw [(bumpDeriv.adTwist p.matrix⁻¹).apply_eq_sum Z]
      simp only [FX_eq, Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        map_smul, Finset.sum_apply, Pi.smul_apply]
      rfl

end Kernels

/-- Let `l = 2λ` satisfy `l.HasLargeGap A` (gap `500 r³ + A`), with coefficient `c_λ` on `G₁` and
formal degree `deg`. Let `rep` be a unitary representation of `U(κ)` on `ℂ^I`. Let `F` be a Bessel
function for `rep`, integrable over `𝖴 ∖ G₁` (`besselQuotMeasure`) and fixed by convolution with
`deg · c_λ`. The squared norm in `L²(G₁)` of the matrix coefficient `g ↦ ∫ ⟪F y, F (y g)⟫` is
`‖F‖₂ ^ 4 / deg`, as this coefficient is `c_λ` times `‖F‖₂ ^ 2`. The integral in `y` and the norm
`‖F‖₂` are taken over `𝖴 ∖ G₁`. -/
theorem IsBesselFunction.lintegral_enorm_sq_integral_inner_translate
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A) {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F) :
    ∫⁻ g : 𝔰.G₁, ‖∫ y : 𝔰.G₁, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure‖ₑ ^ 2 =
      ENNReal.ofReal l.formalDegree⁻¹ *
        (∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) ^ 2 := by
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  -- The matrix coefficient of `F` is `c_λ` times its squared norm.
  have h_coeff (g : 𝔰.G₁) : ∫ y, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure =
      l.dsCoeffInFrame g * (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) := by
    have h_inner : ∫ y, ⟪F (y * 1), F (y * g)⟫_ℂ ∂besselQuotMeasure =
        l.formalDegree * l.dsCoeffInFrame (1⁻¹ * g) / l.formalDegree *
          (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) :=
      hF.integral_inner_translate rfl (by simp) hF.map_unipotent_mul F_int
        (isIdempotentKernel_dsCoeffInFrame h_gap) (by simp [HCParam.dsCoeffInFrame]) F_conv 1 g
    simpa [h_deg.ne'] using h_inner
  have h_norm : ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ ^ 2 = .ofReal l.formalDegree⁻¹ := by
    have h_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) := (integrable_const_mul_iff
      (by simp [h_deg.ne']) _).1 (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
    rw [lintegral_enorm_sq h_int
      (IsBoundedMeasurable.of_continuous ⟨1, fun _ ↦ norm_dsCoeff_le_one h_gap _⟩).memLp_top,
      HCParam.formalDegree, inv_inv, ← integral_comp_frameEquiv (J := 𝔰.J₁)]
    -- `formalDegree` is the inverse of the integral of `‖dsCoeff‖ ^ 2`.
    rfl
  simp_rw [h_coeff, enorm_mul, mul_pow, lintegral_mul_const' _ _ (pow_ne_top enorm_ne_top)]
  rw [h_norm, lintegral_enorm_sq F_int hF.memLp_top, ← ofReal_norm,
    Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Let `F` be a Bessel function on `G₁` for the unitary representation `rep` of `U(κ)`: bounded,
measurable, and transforming on the left by a character under `besselU` and by `rep` under `U(κ)`.
Its convolution with an integrable kernel `k` on `G₁` is again a Bessel function for `rep`. -/
lemma IsBesselFunction.convolve_of_integrable
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) {k : 𝔰.G₁ → ℂ} (k_int : Integrable k) :
    IsBesselFunction rep (convolve F k) := by
  -- Left translations commute with the convolution, and so does each scalar or linear map.
  refine ⟨hF.convolve_right k_int, fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · simp [convolve, mul_assoc, hF.map_unipotent_mul n hn, smul_comm (k _), integral_smul]
  · simp [convolve, mul_assoc, hF.map_unitary_mul, ← ContinuousLinearMap.integral_comp_comm,
      hF.integrable_smul k_int.comp_inv]

/-- **Schur's bound for a Bessel function.** Let `l = 2λ` be a doubled Harish-Chandra parameter with
gap `500 r ^ 3 + A` (`l.HasLargeGap A`) and entries bounded by `L`. Its coefficient is
`c_λ = l.dsCoeffInFrame` on `G₁`, and its formal degree is `deg = l.formalDegree`. Let `rep` be a
unitary representation on `ℂ^I` of `U(κ)`, the unitary group of the positive definite middle part.
Let `F` be a Bessel function for `rep`, integrable over `𝖴 ∖ G₁` and fixed by convolution with
`deg · c_λ`. Let `B ≥ (r + 1) ^ 4 (L + r + 1 + 2 n ^ 2)`. Then `F` has right derivatives `V w` along
the words `w` in the matrix units, which are again Bessel functions for `rep`. Take
`s = |w| ≤ 2 n ^ 2` and `φ` integrable on `G₁`. Then the function `g ↦ ∫ φ y • V w (g y)` has
squared norm at most `B ^ (2 s) ‖F‖₂ ^ 2 ‖φ‖₂ ^ 2 / deg` in `L²(𝖴 ∖ G₁)`, with `‖F‖₂` taken over
`𝖴 ∖ G₁`. -/
theorem IsBesselFunction.hasSchurBound_of_convolve_eq
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε} {A L : ℕ}
    (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L)
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure) (B : ℝ)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (hB : (𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ B) :
    RealPlace.HasSchurBound F rep B
      (ENNReal.ofReal l.formalDegree⁻¹ * ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  let idem : 𝔰.G₁ → ℂ := fun g ↦ l.formalDegree * l.dsCoeffInFrame g
  -- The derivatives are the convolutions of `F` with the kernels `X w`.
  obtain ⟨X, (X_nil : X [] = idem), X_int, X_conv, X_norm, X_deriv⟩ :=
    exists_derivative_kernels (I := I) h_gap hL
  have F_conv_nil : convolve F (X []) = F := by rw [X_nil, F_conv]
  refine ⟨fun w ↦ ⟨convolve F (X w), hF.continuous_convolve (X_int w)⟩, F_conv_nil.symm,
    fun w ↦ ⟨?_, X_deriv F hF.toIsBoundedMeasurable F_conv_nil w, fun hw φ φ_int ↦ ?_⟩⟩
  · exact hF.convolve_of_integrable (X_int w)
  · have idem_conv : convolve idem (X w) = X w := by rw [← X_nil, X_conv]
    have norm_le : (∫ g, ‖X w g‖ ^ 2) / l.formalDegree ≤ B ^ (2 * w.length) :=
      calc (∫ g, ‖X w g‖ ^ 2) / l.formalDegree
        _ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ (2 * w.length) := X_norm w
        _ ≤ B ^ (2 * w.length) := by grw [← hB, ← hw]
    -- Schur orthogonality bounds the integral by the norms of `X w`, `F` and `φ`.
    calc ∫⁻ g, ‖∫ y, φ y • convolve F (X w) (g * y)‖ₑ ^ 2 ∂besselQuotMeasure
      _ = ∫⁻ y, ‖convolve (convolve F (X w)) (fun a ↦ φ a⁻¹) y‖ₑ ^ 2 ∂besselQuotMeasure := by
        simp only [convolve.eq_1 (convolve F (X w)), inv_inv]
      _ ≤ .ofReal ((∫ g, ‖X w g‖ ^ 2) / l.formalDegree) *
          (.ofReal l.formalDegree⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ y, ‖φ y‖ₑ ^ 2 :=
        hF.lintegral_sq_convolve_convolve_le rfl (by simp) hF.map_unipotent_mul F_int (X_int w)
          (isIdempotentKernel_dsCoeffInFrame h_gap) (by simp [HCParam.dsCoeffInFrame]) F_conv
          (isBoundedMeasurable_formalDegree_mul_dsCoeffInFrame h_gap) idem_conv φ_int
      _ ≤ _ := by grw [norm_le]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- The form of floor `j` with the weight `ω` is bounded by its L¹-norm version:
|𝓘_j(p, q; ω)| ≤ κ_j ∫ 𝖥_j(x; ω) d𝖬(x), where 𝓘_j = `F.floorForm j`, κ_j = `F.headDensity j p q`,
𝖥_j = `F.formIntegrandL1Norm j` and 𝖬 = `F.groupMeasure`. -/
theorem PlaceData.enorm_floorForm_le (ω : T.G → ℂ) :
    ‖F.floorForm j p q W ω‖ₑ ≤
      F.headDensity j p q * ∫⁻ x : T.G, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure := by
  have h_density : ‖((F.headDensity j p q).toReal : ℂ)‖ₑ ≤ F.headDensity j p q := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg toReal_nonneg]
    exact ofReal_toReal_le
  have h_integral : ‖∫ z : T.G × T.G, F.formIntegrand j p q W z.1 ω z.2
      ∂F.groupMeasure.prod (F.partialGroupMeasure 0 j)‖ₑ ≤
      ∫⁻ x : T.G, F.formIntegrandL1Norm j p q W x ω ∂F.groupMeasure :=
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_prod_le _)
  rw [floorForm, enorm_mul]
  exact mul_le_mul' h_density h_integral

/-- Let W be a cut Bessel function and |ω| ≤ 1 everywhere. For every floor `j : ℕ`, all sequences of
units `p q : ℕ → Aˣ` and every point x of the group, the L¹ norm 𝖥_j(x; ω) of the form integrand at
x is at most the majorant `F.formMajorant j p q W x`. -/
theorem PlaceData.IsCut.formIntegrandL1Norm_le_formMajorant {W : T.G → EuclideanSpace ℂ I} {x : T.G}
    (hW : F.IsCut W) {ω : T.G → ℂ} (hω_le : ∀ y : T.G, ‖ω y‖ ≤ 1) :
    F.formIntegrandL1Norm j p q W x ω ≤ F.formMajorant j p q W x := by
  have hW_meas : StronglyMeasurable W := hW.stronglyMeasurable
  rw [formIntegrandL1Norm, formMajorant]
  refine lintegral_mono fun g : T.G ↦ ?_
  -- The integrands of the two factors `pivotL1Norm` in `formMajorant`.
  let plain (σ : T.G) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))‖ₑ
  let twisted (τ : T.G) : ℝ≥0∞ :=
    ‖F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q))
      (τ * ((weylElem j p)⁻¹ * g))
      (τ * ((weylElem j p)⁻¹ * g * x))‖ₑ
  have h_integrand (σ τ : T.G) :
      ‖ω (σ * τ⁻¹) * F.partialCorrelationProduct (j + 1) W x (weylRatio j p q)
        (σ * weylElem j p * τ⁻¹)
        (σ * g)‖ₑ ≤ plain σ * twisted τ := by
    have hω : ‖ω (σ * τ⁻¹)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ofReal_le_one.2 (hω_le _)
    grw [enorm_mul, hω, one_mul]
    simp [partialCorrelationProduct, plain, twisted, mul_assoc]
  have h_plain_meas : Measurable plain := by fun_prop [partialCorrelation]
  calc ‖F.formIntegrand j p q W x ω g‖ₑ
    _ ≤ ∫⁻ σ : T.G, ∫⁻ τ : T.G, plain σ * twisted τ ∂F.floorMeasure j ∂F.floorMeasure j :=
      (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun σ ↦
        (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (h_integrand σ))
    _ = ∫⁻ σ : T.G, plain σ * ∫⁻ τ : T.G, twisted τ ∂F.floorMeasure j ∂F.floorMeasure j :=
      lintegral_congr fun σ ↦ lintegral_const_mul' _ _ enorm_ne_top
    _ = (∫⁻ σ : T.G, plain σ ∂F.floorMeasure j) * ∫⁻ τ : T.G, twisted τ ∂F.floorMeasure j :=
      lintegral_mul_const _ h_plain_meas
    _ = F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
        F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
          ((weylElem j p)⁻¹ * g * x) := by rw [pivotL1Norm, pivotL1Norm]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Gains
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `x` a position, `F.groupMeasure` a
Haar measure and `V ≥ 1` a bound for the mass of floor `j`. Write w_p = `weylElem j p` and
w_q = `weylElem j q`. Suppose that, if `σ < 1`, every active point g has a floor a ≥ j with
`σ⁻¹ ≤ F.depth a g x`; g is active when ⟨W g, W (g x)⟩ ≠ 0 and w_p⁻¹ g, w_q⁻¹ g x are near at j.
Then the square of the majorant of the form at `x` is at most `σ ^ F.volumeExponent * V ^ 2` times
`Γ.weightedSquareProduct`, the product of the second moments of the two correlations with its
constants. -/
theorem Gauge.formMajorant_sq_le (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {σ V : ℝ≥0∞}
    (h_vol : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (h_deep : σ < 1 → F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  rcases lt_or_ge σ 1 with hσ | hσ
  · exact Γ.formMajorant_sq_le_of_hasDeepVector hk hj hp hx h_vol hV (h_deep hσ)
  · grw [Γ.formMajorant_sq_le_of_floorMassLe hk hj hp hx h_vol, ← hσ, one_pow, one_mul]

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` a second sequence of units,
`x` a position and `F.groupMeasure` a Haar measure. Let ψ be the additive character of the place,
and let ψ(ηz) = ψ(ξz) for the unit ξ and all numbers z of size 200 n² (n = `𝔰.n`) in the gauge
(`Γ.ofSize`). Weight the form by ψ(η Z_jj), where Z_jj is the diagonal entry j of the frame Gram
matrix `T.frameGram`. Then the square of its modulus `F.formIntegrandL1Norm j p q W x` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct`, the product of
the second moments of the two correlations with its constants. -/
theorem Gauge.formIntegrandL1Norm_sq_le_of_char (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {η : A}
    (hφ : ∀ z ∈ Γ.ofSize (200 * 𝔰.n ^ 2), ψ (η * z) = ψ (ξ * z)) :
    F.formIntegrandL1Norm j p q W x
        (fun y : T.G ↦ ψ (η * (T.frameGram y).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by
  -- On the supports the weight is the character of frequency `ξ`, so the inner integral is `f σ`
  -- times the conjugate of a Fourier transform `G` of `f'`. Cauchy–Schwarz in `σ` and the
  -- Plancherel bound of `Gauge.correlation_plancherel` conclude.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun g h_ne ↦ ?_
  lift j to Fin 𝔰.n using (by lia)
  grw [← lintegral_partialCorrelation_sq_le hj, ← lintegral_partialCorrelation_sq_le hj]
  have ker₁ : F.IsPairingKernel j (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  let f (σ : T.G) : ℂ := F.partialCorrelation (j + 1) (frameCorrelation W 1) (σ * g) (σ * (g * x))
  let f' (τ : T.G) : ℂ := F.partialCorrelation (j + 1) (frameCorrelation W (weylRatio j p q))
    (τ * ((weylElem j p)⁻¹ * g)) (τ * ((weylElem j p)⁻¹ * (g * x)))
  have h_form : F.formIntegrand j p q W x
      (fun y : T.G ↦ ψ (η * (T.frameGram y).diag ⟨j, Nat.lt_succ_of_le hj⟩)) g =
        ∫ σ, ∫ τ, ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) *
          (f σ * conj (f' τ)) ∂F.floorMeasure j ∂F.floorMeasure j := by
    -- The Gram entry is rewritten before `simp` distributes the coercion over `σ * τ⁻¹`.
    simp [Matrix.diag, ↓frameGram_eq_form_orbitPoint, formIntegrand, partialCorrelationProduct,
      mul_assoc,
      f, f']
  rw [h_form] at h_ne ⊢
  -- The double integral is not zero, so `g` and `(weylElem j p)⁻¹ * g` are near at `j`, and one
  -- `t` moves both to a bounded size.
  obtain ⟨σ, hσ, τ, hτ, hfσ, hfτ⟩ : ∃ σ ∈ floorGroup j, ∃ τ ∈ floorGroup j, f σ ≠ 0 ∧ f' τ ≠ 0 := by
    by_contra! h_zero
    refine enorm_ne_zero.1 h_ne (integral_eq_zero_of_ae (ae_floorMeasure_mem.mono fun σ hσ ↦
      integral_eq_zero_of_ae (ae_floorMeasure_mem.mono fun τ hτ ↦ ?_)))
    exact mul_eq_zero_of_right _ (by simpa [or_iff_not_imp_left] using h_zero σ hσ τ hτ)
  obtain ⟨t, ht, h_size, h_size'⟩ : ∃ t ∈ floorGroup j,
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (t * g).val.val ∧
      Γ.HasMatrixSize (99 * 𝔰.n ^ 2) (t * ((weylElem j p)⁻¹ * g)).val.val :=
    exists_hasMatrixSize_of_isNear hj hp
      ((ker₁.isNear_of_partialCorrelation_ne_zero hfσ).of_floorGroup_mul hσ)
      ((ker₂.isNear_of_partialCorrelation_ne_zero hfτ).of_floorGroup_mul hτ)
  let S : Set T.G := {σ | t.val.val *ᵥ orbitPoint j σ ∈ Γ.vecsOfSize (60 * 𝔰.n ^ 2 + 6)}
  let S' : Set T.G := {τ | t.val.val *ᵥ orbitPoint j τ ∈ Γ.vecsOfSize (99 * 𝔰.n ^ 2 + 6)}
  have h_supp : ∀ᵐ σ ∂F.floorMeasure j, f σ ≠ 0 → σ ∈ S :=
    Γ.correlation_support ht h_size ker₁ (g * x)
  have h_supp' : ∀ᵐ τ ∂F.floorMeasure j, f' τ ≠ 0 → τ ∈ S' :=
    Γ.correlation_support ht h_size' ker₂ ((weylElem j p)⁻¹ * (g * x))
  -- On the supports the Gram entry has size `200 * 𝔰.n ^ 2`, where `hφ` applies.
  have h_char {σ τ : T.G} (hσ : σ ∈ S) (hτ : τ ∈ S') :
      ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) =
        ψ (ξ * star (t.val.val *ᵥ orbitPoint j σ) ⬝ᵥ
          T.splitGram *ᵥ t.val.val *ᵥ orbitPoint j τ) := by
    rw [← U.form_mulVec_mulVec t]
    exact hφ _ (Γ.mem_ofSize_mono (Γ.dotProduct_mem_ofSize
      (fun a _ ↦ Γ.neg_mem_iff_and_star_mem_iff.2.2 (hσ a))
      (Size.HasMatrixSize.mulVec Γ.splitGram_and_inv_mem.1 hτ)))
  let G (v : 𝔰.BesselIndex → A) : ℂ :=
    ∫ τ, ψ ((-ξ).val * star (v + 0) ⬝ᵥ T.splitGram *ᵥ t *ᵥ orbitPoint j τ) * f' τ
      ∂F.floorMeasure j
  have hG : Measurable G := by
    unfold G f'
    fun_prop
  have h_inner : ∀ᵐ σ ∂F.floorMeasure j,
      ∫ τ, ψ (η * star (orbitPoint j σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint j τ) *
        (f σ * conj (f' τ)) ∂F.floorMeasure j = f σ * conj (G (t *ᵥ orbitPoint j σ)) := by
    filter_upwards [h_supp] with σ hσ
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h_supp'] with τ hτ
    by_cases hfσ : f σ = 0
    · simp [hfσ]
    by_cases hfτ : f' τ = 0
    · simp [hfτ]
    rw [h_char (hσ hfσ) (hτ hfτ)]
    simp [P.ψ.map_neg_eq_inv, inv_eq_conj, mul_left_comm _ (ψ _)]
  have h_const : Γ.loss ^ (99 * 𝔰.n * (60 * 𝔰.n ^ 2 + 6 + 6)) *
      Γ.loss ^ (99 * 𝔰.n * (99 * 𝔰.n ^ 2 + 12)) ≤ Γ.floorsConst := by
    have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
    rw [← pow_add]
    exact pow_le_pow_right₀ Γ.one_le_loss (by linarith)
  have h_bound : ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j ≤
      Γ.floorsConst * (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex *
        ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j := by
    calc ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j
        = ∫⁻ v in Γ.vecsOfSize (60 * 𝔰.n ^ 2 + 6), ‖G v‖ₑ ^ 2 ∂F.floorQuadricMeasure j :=
          (measurePreserving_mulVec_orbitPoint j ht).setLIntegral_comp_preimage
            (f := fun v ↦ ‖G v‖ₑ ^ 2) measurableSet_vecsOfSize (by fun_prop)
      _ ≤ Γ.loss ^ (99 * 𝔰.n * (60 * 𝔰.n ^ 2 + 6 + 6)) * Γ.loss ^ (99 * 𝔰.n * (99 * 𝔰.n ^ 2 + 12)) *
            (P.kernelBound / P.modulus (-ξ).val) ^ card F.FreeIndex *
            ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j :=
          Γ.correlation_plancherel ht h_size' ker₂ ((weylElem j p)⁻¹ * (g * x)) (by simp) (-ξ) 0
            (.inr rfl)
      _ ≤ _ := by
          grw [h_const]
          simp
  have h_off : ∀ᵐ σ ∂F.floorMeasure j, σ ∉ S → f σ * conj (G (t *ᵥ orbitPoint j σ)) = 0 :=
    h_supp.mono fun σ hσ h_out ↦ mul_eq_zero_of_left (of_not_not (mt hσ h_out)) _
  rw [integral_congr_ae h_inner, ← setIntegral_eq_integral_of_ae_compl_eq_zero h_off]
  calc ‖∫ σ in S, f σ * conj (G (t *ᵥ orbitPoint j σ)) ∂F.floorMeasure j‖ₑ ^ 2
      ≤ (∫⁻ σ in S, ‖f σ * conj (G (t *ᵥ orbitPoint j σ))‖ₑ ∂F.floorMeasure j) ^ 2 := by
        grw [enorm_integral_le_lintegral_enorm]
    _ ≤ (∫⁻ σ in S, ‖f σ‖ₑ ^ 2 ∂F.floorMeasure j) *
          ∫⁻ σ in S, ‖G (t *ᵥ orbitPoint j σ)‖ₑ ^ 2 ∂F.floorMeasure j :=
        sq_lintegral_le (by fun_prop) (by fun_prop) (by simp [mul_pow])
    _ ≤ (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.floorsConst *
          (∫⁻ σ, ‖f σ‖ₑ ^ 2 ∂F.floorMeasure j) * ∫⁻ τ, ‖f' τ‖ₑ ^ 2 ∂F.floorMeasure j := by
        grw [h_bound, setLIntegral_le_lintegral]
        exact le_of_eq (by ring)
    _ = _ := by simp only [f, f', mul_assoc]

/-- Let `p` be a head of length i + 1 ≤ ϱ with Weyl element w_p = `weylElem (i + 1) p`, let `x` be a
position, `F.groupMeasure` a Haar measure and `wgt_l = F.depthWeight l · x`. Let `φ` be left
invariant under `floorGroup (i + 1)`, and let `B` be left invariant under
`partialUnitriangularGroup (i + 1)` and zero off the points near at `i + 1`. Suppose that the
integral of `φ (n g)²` over the `n` in the Heisenberg group of floor `i` with `w_p n g` near at
`i + 1` is at most `C · B(g) / wgt_(i+1)(g)`. Let `u(g)` be `wgt_(i+1)(g) φ(g)²` times the inverse
depth weight of length `i` at `weylElem i p * g`, cut to the `g` with `w_p g` near. Then the
integral of `u(w_p⁻¹ g)` against `F.partialGroupMeasure 0 (i + 1)` is at most `C · ∫ B` times
`Γ.floorsConst` and the product of the `F.floorModulus a (p a)⁻¹` over a < i, with `B` integrated
against the convolution of the measures of the floors up to `i`. -/
lemma Gauge.lintegral_indicator_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ B u : T.G → ℝ≥0∞} {C : ℝ≥0∞} (hφ_meas : Measurable φ) (hB_meas : Measurable B)
    (hφ : (floorGroup (i + 1)).FixesLeft φ)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        C * (B g / F.depthWeight (i + 1) g x))
    (hu : u = {g : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * g)}.indicator fun g : T.G ↦
      F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g) * φ g ^ 2) :
    ∫⁻ g : T.G, u ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) ≤
      C * ((∏ a ∈ range i, F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1)) := by
  let w : T.G := weylElem (i + 1) p
  let r (g : T.G) : ℝ≥0∞ := F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g)
  have hu_meas : Measurable u := by
    rw [hu]
    exact .indicator (by fun_prop) (measurable_const_mul w measurableSet_isNear)
  -- Integrate first over the Heisenberg group of floor `i`, which fixes `r`.
  have h_heisenberg (g : T.G) : ∫⁻ n, u (n * g) ∂heisenbergMeasure i ≤
      C * (B g * F.invDepthWeight i x (weylElem i p * g)) := by
    have h_set : MeasurableSet {n : T.G | F.IsNear (i + 1) (w * (n * g))} :=
      (measurable_mul_const g).const_mul w measurableSet_isNear
    have h_cancel : F.depthWeight (i + 1) g x * (B g / F.depthWeight (i + 1) g x) = B g :=
      ENNReal.mul_div_cancel (by simp) (by simp)
    calc ∫⁻ n, u (n * g) ∂heisenbergMeasure i
        = r g * ∫⁻ n in {n | F.IsNear (i + 1) (w * (n * g))}, φ (n * g) ^ 2
            ∂heisenbergMeasure i := by
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator h_set]
          refine lintegral_congr_ae (ae_mem_floorUnipotent.mono fun n ⟨hn_floor, hn_low⟩ ↦ ?_)
          simp [hu, w, r, Set.indicator, weylElem_mul_left_comm hn_floor, invDepthWeight_mul_left,
            unipotentBelow_le_partialUnitriangularGroup hn_low]
      _ ≤ r g * (C * (B g / F.depthWeight (i + 1) g x)) := by grw [h_section g]
      _ = C * (F.depthWeight (i + 1) g x * (B g / F.depthWeight (i + 1) g x) *
            F.invDepthWeight i x (weylElem i p * g)) := by
          simp only [r]
          ring
      _ = _ := by rw [h_cancel]
  have h_inv : (floorGroup (i + 1)).FixesLeft u := by
    intro σ hσ g
    have h_near : F.IsNear (i + 1) (w * (σ * g)) ↔ F.IsNear (i + 1) (w * g) := by
      rw [(weylElem_mul_left_comm hσ).1,
        isNear_mul_iff (mem_partialUnitriangularGroup_of_mem_floorGroup hσ)]
    have h_value : r (σ * g) * φ (σ * g) ^ 2 = r g * φ g ^ 2 := by
      simp [r, weylElem_mul_left_comm, hφ σ hσ, hσ, invDepthWeight_mul_left,
        floorGroup_anti i.le_succ hσ, mem_partialUnitriangularGroup_of_mem_floorGroup]
    by_cases h : F.IsNear (i + 1) (w * g)
    · simp [hu, w, r, h, h_near.2 h, h_value]
    · simp [hu, w, h, mt h_near.1 h]
  have hp_short : Γ.IsHead i p := fun l hl ↦ hp l hl.step
  -- Shift by `w`, integrate over floor `i`, then over the unipotent group of the floors below.
  let ν : Measure T.G := ascConv heisenbergMeasure i ∗ₘ descConv F.floorMeasure 0 (i + 1)
  calc ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)
      = ∫⁻ g, ∫⁻ n, u (n * g) ∂heisenbergMeasure i ∂ν := by
        rw [lintegral_partialGroupMeasure_weylElem_inv_mul p hu_meas h_inv,
          partialGroupMeasure_zero_eq,
          ascConv_heisenbergMeasure_succ, mconv_assoc, lintegral_mconv_symm hu_meas]
    _ ≤ C * ∫⁻ g, B g * F.invDepthWeight i x (weylElem i p * g) ∂ν := by
        grw [lintegral_mono h_heisenberg, lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := by grw [Γ.lintegral_mul_invDepthWeight_le (by lia) hp_short hx i.le_succ hB hB_meas]

/-- **Separating the frames when one pivot runs over a section.** Let `p` be a head of length
i + 1 ≤ ϱ with Weyl element w_p = `weylElem (i + 1) p`, let `x` be a position and `F.groupMeasure`
a Haar measure. Let `wgt_i φ₁²` and `B` be left invariant under `partialUnitriangularGroup (i + 1)`
and `φ₂` under `floorGroup (i + 1)`, and let all three vanish off the points near at `i + 1`; here
`wgt_l = F.depthWeight l · x`. Suppose that the integral of `φ₂ (n g)²` over the `n` in the
Heisenberg group of floor `i` with `w_p n g` near at `i + 1` is at most `K` times
`F.floorModulus i (p i)⁻¹ * Γ.floorsConst` times `B(g) / wgt_(i+1)(g)`. Then the square of the
integral of `φ₁(g) φ₂(w_p⁻¹ g)` against `F.partialGroupMeasure 0 (i + 1)` is at most
`K · ∫ wgt_i φ₁² · ∫ B` times `Γ.floorsConst ^ 3` and the square of the product of the
`F.floorModulus a (p a)⁻¹` over a ≤ i. The last two integrals are against the convolution of the
measures of the floors up to `i`. -/
theorem Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section (hx : x ∈ F.positions)
    [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : i + 1 ≤ 𝔰.ϱ) (hp : Γ.IsHead (i + 1) p)
    {φ₁ φ₂ B : T.G → ℝ≥0∞} {K : ℝ≥0∞} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hB_meas : Measurable B)
    (hφ₁ : ((partialUnitriangularGroup (i + 1)).FixesLeft
        fun g : T.G ↦ F.depthWeight i g x * φ₁ g ^ 2) ∧
      ∀ g : T.G, ¬F.IsNear (i + 1) g → F.depthWeight i g x * φ₁ g ^ 2 = 0)
    (hφ₂ : (floorGroup (i + 1)).FixesLeft φ₂ ∧ ∀ g : T.G, ¬F.IsNear (i + 1) g → φ₂ g = 0)
    (hB : (partialUnitriangularGroup (i + 1)).FixesLeft B ∧ ∀ g : T.G,
      ¬F.IsNear (i + 1) g → B g = 0)
    (h_section : ∀ g : T.G,
      ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ₂ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        K * F.floorModulus i (p i)⁻¹ * Γ.floorsConst * (B g / F.depthWeight (i + 1) g x)) :
    (∫⁻ g : T.G, φ₁ g * φ₂ ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)) ^ 2 ≤
      K * (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
        (∫⁻ g : T.G, F.depthWeight i g x * φ₁ g ^ 2 ∂descConv F.floorMeasure 0 (i + 1)) *
        ∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 (i + 1) := by
  -- Cauchy–Schwarz with the weights crossed: `wgt_i φ₁²` at `g` is paired with the inverse weight
  -- of length `i + 1` at `w⁻¹ g`, and `wgt_(i+1) φ₂²` at `w⁻¹ g` with that of length `i` at `g`.
  obtain ⟨hφ₂_inv, hφ₂_zero⟩ := hφ₂
  let w : T.G := weylElem (i + 1) p
  let r (g : T.G) : ℝ≥0∞ := F.depthWeight (i + 1) g x * F.invDepthWeight i x (weylElem i p * g)
  let u : T.G → ℝ≥0∞ := {g | F.IsNear (i + 1) (w * g)}.indicator fun g ↦ r g * φ₂ g ^ 2
  have hu_meas : Measurable u :=
    .indicator (by fun_prop) (measurable_const_mul w measurableSet_isNear)
  have h_cross (g : T.G) : (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2 ≤
      F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g) * u (w⁻¹ * g) := by
    -- Where the left side is not zero, both points are near and the weights cancel.
    rcases em' (F.IsNear (i + 1) g) with h_far | h_near
    · have h_zero : φ₁ g = 0 := by simpa using hφ₁.2 g h_far
      simp [h_zero]
    rcases em' (F.IsNear (i + 1) (w⁻¹ * g)) with h_far' | h_near'
    · simp [hφ₂_zero _ h_far']
    have h_short : F.invDepthWeight i x (weylElem i p * (w⁻¹ * g)) = (F.depthWeight i g x)⁻¹ :=
      invDepthWeight_weylElem_of_isNear_succ h_near
    have h_long : F.invDepthWeight (i + 1) x (w⁻¹ * g) = (F.depthWeight (i + 1) (w⁻¹ * g) x)⁻¹ := by
      simp [invDepthWeight, h_near']
    have h_u : u (w⁻¹ * g) = r (w⁻¹ * g) * φ₂ (w⁻¹ * g) ^ 2 :=
      Set.indicator_of_mem (by simpa using h_near) _
    calc (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2
        = F.depthWeight i g x * (F.depthWeight i g x)⁻¹ *
            (F.depthWeight (i + 1) (w⁻¹ * g) x * (F.depthWeight (i + 1) (w⁻¹ * g) x)⁻¹) *
            (φ₁ g * φ₂ (w⁻¹ * g)) ^ 2 := by simp [ENNReal.mul_inv_cancel]
      _ ≤ _ := by
          simp only [h_long, h_u, r, h_short]
          exact le_of_eq (by ring)
  -- In the first integral, `w⁻¹` is the Weyl element of the head `star p`.
  have h_first : ∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g)
        ∂F.partialGroupMeasure 0 (i + 1) ≤
      (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
        ∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 ∂descConv F.floorMeasure 0 (i + 1) := by
    grw [← weylElem_star, partialGroupMeasure_zero_eq,
      Γ.lintegral_mul_invDepthWeight_le hi hp.star_head hx .refl hφ₁ (by fun_prop)]
    simp [floorModulus]
  have h_second : ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) ≤
      K * F.floorModulus i (p i)⁻¹ * Γ.floorsConst *
        ((∏ a ∈ range i, F.floorModulus a (p a)⁻¹) * Γ.floorsConst *
          ∫⁻ g, B g ∂descConv F.floorMeasure 0 (i + 1)) :=
    Γ.lintegral_indicator_le_of_section hx hi hp hφ₂_meas hB_meas hφ₂_inv hB h_section rfl
  calc (∫⁻ g, φ₁ g * φ₂ (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1)) ^ 2
      ≤ (∫⁻ g, F.depthWeight i g x * φ₁ g ^ 2 * F.invDepthWeight (i + 1) x (w⁻¹ * g)
          ∂F.partialGroupMeasure 0 (i + 1)) * ∫⁻ g, u (w⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) :=
        sq_lintegral_le (by fun_prop) (by fun_prop) h_cross
    _ ≤ _ := by
        grw [h_first, h_second, prod_range_succ]
        exact le_of_eq (by ring)

/-- Plancherel's bound for a pivot on a section. Let `W` be a cut Bessel function, `p` a head of
length `i + 1` and `ξ = (1 / p_i - 1 / q_i) / F.levelUnit`. Let `φ(σ)` be the correlation from floor
`i + 2` on at `(σ g, σ g')`, let `y = orbitPoint i.succ σ`, and let `y'` be the point over `n` of
the section `⟨e_i, y'⟩ = star p_i`. Over the `n` with `w_p n g` near at `i + 1`, the squared L² norm
of `n ↦ ∫ ψ(-ξ ⟨y', y⟩) φ(σ) dθ_(i+1)(σ)` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `F.floorModulus i (p i)⁻¹ * Γ.floorsConst`
times that of `φ`. -/
lemma Gauge.lintegral_section_le (hk : F.IsCut W) {i : Fin 𝔰.ϱ} (hp : Γ.IsHead (i + 1) p)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) (g g' : T.G) :
    ∫⁻ n in {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))},
        ‖∫ σ : T.G, ψ (-ξ.val * star (sectionPoint i (star (p i).val) n) ⬝ᵥ
            T.splitGram *ᵥ orbitPoint i.succ σ) *
          F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q)) (σ * g)
            (σ * g')
            ∂F.floorMeasure (i + 1)‖ₑ ^ 2 ∂heisenbergMeasure i ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ * Γ.floorsConst *
        ∫⁻ σ : T.G, ‖F.partialCorrelation (i + 1 + 1) (frameCorrelation W (weylRatio (i + 1) p q))
          (σ * g) (σ * g')‖ₑ ^ 2 ∂F.floorMeasure (i + 1) := by
  have h_meas : MeasurableSet {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))} :=
    ((measurable_mul_const g).const_mul _) measurableSet_isNear
  rw [← lintegral_indicator h_meas]
  refine (Γ.lintegral_heisenbergMeasure_le_of_heads hk i.isLt hp hξ g g' (C := 1)
    fun n hn h_ne ↦ ?_).trans_eq (one_mul _)
  have h_near : n ∈ {n : T.G | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))} :=
    Set.mem_of_indicator_ne_zero h_ne
  rw [Set.indicator_of_mem h_near, ← Γ.partialCorrelation_mul_eq_integral_sectionPoint hk hξ hn,
    one_mul]
  exact ⟨h_near, le_rfl⟩

/-- Let `W` be a cut Bessel function, `p` a head of length j = i + 1 ≤ ϱ, `q` a second sequence of
units, `x` a position and `F.groupMeasure` a Haar measure, and let
`ξ = (1 / p_i - 1 / q_i) / F.levelUnit` be a unit. Then the square of the L¹ norm
`F.formIntegrandL1Norm j p q W x 1` of the form integrand with weight `1` at `x` is at most
`(P.kernelBound / P.modulus ξ) ^ card F.FreeIndex` times `Γ.weightedSquareProduct j p q W x`, the
product of the second moments of the two correlations with `Γ.floorsConst ^ 3` and the squares of
the `F.floorModulus a (p a)⁻¹` over a < j. -/
theorem Gauge.formIntegrandL1Norm_sq_le_of_heads (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {i : ℕ} (hi : j = i + 1)
    (hξ : ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    F.formIntegrandL1Norm j p q W x 1 ^ 2 ≤
      (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * Γ.weightedSquareProduct j p q W x := by
  -- Separate the frames, with the first pivot `y'` on a section. The second correlation carries
  -- the phase `ψ(-ξ ⟨y', y⟩)`, and Plancherel's formula gives the gain.
  subst hi
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio (i + 1) p q)
  have ker₁ : F.IsPairingKernel i k₁ 1 := Γ.isPairingKernel_frameCorrelation_one hk i
  have ker₂ : F.IsPairingKernel (i + 1) k₂ (weylRatio (i + 1) p q) :=
    Γ.isPairingKernel_frameCorrelation hk (i + 1) p q
  let φ₁ (g : T.G) : ℝ≥0∞ := ‖F.partialCorrelation (i + 1) k₁ g (g * x)‖ₑ
  let φ₂ (g : T.G) : ℝ≥0∞ := ‖F.partialCorrelation (i + 1) k₂ g (g * x)‖ₑ
  have h_form : F.formIntegrandL1Norm (i + 1) p q W x 1 =
      ∫⁻ g, φ₁ g * φ₂ ((weylElem (i + 1) p)⁻¹ * g) ∂F.partialGroupMeasure 0 (i + 1) := by
    simp [formIntegrandL1Norm, ← partialCorrelationProduct_eq Γ hk, partialCorrelationProduct, φ₁,
      φ₂, k₁, k₂]
  have hφ₂ : (floorGroup (i + 1)).FixesLeft φ₂ ∧ ∀ g : T.G, ¬F.IsNear (i + 1) g → φ₂ g = 0 :=
    ⟨fun σ hσ g ↦ by simp [φ₂, ker₂.partialCorrelation_mul_left, hσ, mul_assoc],
      fun g hg ↦ enorm_eq_zero.2 (not_imp_comm.1 ker₂.isNear_of_partialCorrelation_ne_zero hg)⟩
  have h_section (g : T.G) :
      ∫⁻ n in {n | F.IsNear (i + 1) (weylElem (i + 1) p * (n * g))}, φ₂ (n * g) ^ 2
          ∂heisenbergMeasure i ≤
        (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex * F.floorModulus i (p i)⁻¹ *
          Γ.floorsConst *
          (F.weightedSquareSum k₂ x (i + 1) g / F.depthWeight (i + 1) g x) := by
    grw [← lintegral_partialCorrelation_sq_le hj, ← Γ.lintegral_section_le hk (i := ⟨i, hj⟩) hp hξ]
    refine le_of_eq (lintegral_congr_ae (ae_restrict_of_ae (ae_mem_floorUnipotent.mono ?_)))
    intro n hn
    simp only [φ₂, k₂, mul_assoc n]
    rw [Γ.partialCorrelation_mul_eq_integral_sectionPoint hk (i := ⟨i, hj⟩) hξ hn]
  have h_energy : ∫⁻ g, F.weightedSquare i k₁ x g ∂descConv F.floorMeasure 0 (i + 1) ≤
      F.weightedSquareIntegral 0 k₁ x := by
    grw [← ker₁.weightedSquareIntegral_le_weightedSquareIntegral_zero (by lia : i ≤ 𝔰.n),
      ker₁.weightedSquareIntegral_eq_add_succ (by lia),
      ← le_self_add]
  calc F.formIntegrandL1Norm (i + 1) p q W x 1 ^ 2
      ≤ (P.kernelBound / P.modulus ξ) ^ card F.FreeIndex *
          (∏ a ∈ range (i + 1), F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
          (∫⁻ g, F.weightedSquare i k₁ x g ∂descConv F.floorMeasure 0 (i + 1)) *
          ∫⁻ g, F.weightedSquareSum k₂ x (i + 1) g ∂descConv F.floorMeasure 0 (i + 1) := by
        rw [h_form]
        exact Γ.sq_lintegral_mul_comp_weylElem_inv_le_of_section hx hj hp
          (by fun_prop) (by fun_prop) (by fun_prop)
          ker₁.fixesLeft_weightedSquare_and_eq_zero hφ₂
            (ker₂.fixesLeft_weightedSquareSum_and_eq_zero x)
          h_section
    _ ≤ _ := by
        grw [h_energy]
        exact le_of_eq (by simp only [weightedSquareProduct, weightedSquareIntegral, k₁, k₂,
          mul_assoc])

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealShells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.RealPlaceSizes end GRHReadable.New.Floors.RealPlaceSizes
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cut Bessel functions at ℂ: integration of the local estimates over shells

This file integrates pointwise local estimates for Bessel functions at the place ℂ over the group.
Every position lies in a dyadic shell, and the positions outside the position ball at a scale are
the remote positions. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place. The results are the absolute convergence of the forms, an
integrated bound, and a bound for the form of each floor.

Throughout k = card κ and n = ϱ + 1 (`New.Shape.n`), as in the exponents.
`New.Floors.RealPlaceSizes.complexData` is the place datum at ℂ: box ‖x‖ ≤ ρ, Haar measure
`New.Floors.PlaceData.groupMeasure`. `New.Floors.RealPlaceSizes.gauge` measures sizes by powers of
L. A list p is a head of length j (`New.Floors.Size.IsHead`) if the inverses of p₀ ⋯ p_{l-1}, l ≤ j,
have modulus at most L. `New.Floors.PlaceData.floorForm` is the form of floor j.
`New.Floors.PlaceData.formIntegrandL1Norm` and `New.Floors.PlaceData.formMajorant` bound its
integrand at a position x. `New.Floors.Gauge.weightedSquareProduct` is the weighted product of norms
that their squares are compared to.

## Main definitions and results

* `New.Floors.IsCutBessel`: the cut, at size ρ, of a normalised Bessel function (`New.IsCutPair`) of
  irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.lintegral_formMajorant_ne_top`: the forms converge absolutely.
* `New.Floors.IsCutBessel.norm_floorForm_le`: a local bound with gain (π / |y|) ^ (2 (k - 5)) gives
  a bound for the form.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.IsCutPair`: Two Bessel functions, full and cut (`New.FullOrCut.select`), with base b and
  degree f. The cut one vanishes where `New.besselLength` exceeds b ^ (6 n + 2), n = ϱ + 1. Their L²
  distance is at most b ^ (-r³ f) √(card I), and f also sets their decay.
* `New.Floors.RealPlaceSizes`: The box radius is ρ = b ^ (6 n + 2) ≥ 8 r with b ≥ 2, the exponent
  s > 10⁹ n³ is fixed by k = s + 3 n + 6, and k ≥ n⁷, ϱ ≥ 10⁸.
* `New.headWeight`: The product of max(1, |δ|⁻¹) ^ K over the products δ = p₀ ⋯ p_l, l < j, if these
  have modulus at most R, and 0 otherwise. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.Floors.PlaceData.IsNear`: g is near at j if the coset `partialUnitriangularGroup j` · g meets
  the box. The frame is (e₀, …, e_{ϱ-1}, z), where e_a, e*_a are the hyperbolic pairs of basis
  vectors, and `New.Shape.top` is the position of z. `New.realFrameGram` x is the matrix of the
  products h(f_a, x f_b) of the frame vectors f_a; its entries are the frame entries of x.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.Floors.PlaceData.headDensity`: A product of powers of |p_a q_a|,
  a < j. A normalised integral is an integral over G₁ times this density and
  `New.Floors.IsCutBessel.formConst`.
-/

noncomputable section

namespace New.Floors

section ComplexShells

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors.Size _root_.Fintype _root_.Real _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Shape _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.Gauge _root_.GRHReadable.New.Floors.RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L t b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

/-! ### Cut Bessel functions and their gauges -/

namespace IsCutBessel

/-! ### Support of the forms -/

/-- Support: let `F` be a cut Bessel function and `l ≤ j ≤ ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 n)`, then the majorant `formMajorant` of the form
of floor `j`, in which both correlations are replaced by their moduli, vanishes at every
position `x`. -/
lemma formMajorant_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) (x : 𝔰.G₁) :
    hF.complexData.formMajorant j p q F x = 0 := by
  -- An active point `y` (`IsActive`) would bound the products of the entries of both lists
  -- (`head_products_mem_ofSize`). There are none, so `formMajorant_sq_le` holds with the gain `0`.
  have h_cut : hF.complexData.IsCut F := hF.isCut_complexData
  obtain ⟨L, hL, hp, -⟩ := hF.exists_gauge_isHead j p q 0
  have h_small {r : ℕ → ℂˣ} {y : 𝔰.G₁} (hy : F y ≠ 0)
      (h_near : hF.complexData.IsNear j ((FloorGroups.weylElem j r)⁻¹ * y)) :
      ‖(∏ a ∈ range l, r a).val‖ ≤ ρ ^ (9 * 𝔰.n) := by
    obtain ⟨u, hu⟩ : hF.complexData.IsNear j y := h_cut.isNear_of_ne_zero hy
    exact (hF.mem_ofSize_gauge le_rfl).1
      (head_products_mem_ofSize (hF.gauge le_rfl).hasMatrixSize_boxSet hj h_near hu l hl)
  have no_active (y : 𝔰.G₁) : ¬ hF.complexData.IsActive j p q F x y := by
    rintro ⟨hy, near_p, near_q⟩
    rcases h_big with big_p | big_q
    · exact big_p.not_ge (h_small (fun h ↦ hy (by simp [h])) near_p)
    · exact big_q.not_ge (h_small (fun h ↦ hy (by simp [h])) near_q)
  have h_sq : hF.complexData.formMajorant j p q F x ^ 2 ≤
      0 ^ hF.complexData.volumeExponent * ∞ ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x :=
    formMajorant_sq_le (hF.gauge hL) h_cut hj hp (Set.mem_univ x) (fun _ ↦ le_top) le_top
      fun _ y h_active ↦ (no_active y h_active).elim
  simpa [hF.volumeExponent_eq, hF.mul_cube_lt_s.ne_zero] using h_sq

/-- Let `F` be a cut Bessel function (`hF`) and `l ≤ j ≤ 𝔰.ϱ`. If the product of the first `l`
entries of `p` or of `q` has modulus above `ρ ^ (9 * 𝔰.n)`, then the form `floorForm j p q F ω` of
floor `j` at the place datum `hF.complexData` is zero. This holds for every weight `ω` with
`‖ω x‖ ≤ 1` for all `x`. -/
lemma floorForm_eq_zero_of_lt (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) {l : ℕ}
    (hl : l ≤ j) (h_big : ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, p a).val‖ ∨
      ρ ^ (9 * 𝔰.n) < ‖(∏ a ∈ range l, q a).val‖) {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1) :
    hF.complexData.floorForm j p q F ω = 0 := by
  have h_modulus (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω = 0 :=
    le_zero_iff.1 ((hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω).trans_eq
      (hF.formMajorant_eq_zero_of_lt hj hl h_big x))
  have h_le : ‖hF.complexData.floorForm j p q F ω‖ₑ ≤ hF.complexData.headDensity j p q *
      ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure :=
    enorm_floorForm_le ω
  simpa [h_modulus] using h_le

/-! ### Deep vectors and dyadic shells -/

/-! ### Summation over the shells -/

/-- Remote positions. Let `F` be a cut Bessel function and `p`, `q` heads of length `j ≤ ϱ` for the
gauge of size `L ≥ ρ`. Let `1 ≤ t`. Integrate the majorant `formMajorant` over the positions `x`
that are not in `positionBall` at the scale `t L ^ (11 n)`, meaning some entry of `x - 1` has
modulus above that scale to the power `99 n`. This integral, times `formConst` and `headDensity`, is
at most `scaledVolumeRatio * L ^ (10 ^ 9 n ^ 4) * ρ ^ (24 k) * t ^ (10 ^ 8 n ^ 4) / t ^ s`. -/
lemma formConst_mul_setLIntegral_compl_positionBall_le [Nonempty I]
    (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ)
    {hL : ρ ≤ L} (hp : (hF.gauge hL).IsHead j p) (hq : (hF.gauge hL).IsHead j q) (ht : 1 ≤ t) :
    ‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x in (positionBall 𝔰 (t * L ^ (11 * 𝔰.n)))ᶜ,
          hF.complexData.formMajorant j p q F x ∂hF.complexData.groupMeasure) ≤
      .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
  -- These positions have a deep vector; apply the sum over all shells to the majorant on them.
  obtain ⟨two_le_L, one_le_L⟩ : 2 ≤ L ∧ 1 ≤ L := by grind [hF.four_le]
  have one_le_card : (1 : ℝ≥0∞) ≤ card I := mod_cast card_pos
  rw [← lintegral_indicator (measurableSet_positionBall _).compl]
  refine (le_mul_of_one_le_left' one_le_card).trans
    (hF.formConst_mul_lintegral_le hj hp hq ht (Set.indicator_le_self _ _) fun _ x ↦ ?_)
  by_cases hx : x ∈ positionBall 𝔰 (t * L ^ (11 * 𝔰.n))
  · simp [hx]
  have h_radius : (t * L ^ (11 * 𝔰.n))⁻¹ ≤ t⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    gcongr
    exact two_le_L.trans (le_self_pow₀ one_le_L (by lia))
  have h_deep : hF.complexData.HasDeepVector j p q F x (.ofReal t⁻¹ ^ 2)⁻¹ :=
    hF.hasDeepVector_of_notMem hj hp hq (le_mul_of_one_le_left (by positivity) ht) h_radius hx
  have ρ_pos : 0 < ρ := by linarith [hF.four_le]
  let V : ℝ := (π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n)
  rw [Set.indicator_of_mem hx]
  calc hF.complexData.formMajorant j p q F x ^ 2
      ≤ (.ofReal t⁻¹ ^ 2) ^ s * .ofReal V ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        simpa only [hF.volumeExponent_eq] using (hF.gauge hL).formMajorant_sq_le_of_hasDeepVector
          hF.isCut_complexData hj hp ⟨⟩ (hF.floorMassLe hj) hF.one_le_massBound h_deep
    _ = .ofReal (V / t ^ s) ^ 2 * (hF.gauge hL).weightedSquareProduct j p q F x := by
        rw [div_eq_mul_inv, ← inv_pow, ofReal_mul (q := t⁻¹ ^ s) (by positivity),
          ofReal_pow (by positivity) s]
        ring

/-- Let `F` be a cut Bessel function with base `b`, let `j ≤ ϱ` be a floor, `p`, `q` lists of units,
`y` a unit and `ω` a weight of modulus at most one on G₁. At a position `x`, `formIntegrandL1Norm`
is the integral of the modulus of the integrand of the form `floorForm j p q F ω` of floor `j`, and
`Γ.weightedSquareProduct` is the product of the second moments of its two correlations, with the
constants of the gauge `Γ`. Suppose that for every gauge in which `p` is a head of length `j` the
square of the first is at most the second times `(π / ‖y‖) ^ (2 (k - 5))`, which is the value at the
place ℂ of the power in `h_local`. Then the modulus of the form, normalised by `formConst`, times
the dimension `card I` is at most `scaledVolumeRatio * b ^ (2000 n ^ 9)` times
`dampedPower (k - n ^ 7) ‖y‖⁻¹` times the weights `New.headWeight` of `p` and `q`. -/
lemma norm_floorForm_le [Nonempty I] (hF : IsCutBessel F rep ρ s b F₀ f) (hj : j ≤ 𝔰.ϱ) (y : ℂˣ)
    {ω : 𝔰.G₁ → ℂ} (hω : ∀ x : 𝔰.G₁, ‖ω x‖ ≤ 1)
    (h_local : ∀ Γ : Gauge hF.complexData, Γ.IsHead j p → ∀ {x : 𝔰.G₁},
      hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
        (complexPlace.kernelBound / complexPlace.modulus y) ^ card hF.complexData.FreeIndex *
          Γ.weightedSquareProduct j p q F x) :
    card I * ‖hF.formConst * hF.complexData.floorForm j p q F ω‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) j q) := by
  -- Apply `formConst_mul_lintegral_le` with `t = max 1 (ρ ^ 24 * ‖y‖)` in a gauge for both heads.
  -- The weights of the heads pay the size `L` of the gauge if their partial products are at most
  -- `R`; if not, the form is `0` (`floorForm_eq_zero_of_lt`).
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have y_pos : 0 < ‖(y : ℂ)‖ := y.norm_pos
  set R : ℝ := b ^ (60 * 𝔰.n ^ 2)
  set H : ℝ := headWeight R (𝔰.n ^ 6) j p * headWeight R (𝔰.n ^ 6) j q
  have H_nonneg : 0 ≤ H := mul_nonneg (headWeight_nonneg ..) (headWeight_nonneg ..)
  have bound_nonneg : 0 ≤ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
      dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H := by
    unfold scaledVolumeRatio volU dampedPower
    positivity
  by_cases! h_minors :
      ∃ l ≤ j, R < ‖(∏ a ∈ range l, p a).val‖ ∨ R < ‖(∏ a ∈ range l, q a).val‖
  · obtain ⟨l, hl, h_big⟩ := h_minors
    have pow_le_R : ρ ^ (9 * 𝔰.n) ≤ R := by
      have three_le_n : 3 ≤ 𝔰.n := Nat.succ_le_succ (le_trans (by norm_num) hF.ten_pow_le_varrho)
      rw [hF.rho_eq, ← pow_mul]
      exact pow_le_pow_right₀ one_le_b (by nlinarith)
    have form_eq : hF.complexData.floorForm j p q F ω = 0 :=
      hF.floorForm_eq_zero_of_lt hj hl (h_big.imp pow_le_R.trans_lt pow_le_R.trans_lt) hω
    rwa [form_eq, mul_zero, norm_zero, mul_zero]
  obtain ⟨L, hL, hp, hq, h_pay⟩ : ∃ L : ℝ, ∃ hL : ρ ≤ L, (hF.gauge hL).IsHead j p ∧
      (hF.gauge hL).IsHead j q ∧
      ∀ R : ℝ, (∀ l ≤ j, ‖(∏ a ∈ range l, p a).val‖ ≤ R ∧ ‖(∏ a ∈ range l, q a).val‖ ≤ R) →
        L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * (headWeight R (𝔰.n ^ 6) j p * headWeight R (𝔰.n ^ 6) j q) :=
    hF.exists_gauge_isHead j p q (𝔰.n ^ 6)
  have L_le : L ^ 𝔰.n ^ 6 ≤ ρ ^ 𝔰.n ^ 6 * H := h_pay R h_minors
  let t : ℝ := max 1 (ρ ^ 24 * ‖(y : ℂ)‖)
  have one_le_t : 1 ≤ t := le_max_left ..
  have h_major (x : 𝔰.G₁) :
      hF.complexData.formIntegrandL1Norm j p q F x ω ≤ hF.complexData.formMajorant j p q F x :=
    hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant hω
  -- For `1 < t` we have `t = ρ ^ 24 * ‖y‖`, and `h_local` gives the gain that
  -- `formConst_mul_lintegral_le` asks for.
  have h_gain (ht : 1 < t) (x : 𝔰.G₁) : hF.complexData.formIntegrandL1Norm j p q F x ω ^ 2 ≤
      .ofReal ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / t ^ s) ^ 2 *
        (hF.gauge hL).weightedSquareProduct j p q F x := by
    have exp_le : s ≤ 𝔰.k - 5 := by
      rw [hF.k_eq]
      lia
    have one_le_mul : 1 ≤ ρ ^ 24 * ‖(y : ℂ)‖ := ((lt_max_iff.1 ht).resolve_left (lt_irrefl 1)).le
    have t_eq : t = ρ ^ 24 * ‖(y : ℂ)‖ := max_eq_right one_le_mul
    have h_real : (π ^ 2 / ‖(y : ℂ)‖ ^ 2) ^ (𝔰.k - 5) ≤
        ((π * ρ ^ 24) ^ 𝔰.k * ρ ^ (9999 * 𝔰.n) / (ρ ^ 24 * ‖(y : ℂ)‖) ^ s) ^ 2 :=
      pi_sq_div_sq_pow_le (9999 * 𝔰.n) one_le_ρ y_pos one_le_mul exp_le (Nat.sub_le ..)
    grw [h_local (hF.gauge hL) hp, t_eq]
    gcongr 1
    -- At the place ℂ, `kernelBound` is `π ^ 2` and the modulus of `y` is `‖y‖ ^ 2`.
    simpa (disch := finiteness) [← ofReal_norm, ← toReal_le_toReal, div_pow, field,
      PlaceData.blockRank, Nat.sub_sub] using h_real
  rw [← ofReal_le_ofReal_iff bound_nonneg]
  calc
    _ = card I * (‖(hF.formConst : ℂ)‖ₑ * ‖hF.complexData.floorForm j p q F ω‖ₑ) := by
      rw [ofReal_mul (Nat.cast_nonneg _), ofReal_natCast, ofReal_norm, enorm_mul]
    _ ≤ card I * (‖(hF.formConst : ℂ)‖ₑ * (hF.complexData.headDensity j p q *
        ∫⁻ x, hF.complexData.formIntegrandL1Norm j p q F x ω ∂hF.complexData.groupMeasure)) := by
      grw [enorm_floorForm_le]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * L ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        t ^ (10 ^ 8 * 𝔰.n ^ 4) / t ^ s) := by
      grw [hF.formConst_mul_lintegral_le hj hp hq one_le_t h_major h_gain]
    _ ≤ .ofReal (𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) *
        dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(y : ℂ)‖⁻¹ * H) :=
      ofReal_le_ofReal (hF.shell_bound_le_dampedPower y_pos (one_le_ρ.trans hL) H_nonneg L_le)

end IsCutBessel

end ComplexShells

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealBandLimits
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Gauge end GRHReadable.New.Floors.Gauge
namespace GRHReadable.New.Floors.IsCutBessel end GRHReadable.New.Floors.IsCutBessel
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The normalized cell integral Ξ and the local bounds at ℂ for cut Bessel functions

This file defines the normalized cell integral Ξ at the chart of the top floor, proves that it is
continuous, and gives the descent from each floor to the one below. It bounds the mass on the bottom
floor by the position ball and remote positions, and proves decay in the frequency and for unequal
last entries. At the end, a cut Bessel function `F` of a Bessel function `W` satisfies the local
bounds `New.HasLocalBounds` read by the sieve, given bounds on the matrix coefficient of `W` and on
volumes of balls. The place ℂ lies over a real place of the totally real subfield, and the
docstrings call it a real place.

`New.HasLocalBounds` asks for a system of forms `New.SieveSystem` on floors `0, …, ϱ + 1`, each
below the top an integral of the next one.

Throughout `F` is the cut of the Bessel function `W`, n = ϱ + 1, k = card κ and r is the rank of G₁.

## Main definitions and results

* `New.Floors.IsCutBessel.norm_floorForm_zero_le`: the mass at a real place, by the position ball
  and remote positions.
* `New.Floors.IsCutBessel.norm_floorForm_wave_le`, `New.Floors.IsCutBessel.norm_floorForm_heads_le`:
  decay in the frequency and for unequal last entries.
* `New.Floors.exists_hasLocalBounds_of_isCutBessel`: the local bounds.

Notions from other files:
* `New.Shape.G₁`: The unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on κ, and one vector z with h(z, z) = −1. `New.Shape.Form.besselU`: The
  unipotent group 𝖴 of block upper unitriangular elements with middle block 1.
  `New.besselQuotMeasure` computes integrals over 𝖴∖G₁. The frame is (e₀, …, e_{ϱ-1}, z), where e_a,
  e*_a are the hyperbolic pairs of basis vectors, and `New.Shape.top` is the position of z.
  `New.realFrameGram` x is the matrix of the products h(f_a, x f_b) of the frame vectors f_a; its
  entries are the frame entries of x.
* `weylElem j p`: The Weyl element w_p, with e_a ↦ p_a e*_a and e*_a ↦ e_a / p̄_a for a < j.
  `New.wave`: The character c ↦ exp (c - c̄) of ℂ. `New.unitOrOne`: c as a unit if c ≠ 0, and 1
  otherwise.
* `New.Shape.scaledVolumeRatio`: The constant π ^ ((2ϱ + 1) k) · vol U(k) / vol U(r), where k = card
  κ and r is the rank of G₁. `New.dampedPower`: The gain r ^ K min(1, r)⁶.
* `New.Floors.IsCutBessel` (in `New.Spanning.Frames.RealShells`): the cut, at size ρ, of a
  normalised Bessel function of irreducible type, with the numerical constraints.
* `New.Floors.IsCutBessel.formConst` (in `New.Spanning.Frames.RealShells`): the normalising constant
  vol U(k) / vol U(r) / (λ · card I)² of the forms.

## Relation to the literature

The estimates supply the local bounds of the Bessel systems built in
`New.Spanning.Bessel.FillingData`.
-/

noncomputable section

namespace New.Floors

/-!
## The normalized cell integral Ξ and the top floor
-/

section BandLimits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fintype _root_.GRHReadable.New.RealPlace _root_.Real _root_.ENNReal _root_.InnerProductSpace _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.IsCutBessel _root_.GRHReadable.Function _root_.Function _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Gauge

variable {𝔰 : Shape} {s : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {ρ b : ℝ} {f : ℕ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}

/-- Descent on the top floor ϱ. Let `F` be a cut Bessel function, φ a measurable function on ℂ with
|φ| ≤ 1, and `p`, `q` lists of units. Let p_c and q_c be these lists with the entry at position ϱ
set to c (to 1 if c = 0), and let Φ(c) = φ(c) ⟪Ξ(p_c), Ξ(q_c)⟫, where Ξ =
`normalizedCellIntegral F`. Then Φ is Lebesgue integrable on ℂ, and its integral is `formConst`
times the form `floorForm` of floor ϱ at `p`, `q` with the weight x ↦ φ(h(z, x z)). -/
lemma IsCutBessel.descent_last_entry_of_norm_le_one [Nonempty I] (hF : IsCutBessel F rep ρ s b W f)
    (p q : ℕ → ℂˣ) {φ : ℂ → ℂ} (hφ : Measurable φ) (hφ_le : ∀ c : ℂ, ‖φ c‖ ≤ 1) :
    let Φ (c : ℂ) : ℂ := φ c *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ φ (realFrameGram x 𝔰.top 𝔰.top) := by
  -- Apply `integrable_and_integral_succ_eq_mul_floorForm` with the chart `cellChart` and the
  -- density `cellDensity`; it remains to identify the integrand at each unit `z`.
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩,
    measure_eq : hF.complexData.groupMeasure = hF.haarRatio • volume, -⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  obtain ⟨L, hL, head_p, head_q, -⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  have density_lt_top : ∀ᵐ c : ℂ, cellDensity 𝔰 𝔰.ϱ c < ∞ := by simp [cellDensity]
  have floor_eq : hF.complexData.floorMeasure (𝔰.top : ℕ) =
      (volume.withDensity (cellDensity 𝔰 𝔰.ϱ)).map (fun c : ℂ ↦ (cellChart 𝔰 𝔰.ϱ c)⁻¹) ∗ₘ
        hF.complexData.measureH :=
    (ite_eq_right (by simp)).trans (ite_eq_left rfl)
  have support_H : ∀ᵐ h ∂hF.complexData.measureH,
      h ∈ partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top :=
    hF.complexData.ae_measureH_mem_besselH.mono partialUnitriangularGroup_inf_floorGroup_last.ge
  refine integrable_and_integral_succ_eq_mul_floorForm hF.gauge hF.isCut_complexData 𝔰.top hφ hφ_le
    (hF.lintegral_formMajorant_ne_top le_rfl) support_H density_lt_top floor_eq
    (Place.ae_isUnit.mono ?_)
  rintro _ ⟨z, rfl⟩
  by_cases! norm_z : ‖z.val‖ ≤ 1
  · -- Both the normalising factor and the density vanish.
    simp [normalizedCellIntegral, norm_z, hF.k_eq, normalizedOrbitalIntegral, cellDensity,
      sqrt_eq_zero']
  -- On the right both measures are `groupMeasure`, which is `haarRatio` times `volume`.
  have top_stack :
      (hF.complexData.measureH ∗ₘ hF.complexData.floorMeasure (𝔰.top : ℕ)) ∗ₘ
        hF.complexData.partialGroupMeasure 0 (𝔰.top : ℕ) = hF.complexData.groupMeasure := by
    rw [show (𝔰.top : ℕ) = 𝔰.ϱ from rfl, ← partialGroupMeasure_top]
    simp [descConv_add]
  rw [top_stack, measure_eq]
  -- The Gram form is a double integral for `volume`; substitute (y, y x).
  let σ : (𝔰.middleGram (1 : ℂ)).G := cellChart 𝔰 𝔰.ϱ z
  have integral_eq :
      ∫ y : (𝔰.middleGram (1 : ℂ)).G × (𝔰.middleGram (1 : ℂ)).G, ⟪F y.1, F y.2⟫_ℂ *
          ⟪F (σ⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * y.2), F (σ⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * y.1)⟫_ℂ
          ∂volume.prod volume =
        ∫ y : (𝔰.middleGram (1 : ℂ)).G × (𝔰.middleGram (1 : ℂ)).G,
          hF.complexData.partialCorrelationProduct (𝔰.ϱ + 1) F y.1
            ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
            (weylElem 𝔰.ϱ p * σ) y.2 ∂volume.prod volume := by
    rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
    simp only [σ, hF.partialCorrelationProduct_top_eq p q cellChart_mem_floorGroup, comp_def]
  -- The constants agree: `haarRatio` cancels against `formConst`, and `Shape.openCellConst` is
  -- the constant of `cellDensity` times the ratio of volumes in `formConst`.
  let N (r : ℕ → ℂˣ) : ℝ := √𝔰.openCellConst * √(‖z.val‖ ^ 2 - 1) ^ (𝔰.k - 1) / card I *
    ∏ a ∈ range 𝔰.ϱ, ‖(update r 𝔰.ϱ z a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))
  have const_eq : N q * N p = hF.formConst * ((hF.complexData.headDensity 𝔰.ϱ p q).toReal *
      (cellDensity 𝔰 𝔰.ϱ z).toReal * (hF.haarRatio.toReal * hF.haarRatio.toReal)) := by
    have density_eq : (cellDensity 𝔰 𝔰.ϱ z).toReal =
        2 * π ^ 𝔰.k / (𝔰.k - 1).factorial * max (‖z.val‖ ^ 2 - 1) 0 ^ (𝔰.k - 1) := by
      rw [cellDensity, ite_eq_right (lt_irrefl _), toReal_ofReal (by positivity), posPart_def]
    rw [density_eq]
    simp [N, headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div, ← sqrt_eq_rpow, mul_pow,
      prod_mul_distrib]
    grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  -- Both sides are φ z times the constant times the integral.
  simp [normalizedCellIntegral, inner_besselOrbitalIntegral _ hF.isCut_complexData
    F.continuous_toFun head_p
      head_q, prod_smul_left, prod_smul_right,
    realFrameGram_cellChart norm_z, mul_left_comm _ (φ _), ← mul_assoc _ _ (integral ..),
    normalizedOrbitalIntegral, cellChart_mem_floorGroup, weylRatio]
  rw [integral_eq]
  congr 2
  exact_mod_cast const_eq

/-- Descent on the top floor for the character `wave c = exp (c - c̄)`. Give `p` and `q` the common
entry c at position ϱ. The integral over c of `wave (ξ c)` times the Gram form of
`normalizedCellIntegral` converges. It is `formConst` times the form of floor ϱ with the weight
x ↦ `wave` (ξ h(z, x z)). -/
lemma IsCutBessel.integrable_and_integral_wave_mul_inner_normalizedCellIntegral [Nonempty I]
    (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let Φ (c : ℂ) : ℂ := wave (ξ * c) *
      ⟪normalizedCellIntegral F (update p 𝔰.ϱ (unitOrOne c)),
        normalizedCellIntegral F (update q 𝔰.ϱ (unitOrOne c))⟫_ℂ
    Integrable Φ ∧
    ∫ c : ℂ, Φ c = hF.formConst *
      hF.complexData.floorForm 𝔰.ϱ p q F fun x : 𝔰.G₁ ↦ wave (ξ * realFrameGram x 𝔰.top 𝔰.top) :=
  hF.descent_last_entry_of_norm_le_one p q (φ := fun c ↦ wave (ξ * c)) (by fun_prop [wave])
    fun c ↦ (norm_wave (ξ * c)).le

/-!
## The mass on the bottom floor, decay, and the local bounds
-/

/-- For a cut Bessel function `F` and `x` in G₁, the number `formIntegrandL1Norm` that bounds the
form of floor `0` with weight `1` at the position `x` is λ² |∫_{𝖴∖G₁} ⟪F(y), F(y x)⟫ dy|². The
integral is the matrix coefficient `quotientPairing F F x`, and λ = `haarRatio` is the ratio of the
measure of the place datum to the Haar measure of G₁. The value does not depend on the lists `p`,
`q`. -/
lemma IsCutBessel.formIntegrandL1Norm_zero_eq (hF : IsCutBessel F rep ρ s b W f) (p q : ℕ → ℂˣ)
    (x : 𝔰.G₁) :
    hF.complexData.formIntegrandL1Norm 0 p q F x 1 = hF.haarRatio ^ 2 * ‖quotientPairing F F x‖ₑ ^
      2 := by
  obtain ⟨⟨-, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -, h_unfold, -⟩ :=
    hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  let c (y : 𝔰.G₁) : ℂ := ⟪F y, F (y * x)⟫_ℂ
  have c_meas : Measurable c := by fun_prop
  have c_inv (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) : c (u * y) = c y := by
    simp only [c, mul_assoc u, (hF.isBesselFunction .cut).map_unipotent_mul u hu, inner_smul_left,
      inner_smul_right]
    simp [← mul_assoc, Complex.mul_conj']
  -- The integrand `c` is left invariant under `𝖴`, so its law for the floors is `hF.haarRatio`
  -- times its law on the quotient.
  have h_law : (hF.complexData.quotientMeasureFrom 0).map c = hF.haarRatio • besselQuotMeasure.map
    c := by
    refine ext_of_lintegral _ fun g hg ↦ ?_
    have g_inv : besselU.FixesLeft fun y : 𝔰.G₁ ↦ g (c y) := fun u hu y ↦ congrArg g (c_inv u hu y)
    rw [lintegral_smul_measure, lintegral_map hg c_meas, lintegral_map hg c_meas]
    exact h_unfold (fun y ↦ g (c y)) (hg.comp c_meas) g_inv
  have h_pairing : hF.complexData.partialCorrelation 0 (frameCorrelation F 1) 1 x =
      hF.haarRatio.toReal • quotientPairing F F x :=
    calc
      _ = ∫ y, c y ∂hF.complexData.quotientMeasureFrom 0 := by simp [c, partialCorrelation]
      _ = ∫ z, z ∂(hF.complexData.quotientMeasureFrom 0).map c :=
        (integral_map c_meas.aemeasurable aestronglyMeasurable_id).symm
      _ = hF.haarRatio.toReal • ∫ z, z ∂besselQuotMeasure.map c := by
        rw [h_law, integral_smul_measure]
      _ = _ := by
        rw [integral_map (f := fun z ↦ z) c_meas.aemeasurable aestronglyMeasurable_id,
          quotientPairing]
  -- At floor `0` the Weyl elements are trivial, so the two factors of the integrand are conjugate.
  have h_square : hF.complexData.formIntegrandL1Norm 0 p q F x 1 =
      ‖hF.complexData.partialCorrelation 0 (frameCorrelation F 1) 1 x‖ₑ ^ 2 := by
    simp [formIntegrandL1Norm, descConv, ← partialCorrelationProduct_eq hF.gauge
      hF.isCut_complexData,
      partialCorrelationProduct, sq, weylRatio]
  rw [h_square, h_pairing, enorm_smul, mul_pow, Real.enorm_of_nonneg toReal_nonneg,
    ofReal_toReal ratio_ne_top]

/-- Let `F` be a cut Bessel function (`IsCutBessel`) with box radius `ρ` and base `b`. Let
n = ϱ + 1, where ϱ is the number of hyperbolic planes of `𝔰`, and let r be the rank of G₁. If `x`
lies in the position ball at the scale `T = b ^ (6 r) * ρ ^ (11 n)`, that is, the entries of `x - 1`
have modulus at most `T ^ (99 n)`, then the matrix of `x` has operator norm at most
`b ^ (700 n r)`. -/
lemma IsCutBessel.norm_le_of_mem_positionBall (hF : IsCutBessel F rep ρ s b W f) {x : 𝔰.G₁}
    (hx : x ∈ positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))) :
    ‖(x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ b ^ (700 * 𝔰.n * 𝔰.r) := by
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have one_le_ρ : 1 ≤ ρ := by linarith [hF.four_le]
  have ρ_le : ρ ≤ b ^ (7 * 𝔰.n) := hF.rho_le_pow
  let X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := x
  let R : ℝ := (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)) ^ (99 * 𝔰.n)
  have one_le_R : 1 ≤ R :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_b) (one_le_pow₀ one_le_ρ))
  have h_entries : ‖X - 1‖ ≤ 𝔰.r * 𝔰.r * R := l2_opNorm_le_of_apply hx
  have rank_sq_le : (𝔰.r : ℝ) * 𝔰.r + 1 ≤ ρ ^ 2 := by
    nlinarith [hF.eight_mul_r_le_rho, hF.four_le, Nat.cast_nonneg (α := ℝ) 𝔰.r]
  have cube_le : 10 ^ 9 * 𝔰.n ^ 3 ≤ 𝔰.r := hF.mul_cube_lt_s.le.trans (by grind [hF.r_eq_add])
  calc ‖X‖ ≤ ‖X - 1‖ + 1 := by simpa using norm_add_le (X - 1) 1
    _ ≤ (𝔰.r * 𝔰.r + 1) * R := by linarith
    _ ≤ ρ ^ 2 * R := by gcongr
    _ ≤ (b ^ (7 * 𝔰.n)) ^ 2 * (b ^ (6 * 𝔰.r) * (b ^ (7 * 𝔰.n)) ^ (11 * 𝔰.n)) ^ (99 * 𝔰.n) := by
      unfold R
      gcongr
    _ ≤ b ^ (700 * 𝔰.n * 𝔰.r) := by
      simp only [← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ one_le_b ?_
      -- Exponents: `14 n + 7623 n ^ 3 ≤ 106 n r`, as `10 ^ 9 n ^ 3 ≤ r`.
      have one_le_n : 1 ≤ 𝔰.n := Nat.succ_pos _
      generalize 𝔰.n = n, 𝔰.r = r at *
      nlinarith [Nat.le_self_pow three_ne_zero n]

/-- Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and `deg > 0`. Suppose that the matrix
coefficient `quotientPairing W W` has squared `L²` norm at most `(card I) ^ 2 / deg`, and that the
ball of radius `T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then on the position
ball at the scale `b ^ (6 r) * ρ ^ (11 n)` the matrix coefficient of `F` has squared `L²` norm at
most `(1 + b⁻¹ ^ 12) ^ 2 (card I) ^ 2 / deg`. -/
lemma IsCutBessel.setLIntegral_quotientPairing_sq_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∫⁻ x : 𝔰.G₁ in positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n)),
        ‖quotientPairing F F x‖ₑ ^ 2 ≤
      .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2 := by
  -- Compare with the coefficient of `W`, which has norm at most `card I / √deg`; the difference is
  -- small at every position of a set of bounded volume.
  have hb : 2 ≤ b := hF.two_le_b
  have one_le_b : 1 ≤ b := one_le_two.trans hb
  set C : Set 𝔰.G₁ := positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))
  let ε : ℝ≥0∞ := .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f))
  let α : ℝ≥0∞ := .ofReal √deg⁻¹ * card I
  have α_sq : α ^ 2 = .ofReal deg⁻¹ * card I ^ 2 := by
    rw [mul_pow, ← ofReal_pow (sqrt_nonneg _), sq_sqrt (by positivity)]
  have h_meas : StronglyMeasurable (quotientPairing W W) := .integral_prod_right (by fun_prop)
  have h_schur : ∫⁻ x in C, ‖quotientPairing W W x‖ₑ ^ 2 ≤ α ^ 2 := by
    grw [setLIntegral_le_lintegral, h_coeff, α_sq]
  let T : ℝ := b ^ (700 * 𝔰.n * 𝔰.r)
  let V : ℝ := T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)
  have h_volume : volume C ≤ .ofReal deg⁻¹ * .ofReal V := by
    grw [← h_ball T (one_le_pow₀ one_le_b), ← mul_assoc, ← ofReal_mul (by positivity),
      inv_mul_cancel₀ deg_pos.ne', ofReal_one, one_mul]
    exact measure_mono fun x hx ↦ hF.norm_le_of_mem_positionBall hx
  have h_small : (2 * ε) ^ 2 * .ofReal V ≤ .ofReal (b⁻¹ ^ 12) ^ 2 := by
    have one_le_r : 1 ≤ 𝔰.r := Fintype.card_pos
    grw [← ofReal_pow (by positivity), ← sq_error_mul_ballBound_le hb (by lia) one_le_r h_degree,
      ofReal_mul (sq_nonneg _), ofReal_pow (by positivity) 2, ofReal_mul zero_le_two, ofReal_ofNat]
  have h_change : ∫⁻ _ in C, (2 * (ε * card I)) ^ 2 ≤ (.ofReal (b⁻¹ ^ 12) * α) ^ 2 :=
    calc _ ≤ (2 * (ε * card I)) ^ 2 * (.ofReal deg⁻¹ * .ofReal V) := by
          grw [setLIntegral_const, h_volume]
      _ = (2 * ε) ^ 2 * .ofReal V * α ^ 2 := by
          rw [α_sq]
          ring
      _ ≤ (.ofReal (b⁻¹ ^ 12) * α) ^ 2 := by grw [h_small, ← mul_pow]
  calc
    _ ≤ ∫⁻ x in C, (‖quotientPairing W W x‖ₑ + 2 * (ε * card I)) ^ 2 := by
      refine lintegral_mono fun x ↦ pow_le_pow_left' ?_ 2
      grw [← hF.enorm_quotientPairing_sub_le x, ← enorm_add_le, add_sub_cancel]
    _ ≤ (α + .ofReal (b⁻¹ ^ 12) * α) ^ 2 :=
      lintegral_add_sq_le (by fun_prop) aemeasurable_const h_schur h_change
    _ = (1 + .ofReal (b⁻¹ ^ 12)) ^ 2 * (.ofReal deg⁻¹ * card I ^ 2) := by
      rw [← one_add_mul, mul_pow, α_sq]
    _ = .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2 := by
      rw [div_eq_mul_inv, ofReal_mul (sq_nonneg _), ofReal_pow (by positivity) 2,
        ofReal_add zero_le_one (by positivity), ofReal_one, mul_assoc]

/-- Let `ρ`, `s`, `b` be the sizes of a cut Bessel function, Θ = `scaledVolumeRatio` the constant of
the local bounds, `deg * Θ ≤ b ^ (4 r²)` and `t = b ^ (6 r)`. Then
`Θ ρ ^ (10⁹ n⁴) ρ ^ (24 k) t ^ (10⁸ n⁴) / t ^ s`, which bounds the contribution of the remote
positions, is at most `b⁻¹ ^ 12 / deg`. -/
lemma IsCutBessel.scaledVolumeRatio_mul_pow_div_pow_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg) (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2)) :
    𝔰.scaledVolumeRatio * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      (b ^ (6 * 𝔰.r)) ^ (10 ^ 8 * 𝔰.n ^ 4) / (b ^ (6 * 𝔰.r)) ^ s ≤ b⁻¹ ^ 12 / deg := by
  have one_le_b : 1 ≤ b := one_le_two.trans hF.two_le_b
  have ρ_nonneg : 0 ≤ ρ := by linarith [hF.four_le]
  have ρ_le : ρ ≤ b ^ (7 * 𝔰.n) := hF.rho_le_pow
  have const_le : 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) / deg := (le_div_iff₀' deg_pos).2 deg_le
  let E : ℕ := 4 * 𝔰.r ^ 2 + 7 * 𝔰.n * (10 ^ 9 * 𝔰.n ^ 4) + 7 * 𝔰.n * (24 * 𝔰.k) +
    6 * 𝔰.r * (10 ^ 8 * 𝔰.n ^ 4)
  have exponent_le : E + 12 ≤ 6 * 𝔰.r * s := by
    -- Use `r = s + 5 n + 5`, `k = s + 3 n + 6` and `10 ^ 10 n ^ 4 ≤ s`.
    simp only [E, hF.r_eq_add, hF.k_eq]
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = 10 ^ 10 * 𝔰.n ^ 4 + d := exists_add_of_le hF.mul_pow_four_le_s
    lia
  calc
    _ ≤ b ^ (4 * 𝔰.r ^ 2) / deg * (b ^ (7 * 𝔰.n)) ^ (10 ^ 9 * 𝔰.n ^ 4) *
        (b ^ (7 * 𝔰.n)) ^ (24 * 𝔰.k) * (b ^ (6 * 𝔰.r)) ^ (10 ^ 8 * 𝔰.n ^ 4) /
          (b ^ (6 * 𝔰.r)) ^ s := by gcongr
    _ = b ^ E / b ^ (6 * 𝔰.r * s) / deg := by
      simp only [E, pow_add, pow_mul b (7 * 𝔰.n), pow_mul b (6 * 𝔰.r), div_eq_mul_inv]
      ac_rfl
    _ ≤ b ^ E / b ^ (E + 12) / deg := by gcongr
    _ = b⁻¹ ^ 12 / deg := by field

variable [Nonempty I]

/-- The normalising constant `formConst` = vol U(k) / vol U(r) / (λ · card I)², times
(λ · card I)², is vol U(k) / vol U(r). Its product with the ratio λ = `haarRatio` of the Haar
measures is at most `1`. -/
lemma IsCutBessel.enorm_formConst_mul_le_one (hF : IsCutBessel F rep ρ s b W f) :
    ‖(hF.formConst : ℂ)‖ₑ * hF.haarRatio * (hF.haarRatio * card I) ^ 2 ≤ 1 := by
  obtain ⟨⟨ratio_ne_zero : hF.haarRatio ≠ 0, ratio_ne_top : hF.haarRatio ≠ ∞⟩, -, -,
    ratio_le : .ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
  simpa [← toReal_le_toReal, field, formConst, mul_eq_top, le_of_lt, ratio_ne_zero,
    ratio_ne_top, abs_of_pos] using ratio_le

/-- The mass at a real place. Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and `deg > 0`.
Suppose that the matrix coefficient `quotientPairing W W` has squared `L²` norm at most
`(card I) ^ 2 / deg`, that `deg * scaledVolumeRatio ≤ b ^ (4 r²)`, and that the ball of radius
`T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then the form `floorForm 0` of
floor `0` with weight `1`, times the normalising constant `formConst`, has modulus at most
`(1 + b⁻¹ ^ 10) / deg` for all lists `p`, `q`. -/
lemma IsCutBessel.norm_floorForm_zero_le (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) (p q : ℕ → ℂˣ) :
    ‖hF.formConst * hF.complexData.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by
  -- Split the positions at the scale `b ^ (6 r) * ρ ^ (11 n)` into those in the position ball and
  -- remote ones.
  have hb : 2 ≤ b := hF.two_le_b
  let C : Set 𝔰.G₁ := positionBall 𝔰 (b ^ (6 * 𝔰.r) * ρ ^ (11 * 𝔰.n))
  let μ : Measure 𝔰.G₁ := hF.complexData.groupMeasure
  let c : ℝ≥0∞ := ‖(hF.formConst : ℂ)‖ₑ
  let Φ (x : 𝔰.G₁) : ℝ≥0∞ := hF.complexData.formIntegrandL1Norm 0 p q F x 1
  have close_le : c * ∫⁻ x in C, Φ x ∂μ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by
    obtain ⟨⟨-, ratio_ne_top : hF.haarRatio ≠ ∞⟩, μ_eq : μ = hF.haarRatio • volume, -⟩ :=
      hF.haarRatio_ne_zero_and_groupMeasure_eq_smul
    calc
      _ = c * (hF.haarRatio * (hF.haarRatio ^ 2 * ∫⁻ x in C, ‖quotientPairing F F x‖ₑ ^ 2)) := by
          simp only [Φ, hF.formIntegrandL1Norm_zero_eq]
          rw [μ_eq, setLIntegral_smul_measure, lintegral_const_mul' _ _ (pow_ne_top ratio_ne_top),
            smul_eq_mul]
      _ ≤ c * (hF.haarRatio * (hF.haarRatio ^ 2 *
            (.ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) * card I ^ 2))) := by
          grw [hF.setLIntegral_quotientPairing_sq_le deg_pos h_coeff h_ball h_degree]
      _ = c * hF.haarRatio * (hF.haarRatio * card I) ^ 2 *
            .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by ring
      _ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) := by grw [hF.enorm_formConst_mul_le_one, one_mul]
  -- At floor `0` every list is a head, and `headDensity` is an empty product.
  have density_eq : hF.complexData.headDensity 0 p q = 1 := by rw [headDensity, prod_range_zero]
  have remote_le : c * ∫⁻ x in Cᶜ, Φ x ∂μ ≤ .ofReal (b⁻¹ ^ 12 / deg) := by
    have head (l : ℕ → ℂˣ) : hF.gauge.IsHead 0 l := by simp [Size.IsHead, Size.zero_one_mem_ofSize]
    have Φ_le (x : 𝔰.G₁) : Φ x ≤ hF.complexData.formMajorant 0 p q F x :=
      hF.isCut_complexData.formIntegrandL1Norm_le_formMajorant (by simp)
    have one_le_scale : 1 ≤ b ^ (6 * 𝔰.r) := one_le_pow₀ (one_le_two.trans hb)
    calc
      _ ≤ c * (hF.complexData.headDensity 0 p q *
            ∫⁻ x in Cᶜ, hF.complexData.formMajorant 0 p q F x ∂μ) := by
          grw [density_eq, one_mul, lintegral_mono Φ_le]
      _ ≤ .ofReal (b⁻¹ ^ 12 / deg) :=
          (hF.formConst_mul_setLIntegral_compl_positionBall_le zero_le (head p) (head q)
            one_le_scale).trans
            (ofReal_le_ofReal (hF.scaledVolumeRatio_mul_pow_div_pow_le deg_pos deg_le))
  rw [← ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = c * ‖hF.complexData.floorForm 0 p q F 1‖ₑ := by rw [ofReal_norm, enorm_mul]
    _ ≤ c * ∫⁻ x, Φ x ∂μ := by grw [enorm_floorForm_le, density_eq, one_mul]
    _ = c * ∫⁻ x in C, Φ x ∂μ + c * ∫⁻ x in Cᶜ, Φ x ∂μ := by
      rw [← mul_add, lintegral_add_compl _ (measurableSet_positionBall _)]
    _ ≤ .ofReal ((1 + b⁻¹ ^ 12) ^ 2 / deg) + .ofReal (b⁻¹ ^ 12 / deg) :=
      add_le_add close_le remote_le
    _ ≤ .ofReal ((1 + b⁻¹ ^ 10) / deg) := by
      grw [← ofReal_add (by positivity) (by positivity), ← add_div,
        one_add_inv_pow_twelve_sq_add_le hb]

/-- For a cut Bessel function `F`, lists `p`, `q`, a floor `i ≤ ϱ` and a frequency `ν ≠ 0`, take the
form of floor `i`, normalised by `formConst`, whose weight is the character `wave` of `ν` times the
diagonal frame entry number `i`. Its modulus times the dimension `card I` is at most
`scaledVolumeRatio * b ^ (2000 n ^ 9)` times the decay `dampedPower (k - n ^ 7) ‖ν‖⁻¹` times the
weights `headWeight` of `p` and `q`. -/
theorem IsCutBessel.norm_floorForm_wave_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ) :
    card I * ‖hF.formConst * hF.complexData.floorForm i p q F
        fun x : 𝔰.G₁ ↦ wave (ν * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_le hi⟩)‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i q) :=
  hF.norm_floorForm_le hi ν (fun _ ↦ (norm_wave _).le) fun Γ hp ↦
    Γ.formIntegrandL1Norm_sq_le_of_char hF.isCut_complexData hi hp trivial fun _ _ ↦ rfl

/-- Decay for unequal last entries at a real place. If `i + 1 ≤ ϱ` and `ν = (p i)⁻¹ - (q i)⁻¹` is
not zero, the modulus of the form of floor `i + 1` with weight `1`, normalised by `formConst`, times
the dimension `card I` is at most `scaledVolumeRatio * b ^ (2000 n ^ 9)` times the decay
`dampedPower (k - n ^ 7) ‖ν‖⁻¹` times the weights `headWeight` of `p` and `q`. -/
theorem IsCutBessel.norm_floorForm_heads_le (hF : IsCutBessel F rep ρ s b W f) {i : ℕ}
    (hi : i + 1 ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) (ν : ℂˣ)
    (hν : (ν : ℂ) = ((p i)⁻¹ : ℂˣ) - ((q i)⁻¹ : ℂˣ)) :
    card I * ‖hF.formConst * hF.complexData.floorForm (i + 1) p q F 1‖ ≤
      𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖(ν : ℂ)‖⁻¹ *
        (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) p *
          headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) (i + 1) q) :=
  hF.norm_floorForm_le hi ν (by simp) fun Γ hp ↦
    Γ.formIntegrandL1Norm_sq_le_of_heads hF.isCut_complexData hi hp trivial rfl (by simp [hν])

/-- Let `F` be the cut of `W` in degree `f ≥ 4000 n`, and let `deg > 0` play the part of a formal
degree: the matrix coefficient `quotientPairing W W` has squared `L²` norm at most
`(card I) ^ 2 / deg`. Suppose also that `deg * scaledVolumeRatio ≤ b ^ (4 r²)` and that the ball of
radius `T ≥ 1` in G₁ has volume at most `T ^ (9 r²) b ^ (99 r²) / deg`. Then there are forms `J i`
on pairs of lists with the local bounds `HasLocalBounds`: each form below the top is an integral of
the next, whose `wave` transform in the entry `i` decays in the frequency; `J (i + 1) p q` decays in
`(p i)⁻¹ - (q i)⁻¹` for `i < ϱ`; the bottom form has modulus at most `(1 + b⁻¹ ^ 10) / deg`; and the
top form `J (ϱ + 1)` is continuous, and positive semidefinite on lists with a common last entry. -/
lemma exists_hasLocalBounds_of_isCutBessel (hF : IsCutBessel F rep ρ s b W f) {deg : ℝ}
    (deg_pos : 0 < deg)
    (h_coeff : ∫⁻ x : 𝔰.G₁, ‖quotientPairing W W x‖ₑ ^ 2 ≤ .ofReal deg⁻¹ * card I ^ 2)
    (deg_le : deg * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2))
    (h_ball : ∀ T : ℝ, T ≥ 1 →
      .ofReal deg * volume {g : 𝔰.G₁ | ‖(g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ T} ≤
        ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)))
    (h_degree : 4000 * 𝔰.n ≤ f) :
    ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ, HasLocalBounds b F deg J := by
  -- The forms are the normalised forms of the floors `i ≤ ϱ` and the Gram form of
  -- `normalizedCellIntegral` on top.
  let J (i : ℕ) (p q : ℕ → ℂˣ) : ℂ :=
    if i ≤ 𝔰.ϱ then hF.formConst * hF.complexData.floorForm i p q F 1
    else ⟪normalizedCellIntegral F p, normalizedCellIntegral F q⟫_ℂ
  have J_floor {i : ℕ} (hi : i ≤ 𝔰.ϱ) (p q : ℕ → ℂˣ) :
      J i p q = hF.formConst * hF.complexData.floorForm i p q F 1 := ite_eq_left hi
  have J_top (p q : ℕ → ℂˣ) : J (𝔰.ϱ + 1) p q = ⟪normalizedCellIntegral F p,
    normalizedCellIntegral F q⟫_ℂ :=
    ite_eq_right (Nat.not_succ_le_self 𝔰.ϱ)
  -- The local bounds do not keep the factor `card I` of the bounds for the decay.
  have one_le_card : (1 : ℝ) ≤ card I := mod_cast card_pos
  refine ⟨J,
    { psi_zero := by simp [wave]
      integrable_and_integral_update := fun i p q ξ hi ↦ ?_
      posSemidef := fun a _ _ ↦ ?_
      continuous := ?_
      norm_bot_le := fun p q ↦ ?_
      norm_le_of_isUnit_sub := fun i p q hi ξ_unit ↦ ?_ },
    fun σ hσ p q hp hq ↦ (J_top p q).trans
      (hF.inner_normalizedCellIntegral_eq_of_last_entry hσ hp hq)⟩
  · -- Descent: the transform in the next entry is the form of floor `i` with the weight `ω`.
    let ω (x : 𝔰.G₁) : ℂ := wave (ξ * (realFrameGram x).diag ⟨i, Nat.lt_succ_of_le hi⟩)
    intro Φ
    have ⟨Φ_integrable, integral_Φ⟩ : Integrable Φ ∧
        ∫ c, Φ c = hF.formConst * hF.complexData.floorForm i p q F ω := by
      obtain hlt | rfl := hi.lt_or_eq
      · simpa only [Φ, J_floor hlt] using hF.integrable_and_integral_wave_mul_floorForm_succ hlt p q
          ξ
      · simp only [Φ, J_top]
        exact hF.integrable_and_integral_wave_mul_inner_normalizedCellIntegral p q ξ
    rw [integral_Φ]
    refine ⟨Φ_integrable, fun ξ_zero ↦ ?_, fun ξ_unit ↦ ?_⟩
    · have ω_eq : ω = 1 := funext fun x ↦ by simp [ω, ξ_zero, wave]
      rw [ω_eq, J_floor hi]
    · exact (le_mul_of_one_le_left (norm_nonneg _) one_le_card).trans
        (hF.norm_floorForm_wave_le hi p q ξ_unit.unit)
  · -- The top form is a Gram form, so it is positive semidefinite.
    simp only [J_top]
    exact posSemidef_gram ℂ fun i ↦ normalizedCellIntegral F (a i)
  · simpa only [uncurry_def, J_top] using
      hF.continuous_normalizedCellIntegral.fst'.inner hF.continuous_normalizedCellIntegral.snd'
  · rw [J_floor zero_le]
    exact hF.norm_floorForm_zero_le deg_pos h_coeff deg_le h_ball h_degree p q
  · -- Decay in the difference of the inverse last entries.
    rw [J_floor hi]
    exact (le_mul_of_one_le_left (norm_nonneg _) one_le_card).trans
      (hF.norm_floorForm_heads_le hi p q ξ_unit.unit (by simp))

end BandLimits

end New.Floors

end
end GRHReadable
end


