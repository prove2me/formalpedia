-- Prove2me | Definitions.hex_8a.hex_99.Def_GRHReadableT168
-- name    : GRHReadableT168
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:50:50.879747+00:00
-- url     : https://prove2.me/theorems/8a999457-c2eb-59d6-b699-b691403512d3
-- title:
--   Definitions bundle GRHReadableT168 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 74 declarations of that development: 21 definitions, 4 inductive types or structures and 49 theorems. The definitions and types are `GRHReadable.New.Data.FormTuples`, `GRHReadable.New.Data.HasAbsUpToNormPower`, `GRHReadable.New.Data.HasDenominatorsLe`, `GRHReadable.New.Data.HasSmallRatios`, `GRHReadable.New.Data.IsBranchingMap`, `GRHReadable.New.Data.IsIntegralAndSmall`, `GRHReadable.New.Data.MFoldTwist.powTwist`, `GRHReadable.New.Data.branchExponent`, `GRHReadable.New.Data.branching`, `GRHReadable.New.Data.constantRows`, `GRHReadable.New.Data.datumY`, `GRHReadable.New.Data.harmonicY`, `GRHReadable.New.Data.leftSideSeries`, `GRHReadable.New.Data.liftY`, `GRHReadable.New.Data.lowerChain`, `GRHReadable.New.Data.lowerChainAtLevel`, `GRHReadable.New.Data.lowerChainUpTo`, `GRHReadable.New.Data.pointDatumY`, `GRHReadable.New.Data.restrictToY`, `GRHReadable.New.Data.stackedDetProdCoords`, `GRHReadable.New.Data.targetForms`, `GRHReadable.New.Data.thetaKernelY`, `GRHReadable.New.Data.Θ`, `GRHReadable.New.Rows.gluingLevel`, `GRHReadable.New.Rows.splittingV`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Derivatives.Vacuum.JetIntegrality`, `New.Determinant.Chain.Moduli`, `New.Determinant.Chain.NormOfChain`, `New.Determinant.Twist.FitTwists`, `New.OneLift.ComparisonOperator.ExchangeData`, `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`, `New.OneLift.ComparisonOperator.LineCoordinates`, `New.Reduction.Data.LevelAndTwists`, `New.UpperBound.Divisibility.ChainValuation`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.LiftChains`, `New.UpperBound.Objects.Parameters`, `New.UpperBound.Objects.RowChain`, `New.UpperBound.Objects.Rows`, `New.UpperBound.Objects.Weights`, `New.UpperBound.Seesaw.NeighbourLattice`.
--
--   **Imports.** It imports the bundles `GRHReadableT158` and `GRHReadableT159` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT177`, `GRHReadableT178`, `GRHReadableT180`, `GRHReadableT181`, `GRHReadableT182`, `GRHReadableT183`, `GRHReadableT184`, `GRHReadableT196` and `GRHReadableT197`; the statements `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod`, `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio`, `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`, `GRHReadable.New.Data.exists_lowerChain_integral_and_weylNormSq_le`, `GRHReadable.New.Data.exists_transfersPeriods_first_last`, `GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe` and `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`; the proofs of `GRHReadable.New.Data.CriticalPair.ratio_eq_algPart_div`, `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod`, `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio`, `GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift`, `GRHReadable.New.Selmer.exists_ellVal_le_and_diagOp_mem_ellIntegralForms`, `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`, `GRHReadable.New.Selmer.exists_selmerData_isTorsionLevel` and `GRHReadable.New.Selmer.exists_tame_relations`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.JetIntegrality
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

/-! ## Stability of standard data -/

namespace New.Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.Submodule _root_.NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} [Fact p.Prime]
  [PadicPlace p] {f : 𝒮 V}

/-- Standard data are a submodule of the space `𝒮 V` of the Weil representation of the hermitian
space `V` over `embValRing`, the ring of complex numbers whose image under `ιₚ` has norm at most
`1`. So they are stable under multiplication by such numbers. -/
lemma smul_mem_standardData_of_norm_le_one {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (hf : f ∈ standardData V δ) : c • f ∈ standardData V δ :=
  smul_mem _ (⟨c, hc⟩ : embValRing) hf

end New.Parameters
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.LevelAndTwists
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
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

/-! ## Powers of tame characters and m-fold twists -/

section MFoldTwists

variable {P : Parameters} (D : Data P)

/-- For an m-fold twist ϑ and 1 ≤ n ≤ m, the power ϑⁿ as a twist. -/
def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

end MFoldTwists

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Embedding _root_.Function.Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-! ### The principal level and the orders of stabilisers -/

variable {K : Subgroup (Gf D.E n)}

/-- For a finite index type `n` with at most `D.r * D.t` elements, the order of the product of the
groups `GL n (ResField w)`, over the chosen places w above `D.levelPrime 0` and `D.levelPrime 1`,
divides `D.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (hn : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x))) ∣
      D.chosenGroupOrder := by
  -- `g ↦ diag (g, 1)` embeds `GL n` in `GL (Fin (r * t))` at every chosen place.
  obtain ⟨u⟩ : Nonempty (n ↪ Fin (D.r * D.t)) := nonempty_of_card_le (by simpa)
  exact card_dvd_of_injective (.piMap fun _ ↦ extendGL u) (.piMap fun _ ↦ extendGL_injective u)

/-! ### The residue characters, and size bounds -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Weights
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-! ### The parameters and weights of the spaces `X_j` -/

/-! ### The columns and rows of the diagrams -/

/-! ### The parameter and the weight of `Y_m` -/

/-- In `D.sortedParamY τ`, twice the Harish-Chandra parameter of `Y_m` (the definite space of rank
`n_m - 1`, `m = D.m`) at `τ` in decreasing order, entry `k - 1 + j` of `λ^Y = D.targetParameter τ`
stands at position `n_j - 1`. Here `n_j = D.n j = k + j (t + 1)` with `k = D.k` and `t = D.t`; both
sides are doubled. -/
lemma sortedParamY_n_sub_one (j : ℕ) (τ : D.Φ) :
    D.sortedParamY τ (D.n j - 1) = 2 * D.targetParameter τ (D.k - 1 + j) := by
  have hk : 0 < D.k := D.k_pos
  have h_index : D.n j - 1 + 1 - D.k = (D.t + 1) * j := by
    rw [n, mul_comm]
    omega
  have h_not_lt : ¬D.n j - 1 + 1 < D.k := by grind [D.k_le_n j]
  rw [sortedParamY, ite_eq_right h_not_lt, h_index, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ D.t.succ_pos]

/-- In `D.sortedParamY τ`, twice the Harish-Chandra parameter of `Y_m` at `τ` in decreasing order,
entry `b < t` of the block `-κ_{j+1} + [t]` stands at position `n_j + b`, with `t = D.t`; both sides
are doubled. -/
lemma sortedParamY_block (j : ℕ) (τ : D.Φ) {b : ℕ} (hb : b < D.t) :
    D.sortedParamY τ (D.n j + b) = twiceBlockEntry D.t b - 2 * D.liftWeight (j + 1) τ := by
  have h_index : D.n j + b + 1 - D.k = b + 1 + (D.t + 1) * j := by
    rw [n, mul_comm]
    omega
  have h_not_lt : ¬D.n j + b + 1 < D.k := by grind [D.k_le_n j]
  have h_lt : b + 1 < D.t + 1 := Nat.succ_lt_succ hb
  have h_mod : (b + 1 + (D.t + 1) * j) % (D.t + 1) = b + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_lt]
  have h_div : (b + 1 + (D.t + 1) * j) / (D.t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ D.t.succ_pos, Nat.div_eq_of_lt h_lt, zero_add]
  simp [sortedParamY, h_not_lt, h_index, Nat.dvd_iff_mod_eq_zero, h_mod, h_div]

/-- Let `λ`, `λ'` be the decreasing Harish-Chandra parameters of `X_m` and `Y_m` at the place `τ`,
so that `D.paramX τ` and `D.sortedParamY τ` are `2 λ` and `2 λ'`, with entries numbered from `0`.
Then `λ'_p - λ_{p+1} - 1 / 2` is the number `D.keptColumns (p + 1)` of columns of height `p + 1` of
the weight on `X_m` that keep their height under branching to `Y_m`; both sides are doubled. -/
lemma sortedParamY_sub_paramX (τ : D.Φ) (p : ℕ) :
    D.sortedParamY τ p - D.paramX τ (p + 1) - 1 = 2 * D.keptColumns (p + 1) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, D.t = 2 * s + 1 := D.t_odd
  have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  rw [sortedParamY, paramX, keptColumns]
  by_cases h_head : p + 1 < D.k
  · -- `λ'_p` is an entry of `[k - 1]`.
    simp only [ite_eq_left h_head, D.two_mul_targetParameter_of_lt τ h_head, h_head.not_ge,
      false_and, twiceBlockEntry, p.succ_ne_zero, ite_false]
    omega
  by_cases h_dvd : D.t + 1 ∣ p + 1 - D.k
  · -- `λ'_p` is an entry `-κ_{i - 1/2}`.
    have h_kept : D.k ≤ p + 1 ∧ D.t + 1 ∣ p + 1 - D.k := ⟨not_lt.1 h_head, h_dvd⟩
    simp only [ite_eq_right h_head, ite_eq_left h_dvd, ite_eq_left h_kept,
      targetParameter_k_sub_one_add, Nat.mod_eq_zero_of_dvd h_dvd, twiceBlockEntry, reducedHalfGap]
    omega
  · -- `λ'_p` lies in a block `-κ_i + [t]`.
    have h_mod : (p + 1 - D.k) % (D.t + 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero h_dvd
    simp only [ite_eq_right h_head, h_dvd, and_false, ite_false, twiceBlockEntry]
    omega

/-- The highest weights `μ = μ(X_m)` and `μ' = μ(Y_m)` at `τ` satisfy
`μ'_p = μ_{p+1} + D.keptColumns (p + 1)`, where the last term counts the columns of height `p + 1`
that keep their height under branching. -/
lemma weightY_eq_weightX_add (τ : D.Φ) (p : ℕ) :
    D.weightY τ p = D.weightX D.m τ (p + 1) + D.keptColumns (p + 1) := by
  have h_param : D.sortedParamY τ p - D.paramX τ (p + 1) - 1 = 2 * D.keptColumns (p + 1) :=
    D.sortedParamY_sub_paramX τ p
  rw [weightY, weightX, twiceBlockEntry_n_sub_one]
  omega

/-- The division by `2` in the definition of the weight `μ(Y_m) = D.weightY τ` is exact: twice the
weight is the doubled parameter `D.sortedParamY τ` less the doubled block `[n_m - 1]`. -/
lemma two_mul_weightY (τ : D.Φ) {p : ℕ} :
    2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p := by
  rw [weightY_eq_weightX_add, mul_add, two_mul_weightX, twiceBlockEntry_n_sub_one,
    ← D.sortedParamY_sub_paramX τ p]
  ring

/-- The weight `μ(Y_m) = D.weightY τ` at `τ` has `D.columnsY τ u` columns of each height
`u < n_m - 1`, and its last entry is `D.lastEntry D.m τ`, the last entry of `μ(X_m)`: for
`p < n_m - 1` the entry `p` is the last entry plus the number of columns of height above `p`. -/
lemma weightY_eq (τ : D.Φ) {p : ℕ} (hp : p < D.n D.m - 1) :
    D.weightY τ p = D.lastEntry D.m τ + (∑ u ∈ Ioo p (D.n D.m - 1), D.columnsY τ u : ℕ) := by
  have h_telescope : ∑ u ∈ Ioo p (D.n D.m - 1), D.columnsY τ u =
      ∑ u ∈ Ioo (p + 1) (D.n D.m), D.columnCount τ u + D.keptColumns (p + 1) := by
    simpa only [keptColumns_n_sub_one, Nat.sub_add_cancel (D.n_pos D.m), Ico_add_one_left_eq_Ioo,
      add_zero] using D.sum_columnsY_add_keptColumns τ (u := p + 1) hp
  rw [weightY_eq_weightX_add, D.weightX_eq D.m τ (Nat.add_lt_of_lt_sub hp), h_telescope,
    Nat.cast_add, add_assoc]

/-! ### The exponent of the branching map -/

/-- The number `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|μ|` is the sum of the entries of `μ`. -/
def branchExponent (τ : D.Φ) : ℤ :=
  ∑ p ∈ range (D.n D.m), D.weightX D.m τ p - ∑ p ∈ range (D.n D.m - 1), D.weightY τ p

/-- Let `|μ|` be the sum of the entries of a weight `μ`. The exponent
`n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|` is the number of columns of `μ(X_m)` that lose a box under branching
to `Y_m`, plus the last entry of `μ(X_m)`. Of the `D.columnCount τ u` columns of height
`u < n_m = D.n D.m`, all but `D.keptColumns u` lose a box. This is the form of the exponent in
`New.exists_branching_matrix`. -/
lemma branchExponent_eq_sum_columns (τ : D.Φ) :
    D.branchExponent τ =
      (∑ u ∈ Ioo 0 (D.n D.m), (D.columnCount τ u - D.keptColumns u) : ℕ) + D.lastEntry D.m τ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, D.n D.m = N + 1 := Nat.exists_eq_add_one.2 (D.n_pos D.m)
  -- Pair entry `p` of `μ(Y_m)` with entry `p + 1` of `μ(X_m)`; entry `0` of `μ(X_m)` is left over.
  have h_pair : D.branchExponent τ =
      D.weightX D.m τ 0 - ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) := by
    simp [branchExponent, hN, sum_range_succ', weightY_eq_weightX_add, sum_add_distrib]
  have h_shift : ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) =
      ∑ u ∈ Ioo 0 (D.n D.m), (D.keptColumns u : ℤ) := by
    rw [hN, ← Ico_add_one_left_eq_Ioo, ← sum_Ico_add', range_eq_Ico]
  push_cast [h_pair, h_shift, D.weightX_eq D.m τ (D.n_pos D.m), D.keptColumns_le_columnCount τ,
    sum_sub_distrib]
  ring

end Data

end New

end Diagrams

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

/-! ### The level of stage `j` -/

/-- The properties of a branching map from the Weyl module of the weight `μ(X_m)` to that of
`μ(Y_m)`. The weights have the column numbers `D.columnCount` and `D.columnsY`, and both have the
determinant exponents `D.lastEntry D.m`. -/
structure IsBranchingMap
    (br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ) :
      Prop where
  /-- Over every field of characteristic zero, `br` takes the action of `y = diag (g, z)` to
  `∏ τ, z τ ^ n_τ` times the action of `g`, where `n_τ = D.branchExponent τ` is the sum of the
  entries of `μ(X_m)` at `τ` less that of `μ(Y_m)`. -/
  mul_weylRep (R : Type) [Field R] [CharZero R] (g : D.Φ → GL (D.Y D.m) R) (z : D.Φ → Rˣ)
    (y : D.Φ → GL (D.X D.m) R)
    (hy : ∀ τ : D.Φ, (y τ).val = GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
      (fun τ : D.Φ ↦ (g τ).val) (fun τ : D.Φ ↦ (z τ).val) τ) :
    br.map ((↑) : ℤ → R) * weylRep D.columnCount (D.lastEntry D.m) y =
      (∏ τ : D.Φ, z τ ^ D.branchExponent τ) •
        (weylRep D.columnsY (D.lastEntry D.m) g * br.map ((↑) : ℤ → R))
  /-- The square of the operator norm of `br` is at most `exp (x ^ 70)`, with `x = D.x` the length
  of the prime sum. -/
  weylNormSq_le (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ) :
    weylNormSq (br.map (↑) *ᵥ ξ) ≤ Real.exp (D.x ^ 70) * weylNormSq ξ
  /-- Every complex matrix that is equivariant for the elements `diag (g, 1)`, `g` unitary, is a
  multiple of `br`. -/
  spans : SpansBranchingMaps (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) (D.lastEntry D.m)
    (D.lastEntry D.m) (br.map (↑))

/-- There is an integer matrix `br` from the Weyl module on `X_m` to that on `Y_m` that is a
branching map (`IsBranchingMap`). It is equivariant for the block matrices `diag (g, z)` up to the
character `∏ τ, z τ ^ n_τ`, where `n_τ = D.branchExponent τ` is the sum of the entries of the weight
on `X_m` at `τ` less that on `Y_m`. The square of its operator norm is at most `exp (x ^ 70)`, with
`x = D.x` the length of the prime sum. Over `ℂ` it spans the maps that are equivariant for
`diag (g, 1)`, `g` unitary. -/
lemma exists_isBranchingMap :
    ∃ br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ,
      D.IsBranchingMap br := by
  -- The weights interlace: the columns counted by `keptColumns` keep their height, the others lose
  -- a box. As `keptColumns` vanishes below height `k`, the norm bound omits the heights below `k`.
  have h_split : (D.columnCount - fun _ ↦ D.keptColumns) + (fun _ ↦ D.keptColumns) =
    D.columnCount :=
    tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ + D.keptColumns (card (D.Y D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  have h_interlace (τ : D.Φ) (u : ℕ) (_ : u ∈ Ioo 0 (card (D.Y D.m))) :
      D.columnsY τ u = D.keptColumns u + (D.columnCount τ (u + 1) - D.keptColumns (u + 1)) := rfl
  obtain ⟨br, h_equivariant, h_norm, h_span⟩ := exists_branching_matrix
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) D.columnsY D.k (D.lastEntry D.m)
    (D.lastEntry D.m) h_split h_interlace (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
  refine ⟨br, fun R _ _ g z y hy ↦ ?_, fun ξ ↦ ?_, h_span⟩
  · rw [h_equivariant R g z y hy]
    simp only [diagramWeight_apply, rankAt, card_X, branchExponent_eq_sum_columns, Pi.sub_apply]
  · obtain ⟨l, h_boxes, h_exp⟩ := D.exists_sum_columnsY_le_and_pow_le_exp
    exact (h_norm l h_boxes ξ).trans (mul_le_mul_of_nonneg_right h_exp (weylNormSq_nonneg ξ))

/-- A fixed branching map `br` from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. -/
def branching : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ :=
  D.exists_isBranchingMap.choose

lemma isBranchingMap_branching : D.IsBranchingMap D.branching :=
  D.exists_isBranchingMap.choose_spec

/-! ### Source forms and smooth forms -/

/-! ### Restriction of forms from `X_m` to `Y_m` -/

/-- The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. -/
def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) •
    ((D.branching.map (↑)).mulVecLin.compLeft (U 1) ∘ₗ
      .funLeft ℂ (WeylIndex (D.X D.m) D.columnCount → ℂ) D.borderU).restrict
      (p := AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m))
      (q := AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)) (by
    rintro ψ ⟨smooth, equivariant⟩
    refine ⟨?_, fun γ g ↦ ?_⟩
    · -- the stabiliser contains the preimage under `borderU` of the open stabiliser of `ψ`
      have cont : Continuous D.borderU := by
        refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
        -- each entry of `diag (g, 1)` is a constant or an entry of `g`
        simp [U.sum]
        fun_prop
      exact ((rightStabilizer ψ).comap D.borderU).isOpen_mono (fun _ hk ↦ by simp [hk _])
        (smooth.preimage cont)
    -- `branching` intertwines the action of `diag (γ, 1)` with that of `γ`
    simp [stdSpace_weightRep_apply]
    -- `erw`: the index types of `borderU` and of `stdSpace` agree only up to unfolding.
    erw [block_embFin, equivariant, stdSpace_weightRep_apply]
    rw [mulVec_mulVec, D.isBranchingMap_branching.mul_weylRep _ _ 1, Finset.prod_eq_one,
      one_smul] <;>
      simp [← ext_iff, GL.blockScalar])

end New.Data

end ColumnDefs

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Parameters
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.BlockIndex end GRHReadable.New.BlockIndex
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Index sets, signs and parameters of the grids; the parameters of every step correspond

Two grids of unitary groups, `Y` and `Ỹ`, with nodes `(i, j)`, are treated together by a flag `z`
(`false` for `Y`, `true` for `Ỹ`). A node has a base block of `r` (in `Ỹ`, `r + 1`) indices, `i`
added blocks of one kind and `j` of another (`New.BlockIndex`). For `z = false` the node `(i, j)` is
`Y^i_j` with its parameter. For `z = true` it is `Ỹ^j_i` with the negative of its parameter, so that
one formula serves both grids. An offset `o` shifts the second kind of block; the grids have
`o = 0`, and the nodes with `i = 0` are the intervals `[o + 1, o + j]` of the triangles.

* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: index set, signs and doubled
  parameter of a node.
* `New.Data.gridDiagEquiv`: at `(j, j)`, `j ≤ m`, `Ỹ` is `Y` plus one vector of sign `(-1)^j`.
* `New.Data.gridParam_interlace`: at the node `(m, m)` the parameter of `Y` and that of `Ỹ`
  (`-gridParam true`) interlace.
* `New.Data.gridCentres`, `New.Data.isParam_gridParam`: the parameter of a node consists of a stem
  and the blocks of a set of centres (`New.CentreSystem`).
* `New.Data.paramsCorrespond_grid_succ_left`, `New.Data.paramsCorrespond_grid_succ_right`,
  `New.Data.paramsCorrespond_leftPair`: each step inserts a block, so the parameters correspond
  (`New.ParamsCorrespond`).

Notions from other files:
* `New.Data`: the admissible data `D`, with `m` (even) lifts, the rank `r` (odd), `k = r + 1 - m`,
  `t = 5 r`, the gap `Δ = D.gap = 2 halfGap` and the set `D.Φ` of infinite places.
* `New.Data.RowIndex`: an index set with `r` elements, numbered by `New.Data.basisNumber`.
* `New.Data.liftWeight`: the centre `w_j = κ_j = κ + (j + 1/2) Δ` at an infinite place, with
  `κ = D.weight`, the gap `Δ = D.gap` and `Δ / 2 = D.halfGap`.
* `New.Data.targetParameter`: the target parameter, the vector
  `λ^Y = ([k - 1]; -κ_{1/2}, -κ_{3/2}, …)`, with entries numbered from `0`; the entry `r` is
  `-κ_{m+1/2}`.
* `New.ParamsCorrespond γ γ' l l' s s'`: at each infinite place, the doubled parameters `l` (signs
  `s`) and `l'` (signs `s'`) satisfy the block rule (`New.IsBlockRule`) for the weights `γ`, `γ'`.
-/

noncomputable section

namespace New.Data

open _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.BlockIndex _root_.GRHReadable.New.Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

variable {z o i}

/-! ### Ranks and numbers of negative signs -/

/-! ### Gaps, interlacing and sizes of the parameters -/

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The step from `(i, j)` to `(i, j + 1)` adds the down centre `j + o`. -/
lemma gridBlocks_succ_right (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr (j + o)) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

end Nodes

section Steps

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-! ### The parameters at the two ends of a step correspond -/

/-- The weight of the character of a step that inserts the block of the down centre `-w_(l+1)` is
this centre plus half the rank of the node, rounded down. -/
lemma gridWeight_not (z : Bool) (l i j : ℕ) :
    D.gridWeight (!z) l (D.GridIndex z i j) τ =
      (D.gridCentres τ z).centre (.inr l) + (card (D.GridIndex z i j) : ℤ) / 2 := by
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  simp only [gridWeight, gridCentres, Sum.elim_inr]
  grind [D.card_gridIndex_mod_two z i j]

/-- The parameters correspond along the edge from `(i, j)` to `(i, j + 1)`, in the grids (`o = 0`)
and in the triangles (`i = 0`). At each infinite place `τ` they satisfy the block rule `IsBlockRule`
for the weights `D.gridWeight (!z) (j + o)` of the two nodes (see `gridWeight_not`). The step
inserts the block of the down centre `-D.liftWeight (j + o + 1) τ`. -/
lemma paramsCorrespond_grid_succ_right (z : Bool) (o i j : ℕ) (hi : i ≤ D.m)
    (hj : j + 1 + o ≤ D.m) (h_zero : o = 0 ∨ i = 0) :
    ParamsCorrespond (D.gridWeight (!z) (j + o) (D.GridIndex z i j))
      (D.gridWeight (!z) (j + o) (D.GridIndex z i (j + 1)))
      (D.gridParam z o i j) (D.gridParam z o i (j + 1))
      (D.gridSigns z o i j) (D.gridSigns z o i (j + 1)) := by
  intro τ
  have h_param (b : ℕ) (hb : b ≤ j + 1) :
      (D.gridCentres τ z).IsParam (gridBlocks o i b) ((-1) ^ o) (D.gridParam z o i b τ) :=
    D.isParam_gridParam τ z (by omega) h_zero
  have h_centre : .inr (j + o) ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact (h_param j j.le_succ).isBlockRule_insert_of_down (h_param (j + 1) le_rfl)
    (gridBlocks_succ_right o i j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z hi (by omega)) h_centre (by simp [gridBlocks, add_comm])
    (D.mul_card_gridIndex_add_pow_three_le hi (by omega) hi (by omega)) rfl

end Steps

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Rows
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spaces Y_j and W_j, the forms on them, and the target parameter

This file treats the hermitian spaces Y_j and W_j and the forms on them, for admissible data
`New.Data` and a tame character ϑ with modulus Q. The chosen places are the prime divisors of
`New.Data.piM`, written π̄₀π̄₁ as one symbol, with conjugate `New.Data.piMBar` written π₀π₁. These
are one half of the places above M = p₀p₁, and N = ππ̄ is the level. The target parameter ς
(`New.Data.targetParameter`) is a staircase whose lower steps are at least the gap h = 2h₂ apart, so
the spaces of forms `New.Data.principalForms` are finite-dimensional. This file also sets up the
levels and Weil representation data along the spaces Y_j, the gaps of the target parameter, and the
Harish-Chandra parameters on the descent pairs (W_j, V_j).

## Main definitions and results

* `New.Data.spaceY`: the spaces Y_j with their lattices; `New.Data.spaceW`: the diagonal spaces W_j.
* `New.Data.goodForms`: the image of the idempotent e₀ on forms of principal level at the chosen
  places.
* `New.Data.isCuspKernel_typeKernel_paramW`: for signs such that entries of ς at indices of opposite
  sign differ by at least h, the kernel of this parameter (`New.Data.paramW` = 2ς) is a cusp kernel
  of order h₂.
* `New.Data.paramsCorrespond_descentPair`, `New.Data.fitsParams_descentPair`: the parameters on W_j
  and V_j correspond, by insertion of the block of the centre −w_j, and the descent pair (W_j, V_j)
  satisfies `New.DescentPair.FitsParams`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.Data.liftWeight`: the weight w_j = κ(σ) + j·h + h₂ at the infinite place σ, with
  κ = `New.Data.weight`, h the gap and h₂ half the gap.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Sizes and places -/

/-! ### Ideles, lattices and spaces -/

/-! ### Forms and descent pairs -/

/-- The target forms: the good forms (`New.Data.goodForms`) on the space Y₀. -/
abbrev targetForms : Submodule ℂ (D.principalForms (D.spaceY 0)) := D.goodForms (D.spaceY 0)

end New.Data

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

section ChainData

open _root_.GRHReadable.New.stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The datum `Υ_{j+1}` on `Hom(Y_j, Y_{j+1})`: at the level places (the chosen places and those of
`ϑ.Q`) it is the indicator function of the inclusion matrix modulo their product, and at the other
finite places it is the vacuum (`New.vacuumDatum`). -/
def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  delta% vacuumDatum (D.spaceY j) (D.spaceY (j + 1)) (D.twistModulus ϑ 1)
    (Pi.single (inclMatrix (D.twistModulus ϑ 1).ResidueRing (D.inclY j)) 1)

/-- The Weil representation of U(Y_j) × U(Y_{j+1}) on data on Hom(Y_j, Y_{j+1}), with splitting
characters νυ^⌊n/2⌋ for the two ranks n, ν = μ⁰_{j+1}ϑ^{j+1}. -/
abbrev thetaKernelY :
    ThetaKernel (𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) (D.spaceY j) (D.spaceY (j + 1)) :=
  pairThetaKer (D.spaceY j) (D.spaceY (j + 1)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- Let `k`, `k'` be integral finite points of `U(Y_j)`, `U(Y_{j+1})` with reductions `g`, `g'` at
the level places. Assume `g' ι = ι g` at each of them, where `ι = inclMatrix _ (D.inclY j)` is the
matrix of the inclusion `Y_j → Y_{j+1}`, so that `g' ι` is the submatrix of the columns of `g'`
indexed by `Y_j`. Then in the Weil representation `New.Data.thetaKernelY` the pair `(k, k')`
multiplies the datum `New.Data.pointDatumY` by the product over the level places of
`ψ (det g') / ψ (det g)`, for `ψ` the tame character `New.Data.chainTamePart`. -/
lemma thetaKernelY_omega_pointDatumY_eq_smul {k : stdLevel D.E (D.Y j)}
    {k' : stdLevel D.E (D.Y (j + 1))} {g : LevelReductionsY ϑ j} {g' : LevelReductionsY ϑ (j + 1)}
    (hk : reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g' x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g x).val) :
    (thetaKernelY ϑ j).ω ((1, k), 1, k') (pointDatumY ϑ j) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det) •
        pointDatumY ϑ j := by
  subst hk hk'
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- `(k, k')` fixes the inclusion matrix modulo `𝔪`: check it at each place.
  have h_fixes :
      inclMatrix 𝔪.ResidueRing (D.inclY j) =
        (𝔪.reductionGL k')⁻¹.val * inclMatrix 𝔪.ResidueRing (D.inclY j) *
          (𝔪.reductionGL k).val := by
    refine (Modulus.matrix_eq_iff_map_modulusResidue_eq (𝔪 := D.twistModulus ϑ 1)
      (D.levelPlaces ϑ).apart.injective (D.levelPlaces ϑ).ideal_levelModulus_one).2 fun x ↦ ?_
    let w : New.FinPlace D.E := (D.levelPlaces ϑ).placeAt x
    have h_comm :
        inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val =
          (stdLevel.reduceAt w k').val * inclMatrix (ResField w) (D.inclY j) := by
      rw [mul_inclMatrix]
      exact (h_incl x).symm
    have h_place : inclMatrix (ResField w) (D.inclY j) = (stdLevel.reduceAt w k'⁻¹).val *
        (inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val) := by
      simp [h_comm]
    simpa [𝔪, ← map_inv, map_inclMatrix, Matrix.mul_assoc] using h_place
  have h_datum :
      (pointDatumY ϑ j : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) =
        modDatum (D.spaceY j) (D.spaceY (j + 1)) 𝔪
          (Pi.single (inclMatrix 𝔪.ResidueRing (D.inclY j)) 1) Fock.vacVector :=
    (modDatum_vacVector (D.spaceY j) (D.spaceY (j + 1)) _).symm
  -- The tame part of the character is trivial away from the level places, so on integral points
  -- the character of the determinant is the product of the tame parts at the level places.
  have h_tame : ∀ u ∉ Set.range (D.levelPlaces ϑ).placeAt, chainTamePart ϑ j u = 1 :=
    (D.descentPair (TameChar.pow ϑ (j + 1)) (j + 1)).tame_eq_one
  have h_char :
      pairChar (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
          (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))
          (((1, k.val), 1, k'.val) : New.G D.E (D.signsY j) × New.G D.E (D.signsY (j + 1))) =
        ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k x).val.det := by
    rw [Finset.prod_div_distrib]
    simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod
      (D.levelPlaces ϑ).apart.injective h_tame, reduceFamily, chainTamePart, div_eq_mul_inv]
  rw [← h_char, h_datum]
  exact Exchange.pairWeil_modDatum_single k k' h_fixes

end ChainData

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.GRHReadable.New.Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `D.columnsY` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := by
  intro τ
  -- The decreasing list `sortedParamY` is twice the Harish-Chandra parameter of the weight.
  have h_sorted (p : ℕ) (hp : p < D.n D.m - 1) :
      D.sortedParamY τ p = hcParameter D.columnsY (D.lastEntry D.m) (D.n D.m - 1) τ p := by
    have h_weight : 2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p :=
      D.two_mul_weightY τ
    rw [D.weightY_eq τ hp, twiceBlockEntry] at h_weight
    rw [hcParameter, diagramWeight_apply]
    linarith
  -- It remains to find every entry of the parameter in the decreasing list.
  suffices h_occurs : ∀ i : D.Y D.m, ∃ p < D.n D.m - 1, D.paramY D.m τ i = D.sortedParamY τ p by
    refine ⟨(D.hasGap_gridParam τ false 0 0 D.m).injective, fun i ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ := h_occurs i
    rw [card_Y_m]
    exact ⟨p, hp, h_eq.trans (h_sorted p hp)⟩
  have h_rank (l : ℕ) (hl : l < D.m) : D.n l + (D.t + 1) ≤ D.n D.m :=
    (D.n_succ l).ge.trans (D.n_mono hl)
  have h_even : D.m % 2 = 0 := even_iff.1 D.m_even -- nothing is lowered
  refine (D.gridBlockEquiv (z := false) (i := 0)).forall_congr_left.2 ?_
  rintro ((⟨y, hy⟩ | ⟨⟨-, ⟨⟩⟩, -⟩) | ⟨l, b⟩)
  · -- The entry `y` of the target parameter; the summand indexed by `Fin 0` is empty.
    suffices h_row : ∃ p < D.n D.m - 1, 2 * D.targetParameter τ y = D.sortedParamY τ p by
      simpa [paramY, gridParam, h_even] using h_row
    by_cases h_head : y + 1 < D.k
    · -- An entry of `[k - 1]` keeps its position.
      exact ⟨y, by grind [D.k_le_n D.m], (ite_eq_left h_head).symm⟩
    · -- The entry `halfGap - w_{i + 1}` of the target parameter stands just above block `i + 1`.
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = D.k - 1 + i := Nat.exists_eq_add_of_le (by omega)
      have hi : i < D.m := by grind [D.r_add_one]
      exact ⟨D.n i - 1, by grind [D.n_pos i, h_rank i hi], (D.sortedParamY_n_sub_one i τ).symm⟩
  · -- Entry `b` of block `l + 1`.
    refine ⟨D.n l + b, by grind [h_rank l l.isLt], ?_⟩
    have h_entry : D.paramY D.m τ ((D.gridBlockEquiv (z := false) (i := 0) (j := D.m)).symm
        (.inr ⟨l, b⟩)) = twiceBlockEntry D.t b - 2 * D.liftWeight (l + 1) τ := by
      simp [paramY, gridParam, h_even, twiceBlockEntry]
      ring
    rw [h_entry, D.sortedParamY_block l τ b.isLt]

end Parameters

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ExchangeData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data of the three exchanges: the carrier, the choices and the functions 𝖥_i

For admissible data `D`, the element `ϖ = New.Data.piM` of 𝓞_E generates the product of the primes
at the places `New.Data.chosenPlace`. The file defines the objects of the three exchanges that turn
a twist into a number on `W_j = New.Data.spaceW`, `1 ≤ j ≤ m`: the carrier φ° with its coefficients
𝖺, the modulus `ϖ^c`, the index sets of the spaces, the characters, the choices `i`, the fixed
polynomial `P` and the functions `𝖥_i`.

The standard definite space `E^n` is also written `I_n`, and `υ = New.WeilData.upsilonU1` is the
character `ν_η` of weight 1 and trivial tame part. The letter `ϑ` denotes a tame character
(`New.Data.TameChar`); it is a twist only where this is said.

| object | Lean name | object | Lean name |
|---|---|---|---|
| `S = E^{2m,m}` | `CarrierIndex` | `χ′` | `twistedChiMPow` |
| `W♭ = E^{6m+1}` | `FlatIndex` | `ν″` | `firstFactorChar` |
| `V″`, `W′` | `FirstFactorIndex` | `ν♭ υ^m` | `carrierChar` |
| `V°` | `SecondFactorIndex` | `φ°`, `𝖺 χ′` | `carrierForm`, `carrierCoeff` |
| columns of `μ⁺`, plus Δ′ indices | `DetIndex` | `P`, `𝖥_i` | `paddedMinorProd`, `choiceFn` |
| choices `i` | `ChoiceIndex` | `u`, `u°` | `conjHolomorphicWeight`, `kernelWeight` |

## Main definitions and results

* `New.Rows.carrierForm`: the carrier φ°, the theta lift of the constant function from the unitary
  group of a negative definite space to that of a space with signs `+1` on `2 m` and `−1` on `m`
  coordinates.
* `New.Rows.carrierCoeff`: the coefficients 𝖺 times a character, a class sum of theta kernels
  between two definite spaces.
* `New.Data.choiceFn`: the function `𝖥_i` on `U(W_j)`, the integral of the carrier against a theta
  kernel.
* `New.Data.isTameFor_of_hasWeight`, `New.Data.isTameFor_twistedChiMPow`: let `ϑ` be a twist,
  `c ≠ 0`, and take a character whose tame part is `ψ * ϑ.tamePart`, with `ψ` non-trivial exactly at
  the chosen places. It ramifies exactly at the places dividing `D.twistModulus ϑ c`, that is, the
  chosen places and the places in `ϑ.Q` (`New.Exchange.IsTameFor`). This applies to
  `New.Data.twistedChiMPow`.
* `New.Rows.exists_int_weylRep_invariant_fockPoly_eq_smul_monomial`: for a monomial of the right
  degrees there is an integral vector whose Fock polynomial is a nonzero multiple of the monomial.
  The vector is fixed by the elements that act trivially on the rows of the monomial.

Notions from other files:
* `New.Modulus`: a nonzero ideal of 𝓞_E that is never divisible by both a place w and its conjugate
  w̄.
* `New.Data.spaceW`: the diagonal hermitian space `W_j` of rank r over E with signs `D.signsW j`.
* `New.Data.liftWeight`: the natural number `κ_j`, a function of the infinite place; the character
  `New.Data.liftChar` of the `j`-th lift has weight `−κ_j`.
* The numbers of `D`: the rank `r` of `W_j`, the number `m` of lifts, `k = r + 1 − m`, `t = 5 r`,
  the gap `Δ = New.Data.gap = 2 r ^ 8` and `Δ′ = New.Data.reducedHalfGap = Δ / 2 − (t + 1) / 2`.
* `New.Data.descentPair`: the data (`New.DescentPair`) of the lift from `W_j` to `I_{r+t}`. They
  include a `numbering` of the basis vectors of `W_j` and, at each infinite place, two partitions
  `μ⁺`, `μ⁻` given by their numbers `colsPlus`, `colsMinus` of columns of each height.
* `New.Data.TameChar`, `New.Data.Twist`: a character of U(1)(𝔸) of weight 0 whose tame part is
  trivial outside a finite set Q of places; it is a twist if the tame part is non-trivial on all of
  Q.

## Use in the argument

* The carrier φ° and the coefficients 𝖺: the class sum of a twisted square kernel against 𝖺 is a
  multiple of φ°. See `New.OneLift.ComparisonOperator.ThreeExchanges`.
* Moduli, index sets, polynomial and functions `𝖥_i`: the third exchange and its left side as a
  theta series. See `New.OneLift.ComparisonOperator.ThreeExchanges` and
  `New.OneLift.ComparisonOperator.FirstFactors`.
* Order, weights and gaps on `W_j`: the functions `𝖥_i` separate good forms. See
  `New.OneLift.ComparisonOperator.ProductsSpan`.
* Integral vectors with a monomial Fock polynomial: the height bound for inverse ratios of twisted
  to untwisted Hecke L-values. See `New.OneLift.HeckeValues.TwistedValueHeights`.
-/

noncomputable section

/-! ## The ideal generated by ϖ -/

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

/-! ## Determinant count and character exponent at each infinite place -/

/-- Let `D` be admissible data, `1 ≤ j ≤ m` and `τ` an infinite place. The `j`-th lift goes from the
unitary group of `W_j`, of rank `r`, to the definite unitary group of rank `r + t`; its character
has weight `-κ_j` at `τ`, with `κ_j = D.liftWeight j τ`. The set `DetIndex j τ` has one element for
each column of the partition `μ⁺` that belongs to the plus signs of `W_j` at `τ`, so its cardinality
is the largest part `μ₁⁺`. Then `μ₁⁺ + firstFactorCharExp j = κ_j`, where
`firstFactorCharExp j = j + ⌊(t + k - 1) / 2⌋` with `t = D.t = 5 r` and `k = D.k = r + 1 - m`. -/
lemma New.Data.card_detIndex_add_firstFactorCharExp {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) : Fintype.card (DetIndex j τ) + firstFactorCharExp j = D.liftWeight j τ := by
  -- For `h < D.posRank j` the number of columns is `targetParameter τ (h - 1) - targetParameter τ h
  -- - 1` if `h ≠ 0` and `0` if `h = 0`; these are the successive differences of `shiftedParam`, so
  -- their sum telescopes.
  let shiftedParam (l : ℕ) : ℤ := D.targetParameter τ (l - 1) + (l ⊔ 1 : ℕ)
  have h_first : shiftedParam 0 = D.k / 2 := by grind [targetParameter_eq]
  have h_last : shiftedParam (D.posRank j) = D.k + j - 1 + D.halfGap - D.liftWeight j τ := by
    grind [targetParameter_eq]
  have h_diff (h : ℕ) (h_mem : h ∈ Finset.range (D.posRank j)) :
      ((untwistedDescentPair j).colsPlus τ h : ℤ) = shiftedParam h - shiftedParam (h + 1) := by
    grind [targetParameter_eq, descentPair]
  have h_card : Fintype.card (DetIndex j τ) =
      ∑ h ∈ Finset.range (D.posRank j), (untwistedDescentPair j).colsPlus τ h +
        D.reducedHalfGap := by
    simp [Finset.sum_range]
  -- `k` is even and positive
  have h_half : (D.t + D.k - 1) / 2 = (D.t + 1) / 2 + D.k / 2 - 1 := by grind
  zify [h_card]
  rw [Finset.sum_congr rfl h_diff, Finset.sum_range_sub', h_first, h_last]
  grind [reducedHalfGap]

/-!
## Integral vectors with a monomial Fock polynomial

Here `X` is lift data from `U(1)` to a definite unitary group. For a monomial, an integral vector is
found whose Fock polynomial (`New.DescentPair.fockPoly` of `X.descentPair`) is a multiple of
that monomial.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Twist.FitTwists
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ratio of twisted to untwisted Hecke L-values, main pairs and regular families of twists

Consider a pair `(ν, z)`, a tame character `ϑ` with set of places `Q` and a sign `s = ±1` (by
default `1`). For these, `New.Data.CriticalPair.ratio` is the quotient
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. The remaining definitions record what the
congruence arguments need to know about a family of twists `θ ι`. The family has one twist for each
prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ` (`New.PrimePadicIso`).

## Main definitions

* `New.Data.goodLift`: the lift `New.Data.singleLift` restricted to good forms, whose range is the
  space of lifts.
* `New.Data.CriticalPair.IsRamified`, `New.Data.CriticalPair.IsMainPair`: ramified pairs and main
  pairs.
* `New.Data.denominatorBudget`: the bound for the sums over primes of the logarithmic denominator
  bounds.
* `New.Data.IsNegligible`: numbers `e ℓ ≥ 0` with `∑ e ℓ log ℓ ≤ x ^ C` over every finite set of
  primes.
* `New.Data.HasSmallRatios`: families of twists `θ ι` with modulus prime to `ℓ` whose powers have
  ratios of L-values of small height.
* `New.Data.IsRegularFamily`: regular families, that is, families with small ratios for whose powers
  the projections to the lifts have small denominators.

Notions from other files:
* `New.AutChar.L`: The partial Hecke L-function of the character x ↦ ν(x/x̄) of E.
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ `D.t` and a character ν of U(1)(𝔸) of weight −c, with
  z ≤ c(v) ≤ 4 `D.b` at every infinite place v and tame part ψ supported on the chosen places.
* `New.Data.Twist`, `New.Data.MFoldTwist`: A tame character whose tame part ψ_w (for an m-fold
  twist: each ψ_wⁿ, 1 ≤ n ≤ m) is non-trivial at every place w of its finite set Q.
* `New.HeightLe`: A bound for the height of a family of complex numbers indexed by the ι.

## Relation to the literature

See `New.Congruences.FitTwistsExist` for related work.
-/

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`New.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- The twist underlying the trivial `m`-fold twist is the trivial twist. -/
lemma MFoldTwist.toTwist_one : (1 : D.MFoldTwist).toTwist = 1 :=
  rfl

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. The trivial
twist has the trivial character, underlies the trivial `m`-fold twist, and has empty modulus. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one :
    ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).toTwist = 1) ∧
      (1 : D.Twist).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

end LValueRatio

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Selmer

variable {P : Parameters} (D : Data P)

/-- At `ι` and for the twist `ϑ`, two bounds hold. An operator on the space `Z` of lifts from `W_j`,
with determinant of norm at least `exp (-(dim Z) r β)` at `ι`, clears the denominators of the
projection to `Z` (`ClearsProjection`). For each main pair `p = (ν, z)` for `j`, the inner product
of the projections of two test forms (`IsTestForm`) to the line of the lift of `ν ϑ` has norm at
most `exp β`. Here `p.lValueData _ ϑ` is the datum of the theta lift of the character `ν ϑ` from
`U(1)` to the definite space of rank `2 z`, its `descentPair.FormV` is the space of forms on that
space, and its `trivialLift` is the lifted form. -/
structure HasDenominatorsLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : D.ClearsProjection ι ϑ j β
  /-- For a main pair for `j` and two test forms (`IsTestForm`: integral above `ℓ` and orthogonal to
  the false lifts in the kernel of the adjoint of the lift), the inner product of the projections to
  the line of the lift of the constant function has norm at most `exp β` at `ι`. -/
  mainPair (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ)
    (hΞ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ)
      ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ'))‖ ≤ Real.exp β

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, has small ratios
if the modulus of `θ ι` is prime to `ℓ` and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
and their inverses have, for every ramified pair, inverse ratios of L-values of height at most
`D.x₁`, the second cut-off of the data. -/
structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime `ℓ = ι.1` of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ
  /-- For a ramified pair, the inverse ratios of L-values at the `j`-th powers of the twists
  (`s = 1`) or at their inverses (`s = -1`) form a family of height at most `D.x₁`. -/
  height_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe (D.x₁) fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹

end FitTwists

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.Moduli
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q. Heights are
stated with `New.HeightLe c y`: the family y, indexed by the ι : ℂ ≅ ℚ̄_l, has height at most c.

## Main definitions and results

* `New.Data.lRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

variable (D c f) in
/-- `c` has absolute value `f` up to a norm power: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²` for all `m`-fold
twists `ϑ`, with `Q` the modulus of `ϑ` and with a real `C` and an integer `k` that do not depend on
`ϑ`. The case `C = 0`, where `c` vanishes for all twists, is allowed. -/
def HasAbsUpToNormPower : Prop :=
  ∃ (C : ℝ) (k : ℤ), ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * (ϑ.normQ : ℝ) ^ k * f ϑ ^ 2

end Moduli

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.RowChain
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open _root_.GRHReadable.New _root_.GRHReadable.New.Space _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.Matrix _root_.Matrix _root_.Fin _root_.Matrix.Fin _root_.Units

namespace New.Data

variable {P : Parameters} {D : Data P}

variable (D) in
/-- The joint harmonic of lift j + 1: the product over the infinite places of the chosen joint
harmonics for the parameters and signs of Y_j and Y_{j+1}. The splitting character on a space of
rank n has weight ⌊n/2⌋ − w_{j+1}(τ) at τ. -/
abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `New.Data.pointDatumY`. -/
abbrev datumY (ϑ : D.TameChar) (j : ℕ) : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

/-- For j < m the doubled parameters `New.Data.paramY` of Y_j and Y_(j+1), with their signs,
correspond (`New.ParamsCorrespond`) for the weights `New.Data.gridWeight` of the characters of lift
j + 1. -/
lemma paramsCorrespond_paramY {j : ℕ} (hj : j < D.m) :
    ParamsCorrespond (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
      (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1)) :=
  -- The node `(0, j)` of the grid is the space `Y_j`, and lift `j + 1` is a step of the grid.
  D.paramsCorrespond_grid_succ_right false 0 0 j D.m.zero_le hj (.inl rfl)

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow (`New.IsArrow`: a kernel
whose lifts take forms of the source type to forms of the target type) both ways: (a) from forms on
Y_j to forms on Y_(j+1), and (b) for the swapped Weil representation, from forms of the conjugate
type on Y_(j+1) to forms of the conjugate type on Y_j. -/
lemma isArrow_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    -- (a)
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) ∧
    -- (b)
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  -- The parameters of `Y_j` and `Y_(j+1)` correspond, so the joint harmonic is an edge; an edge
  -- tensored with a finite datum is an arrow both ways.
  (paramsCorrespond_paramY hj).isEdge_jointHarmonic.isArrow _ _ (pointDatumY ϑ j).prop

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow from forms on Y_j to forms
on Y_(j+1). -/
lemma isArrow_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).left

/-- Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `New.Data.datumY`,
multiplied by the index in K₀ of the level `New.Data.levelY`. -/
def liftY (ϑ : D.TameChar) (j : ℕ) : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) •
    formLift (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j)

/-- The composite of the first j theta lifts along Y₀, …, Y_j for the twist ϑ, from forms of
principal level at the chosen places on Y₀ to forms on Y_j. -/
def lowerChainUpTo (ϑ : D.TameChar) (j : ℕ) : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms (D.spaceY 0)).subtype

/-- The map ι_μ for the twist ϑ: the composite of the m lifts from forms of principal level at the
chosen places on Y₀ to forms on Y_m, read as algebraic forms of weight λ°. The subscript μ stands
for the characters μ_j⁰ϑ^j = `D.chainChar ϑ j` (1 ≤ j ≤ m) of the lifts. -/
def lowerChain (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (toAlgForm (D.spaceY D.m) D.isHCParam_paramY).toLinearMap ∘ₗ lowerChainUpTo ϑ D.m

/-- Fix a tame character `ϑ` and assume that the datum of lift `j + 1` for `ϑ` is an arrow. Let `k`,
`k'` be integral finite points of `U(Y_(j+1))`, `U(Y_j)` with reductions `g`, `g'` at the level
places such that `g ι = ι g'` at each of them, for `ι` the matrix of the inclusion `Y_j → Y_(j+1)`.
Then the translate by `k` of the lift `liftY ϑ j z` of a form `z` is the lift of the translate of
`z` by `k'`, times the product over the level places of `ψ (det g) / ψ (det g')`, where
`ψ = chainTamePart ϑ j` is the tame part of the character of the lift. -/
lemma formRep_liftY (ϑ : D.TameChar) (j : ℕ)
    (h_arr : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j))
    {k : stdLevel D.E (D.Y (j + 1))} {k' : stdLevel D.E (D.Y j)}
    {g : LevelReductionsY ϑ (j + 1)} {g' : LevelReductionsY ϑ j}
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val)
    (z : D.FormY j) :
    (D.spaceY (j + 1)).formRep (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
        (liftY ϑ j z) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det) •
        liftY ϑ j ((D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k'.val z) := by
  set c : ℂ := ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
      chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det
  -- Translation by `k` moves through the lift to `k'` on the form and `(k', k)` on the datum.
  have h_datum : (thetaKernelY ϑ j).ω ((1, k'.val), 1, k.val) (datumY ϑ j) = c • datumY ϑ j := by
    rw [datumY, pairWeil_integrated_fin, thetaKernelY_omega_pointDatumY_eq_smul ϑ j hk' hk h_incl,
      map_smul]
  simp only [liftY, LinearMap.smul_apply, map_smul, h_arr.formRep_formLift k'.val k.val, h_datum]
  exact smul_comm _ _ _

/-- Fix a tame character `ϑ` and `j ≤ m`. Let `k` be an element of K₀ (`stdLevel`, the stabiliser of
the standard lattice) on `Y_j` (`D.spaceY j`) whose reductions `g` at the level places are block
upper triangular and have block 0 equal to `s` (in `chosenGL`) at the chosen places. Then the
translate by `k` of `lowerChainUpTo ϑ j y`, the composite of the first `j` lifts applied to `y`, is
that composite applied to `c • (s · y)`, where `s · y` is the action `principalRep`. Here `c` is the
product over the level places and `l < j` of the tame character `chainTamePart ϑ l` of lift `l + 1`
at the determinant of the diagonal block `l + 1` of `g`. -/
lemma formRep_lowerChainUpTo_eq_lowerChainUpTo_smul (ϑ : D.TameChar) {j : ℕ} (hj : j ≤ D.m)
    (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) (k : stdLevel D.E (D.Y j)) (g : LevelReductionsY ϑ j)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber j))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock j) (BlockIndex.firstBlock j) =
        (s x).val) :
    (D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k.val (lowerChainUpTo ϑ j y) =
      lowerChainUpTo ϑ j
        ((∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin j,
            chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
              ((g x).val.toSquareBlock (blockNumber j) l.succ).det) •
          D.principalRep (D.spaceY 0) s y) := by
  -- Induction on `j`: the last lift turns the action of `k` into that of a lift of the upper left
  -- block of `g`, up to the character value on the last diagonal block.
  induction j with
  | zero =>
    -- On `Y₀` the element `k` reduces to `s`, so it acts as the chosen lift of `s` does.
    have h_red : stdLevel.reduceFamily D.chosenPlace k = s := by
      subst hk
      exact funext fun x ↦ Units.ext (h_first x)
    rw [Finset.prod_eq_one fun x _ ↦ prod_univ_zero _, one_smul]
    exact (apply_liftResidue_eq (W := D.FormY 0) y k h_red).symm
  | succ j ih =>
    -- The upper left block `A x` of `g x` has the same diagonal blocks as `g x`, except the last.
    let ι : Type := (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex
    let A (x : ι) : Matrix (D.Y j) (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x)) :=
      (g x).val.toBlocks₁₁
    have hA_tri (x : ι) : (A x).BlockTriangular (blockNumber j) :=
      fun a b hab ↦ h_tri x (castSucc_lt_castSucc_iff.2 hab)
    have h_det (x : ι) : (g x).val.det =
        (A x).det * ((g x).val.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det :=
      det_eq_det_toBlocks₁₁_mul j (h_tri x)
    have hA_det (x : ι) : (A x).det ≠ 0 :=
      left_ne_zero_of_mul ((h_det x).symm.trans_ne (g x).det_ne_zero)
    let g' : LevelReductionsY ϑ j := fun x ↦ GeneralLinearGroup.mkOfDetNeZero (A x) (hA_det x)
    -- The lower left block of `g x` vanishes.
    have h_incl (x : ι) : (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val := by
      refine (eq_inclMatrix_mul_iff (D.inclY j)).2 ?_
      rintro (a | b) ha c
      · exact absurd ⟨a, rfl⟩ ha
      · exact h_tri x (castSucc_lt_last (blockNumber j c))
    let c_last : ℂ := ∏ x : ι, chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
      chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det
    let c_init : ℂ := ∏ x : ι, ∏ l : Fin j,
      chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
        ((g' x).val.toSquareBlock (blockNumber j) l.succ).det
    -- By `h_det` the new factor is `chainTamePart ϑ j` at the determinant of the last block.
    have h_scalar : c_last * c_init = ∏ x : ι, ∏ l : Fin (j + 1),
        chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
          ((g x).val.toSquareBlock (blockNumber (j + 1)) l.succ).det := by
      rw [mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [g', A, prod_univ_castSucc, det_toSquareBlock_toBlocks₁₁, h_det, hA_det,
        MulChar.apply_eq_zero_iff]
    calc (D.spaceY (j + 1)).formRep (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
          (liftY ϑ j (lowerChainUpTo ϑ j y))
      _ = c_last • liftY ϑ j ((D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j))
            (liftResidue g').val (lowerChainUpTo ϑ j y)) :=
        formRep_liftY ϑ j (isArrow_thetaKernelY_datumY ϑ hj) hk (reduceFamily_liftResidue g') h_incl
          (lowerChainUpTo ϑ j y)
      _ = c_last • liftY ϑ j (lowerChainUpTo ϑ j (c_init • D.principalRep (D.spaceY 0) s y)) := by
        rw [ih (Nat.le_of_succ_le hj) _ g' (reduceFamily_liftResidue g') hA_tri h_first]
      _ = liftY ϑ j (lowerChainUpTo ϑ j ((c_last * c_init) • D.principalRep (D.spaceY 0) s y)) := by
        rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
      _ = lowerChainUpTo ϑ (j + 1)
            ((∏ x : ι, ∏ l : Fin (j + 1), chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
                ((g x).val.toSquareBlock (blockNumber (j + 1)) l.succ).det) •
              D.principalRep (D.spaceY 0) s y) := by
        rw [h_scalar]
        rfl

/-- The law of the chain ι_μ = `lowerChain ϑ` of the m lifts with characters μ_j⁰ϑ^j, for a tame
character ϑ with modulus Q. Let k ∈ K₀ on Y_m have reductions g = (g_w) at the level places w that
are block upper triangular at every w and have block 0 equal to s ∈ 𝖦 at the chosen places. Then
k·ι_μ(y) = c · ι_μ(s·y), where c is the product over all w and all l < m of the tame character
`chainTamePart ϑ l` of lift l + 1 at w, evaluated on the determinant of the diagonal block l + 1 of
g_w. -/
lemma algFormRep_lowerChain (ϑ : D.TameChar) (s : D.chosenGL) (y : D.principalForms (D.spaceY 0))
    (k : stdLevel D.E (D.Y D.m)) (g : LevelReductionsY ϑ D.m)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber D.m))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val) :
    algFormRep D.columnsY (D.lastEntry D.m) k.val (lowerChain ϑ y) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
          chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
            ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det) •
        lowerChain ϑ (D.principalRep (D.spaceY 0) s y) := by
  -- Pass from algebraic forms back to forms on `Y_m`; `toAlgForm` commutes with translation.
  let toAlg : D.FormY D.m ≃ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    (D.spaceY D.m).toAlgForm D.isHCParam_paramY
  rw [← map_smul]
  calc algFormRep D.columnsY (D.lastEntry D.m) k.val (toAlg (lowerChainUpTo ϑ D.m y))
    _ = toAlg ((D.spaceY D.m).formRep (typeKernel (D.paramY D.m) (D.signsY D.m)) k.val
          (lowerChainUpTo ϑ D.m y)) :=
      (toAlgForm_formRep D.isHCParam_paramY k.val (lowerChainUpTo ϑ D.m y)).symm
    _ = toAlg (lowerChainUpTo ϑ D.m
          ((∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
              chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
                ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det) •
            D.principalRep (D.spaceY 0) s y)) :=
      congrArg toAlg (formRep_lowerChainUpTo_eq_lowerChainUpTo_smul ϑ le_rfl s y k g hk h_tri
        h_first)

/-- Let ϑ be a tame character with modulus Q and y a form on Y₀ of principal level at the chosen
places. The level `lastLevel ϑ` consists of the k ∈ K₀ on Y_m that reduce to 1 at the chosen places
and are block upper triangular modulo the places of Q. Such a k multiplies the algebraic form
ι_μ(y) = `lowerChain ϑ y` by the value of `lastLevelChar ϑ` at the reductions (k_w) of k: the
product, over these places w and over l < m, of the tame character `chainTamePart ϑ l` of lift l + 1
at w, evaluated on the determinant of the diagonal block l + 1 of k_w. -/
lemma lowerChain_mem_levelSpace (ϑ : D.TameChar) (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ y ∈ levelSpace (algFormRep D.columnsY (D.lastEntry D.m))
      (lastLevel ϑ)
      ((lastLevelChar ϑ).comp (levelOf.reduction (D.levelPlaces ϑ).placeAt
        (lastResidueLevel ϑ))) := by
  refine mem_levelSpace.2 fun k ↦ ?_
  -- The reduction `g` of `k` is block triangular, and trivial at the chosen places.
  obtain ⟨hk, hg_mem⟩ := mem_levelOf.1 k.prop
  set g : LevelReductionsY ϑ D.m :=
    stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt ⟨k.val, hk⟩
  have h_tri (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
      (g x).val.BlockTriangular (blockNumber D.m) :=
    mem_parabolic_of_mem_lastResidueLevel ϑ hg_mem x
  have h_first (x : (D.levelPlaces ϑ).ChosenIndex) :
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        ((1 : D.chosenGL) x).val := by
    rw [eq_one_of_mem_lastResidueLevel ϑ hg_mem x]
    exact submatrix_one_embedding _
  -- Take `s = 1` in the law of the chain; its scalar is the value of `lastLevelChar` at `g`.
  have h_scalar : lastLevelChar ϑ ⟨g, hg_mem⟩ =
      ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
        chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
          ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det := by
    simp only [lastLevelChar, MonoidHom.finsetProd_apply]
    rfl
  refine (algFormRep_lowerChain ϑ 1 y ⟨k.val, hk⟩ g rfl h_tri h_first).trans ?_
  rw [← h_scalar, map_one, Module.End.one_apply]
  rfl

/-- The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m
(`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. -/
def lowerChainAtLevel (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ]
      LevelForm (D.levelPlaces ϑ) (lastResidueLevel ϑ) (lastLevelChar ϑ) D.columnsY
        (D.lastEntry D.m) :=
  (lowerChain ϑ).codRestrict _ (lowerChain_mem_levelSpace ϑ)

end New.Data

end RowChain

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.NormOfChain
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The volume of ι on the target forms as a product of volumes of theta lifts

The volume of a linear map `u` between finite-dimensional Hilbert spaces is
`det (u* u) = u.normDet ^ 2`. For data `D`, the good forms (`New.Data.goodForms`) are the image of
the idempotent `New.Data.e₀`, and the target forms are the good forms on `Y₀`. `D.goodLift ϑ j` is
the restriction of the lift `D.singleLift ϑ j` to the good forms on `W_j`; its range is the space of
lifts.

* `New.Data.liftDeterminant`, `New.Data.chainDeterminant`: the volumes of the lift on the good forms
  and of `ι` on the target forms.
* `New.Data.exists_normDet_goodLift_sq_eq`: the volume of one lift in terms of the determinant on
  the target forms of the series of Rallis' formula.
* `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct`: on the target forms `ι* ι` is the
  product `New.Data.rallisProduct` of these series times `c_Q ^ m`, up to a factor `c ϑ`, where the
  absolute value of `c ϑ` is a product of ratios of Hecke values, a power of the norm of the modulus
  of `ϑ` and a positive constant.
* `New.Data.exists_div_chainDeterminant_one_eq`: the resulting formula for
  `chainDeterminant ϑ / chainDeterminant 1`;
  `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` joins it with the
  positivity of the volumes.
* `New.Data.range_goodLift_le`: the space of lifts is spanned by lifts of good eigenforms.

Notions from other files:
* `New.Data.MFoldTwist`: a twist `ϑ` whose first `m` powers are twists.
* `New.Data.principalForms`: the forms of the fixed parameter on a space that are fixed by the
  principal level at the chosen places.
* `New.Data.singleLift`: the lift from principal forms on `W_j` to algebraic forms on `V_j`.
* `New.DescentPair.twistFactor`: the constant `c_Q` in the norm of one lift.
* `New.Data.lowerChainAtLevel`: the map `ι` from forms of principal level on `Y₀` to algebraic forms
  on `Y_m` of the last level of the twist.
* `New.Data.HasAbsUpToNormPower`: `D.HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is `(f ϑ)²` times a
  constant, possibly zero, and a fixed integral power of the norm of the modulus of `ϑ`.
* `New.Data.quotientRatio`: `D.quotientRatio i j ϑ` is the product of the ratios of Hecke values of
  `D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)`.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is given by `lastResidueLevel` (trivial at
the chosen places, block upper triangular at the places of the twist) with the character
`lastLevelChar` made of the tame characters of the lifts on the diagonal blocks. -/
abbrev Θ (ϑ : D.MFoldTwist) :
    D.targetForms →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
      (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.targetForms.subtype

end

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.LineCoordinates
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.floorGroup_zero _root_.GRHReadable.New.Floors.FloorGroups.floorWeyl_mem_floorGroup _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.FloorGroups.partialUnitriangularGroup_add_two_eq_besselU _root_.GRHReadable.New.Floors.FloorGroups.splitGram_col _root_.GRHReadable.New.Floors.FloorGroups.splitGram_eq_ite_oppositeIndex _root_.GRHReadable.New.Floors.FloorGroups.splitGram_mulVec_and_vecMul_apply _root_.GRHReadable.New.Floors.FloorGroups.weylElem_star _root_.GRHReadable.New.Floors.FloorGroups.weylElem_update _root_.GRHReadable.New.Floors.FloorGroups.weylElem_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_besselU _root_.GRHReadable.New.mem_partialUnitriangularGroup_of_mem_floorGroup _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The polynomial map ζ, the datum Ψ^add and the series Υ; norm, degree and denominator of ζ

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for the standard
definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1 plus
signs. This file defines the constant rows 𝖼, the datum Ψ^add and the series Υ, which is built from
theta kernels of definite spaces. It also defines the polynomial map ζ to the Weyl module of μ⁺ with
P_V = P_{ζ(z)}(X). Here P_V has one determinant det(𝖼; X z) for each column of μ⁺, with variables X
in the positive basis vectors of W_j and variables z in W^add. This file bounds the norm, the degree
and the denominator of ζ.

## Main definitions and results

* `New.HasWeightNormSqLe`, `New.HasWeightNormSqLeIf`: "F has weight κ and squared norm at most b",
  outright or under a condition. Under finite products the weights add and the bounds multiply.
* `New.Data.constantRows`, `New.Data.stackedDetProdCoords`: the matrices 𝖼 of 2m constant rows, one
  for each column of μ⁺ at each infinite place (`New.Data.DetIndex`), and the coordinates of ζ.
* `New.Data.addedDatum`, `New.Data.leftSideSeries`: the datum Ψ^add on W^add and the series Υ.
* `New.Data.toPoly_stackedDetProdCoords`, `New.Data.weylNormSq_comp_eval_stackedDetProdCoords_le`:
  P_V is the polynomial of ζ, and when the entries of Y and the values of z are small, the squared
  norm of ζ(z) is bounded.
* `New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`: ζ is homogeneous of one
  degree `d`, and one integer `H ≤ (d ^ d) ^ 3` clears its denominators.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.DetIndex`: the columns of μ⁺ at the place τ. The number of those of height h < r₊ is
  `(untwistedDescentPair j).colsPlus τ h`, and Δ′ = `D.reducedHalfGap` have height r₊.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.ChoiceIndex`: the choices, each a matrix Λ modulo ϖ² with a class h♭ of U(W♭) and rows
  for the columns of height r₊ (`New.Data.RowChoice`).
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors` for related work.
-/

noncomputable section

/-! ## Norm bounds for products of semi-invariants -/

namespace New.Data

/-!
## Index sets, constant rows, datum and series

`modKernelStdSpace S a b 𝔪 Ψ P` is the theta kernel of a space `S` and a standard definite space,
with characters `a`, `b`, a function `Ψ` on matrices modulo `𝔪` and a polynomial `P`.
`New.stdClassSum K` is the class sum of level `K` on a standard definite space. `New.inclMatrix` is
the matrix of a map of index sets.
-/

section LineDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.Fintype _root_.GRHReadable.New.U _root_.Sum _root_.Equiv

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : D.LiftIndex)

/-- The constant rows: a matrix 𝖼 with 2m rows for each column of μ⁺ at the place τ
(`DetIndex j τ`). Its columns are the r₊ = `D.posRank j` positive indices of W_j and the indices of
W^add. For a column of height h < r₊, row a is the basis vector of W_j at the positive index h + a
if h + a < r₊, and the basis vector number a of E^{3m−j} otherwise. For the l-th column of height
r₊, the rows are the rows `i.rows τ l` of τ(Y), placed in the columns of W♭. -/
def constantRows (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (τ : NumberField.InfinitePlace D.E) :
    DetIndex j τ → Matrix (Fin (2 * D.m)) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
  (fun h ↦ (inclMatrix ℂ fun a : Fin (2 * D.m) ↦
      if ha : (h.1 + a : ℕ) < D.posRank j then Sum.inl ⟨h.1 + a, ha⟩
      else inr (Sum.inl (a.castAdd (D.m - j))))ᵀ) ⊕ᵥ
    fun k : Fin D.reducedHalfGap ↦
      fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (i.rows τ k) id) 0))

/-- The polynomial map ζ: the coordinates, in the columns X at the positive indices of W_j
(`firstColsCoord`), of the product P_V of the determinants det(𝖼; X z), with 𝖼 from
`constantRows j i Y` and the rows of variables indexed by V″. Here `firstColsCoord` reads P_V as a
polynomial in X with coefficients in z (`inFirstCols`) and takes its coordinate at a basis index of
weight μ⁺ (`WeylIndexFamily`). So each coordinate is a polynomial in the variables z in the columns
of W^add. -/
abbrev stackedDetProdCoords (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus →
      MvPolynomial (NumberField.InfinitePlace D.E × FirstFactorIndex j × AddedIndex j) ℂ :=
  firstColsCoord (untwistedDescentPair j).colsPlus
    (stackedDetProd (posEquiv j) (constantRows j i Y))

/-- The coordinate l of the series Υ at h, for the choice `i`: the kernel of ((E^j)⁻, V″)
at (1, h), whose datum is the indicator of the columns of the identity matrix, times the class sum
over h′ in U(E^{3m}) of 𝖺(h′) χ′(h′) 𝖪[ζ_l]((1, h♭, h′), h). Here 𝖺χ′ is `New.Rows.carrierCoeff` at
the character χ′ = χ^j ϑ (`twistedChiMPow`), a class sum of theta kernels of (E^m, E^{3m}). 𝖪 is the
kernel of (W^add, V″) with both characters ν″ = `firstFactorChar` and the datum Ψ^add =
`New.Data.addedDatum` for the matrix Λ of `i`, and ζ = `New.Data.stackedDetProdCoords` is formed
with the short basis `D.shortRows` at the class h♭ of `i`. The first kernel has characters
`upsilonU1 ^ j` (υ on the norm-one ideles) and ν″, and `blockSumOne` forms the block diagonal point
(1, h♭, h′). -/
def leftSideSeries (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (l : WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus) : ℂ :=
  modKernelStdSpace (stdSpace D.E (Fin j)).neg (upsilonU1 ^ j.val) (firstFactorChar ϑ j)
    (D.twistModulus ϑ 2)
      (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (Sum.inl ∘ inr ∘ Sum.inl)) 1) 1 1 h *
    stdClassSum (stdLevel D.E D.CarrierIndex) fun c : Gf D.E D.CarrierIndex ↦
      carrierCoeff D.m (twistedChiMPow ϑ j) c *
        modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
          (D.twistModulus ϑ 2)
          (addedDatum ϑ j i.matrix) (stackedDetProdCoords j i.rowChoice (D.shortRows i.rowChoice) l)
          (1, blockSumOne (1, blockSumOne (i.rowChoice.classRep, c))) h

end LineDefs

/-!
## The polynomial map ζ

The polynomial P_V, which is `New.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `D.FirstFactorIndex j`.
-/

section LineCoordinates

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.New.Rows _root_.Fintype _root_.GRHReadable.New.«GL» _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Complex _root_.Matrix.Module
open _root_.Finset hiding map
open _root_.GRHReadable.Finset

variable {P : Parameters} {D : Data P}

/-- Let μ⁺ be the diagram with `(untwistedDescentPair j).colsPlus τ h` columns of height `h` at the
infinite place `τ`, from the data of the `j`-th theta lift of `D`. The set `DetIndex j τ`, which
indexes the determinants at `τ`, has one element for each column of μ⁺: its cardinality is the sum
of the column counts over the heights below the rank `card (FirstFactorIndex j)` of V″. -/
lemma card_detIndex_eq_sum (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) =
      ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h := by
  -- The weight is `D.reducedHalfGap` at the height `D.posRank j` and vanishes beyond.
  have h_lt : D.posRank j < Fintype.card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  have h_zero : ∀ h ≥ D.posRank j + 1, (untwistedDescentPair j).colsPlus τ h = 0 := by
    grind [descentPair]
  have h_top : (untwistedDescentPair j).colsPlus τ (D.posRank j) = D.reducedHalfGap := by
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  calc Fintype.card (DetIndex j τ)
    _ = ∑ h ∈ range (D.posRank j), (untwistedDescentPair j).colsPlus τ h + D.reducedHalfGap := by
        simp [← sum_range]
    _ = ∑ h ∈ range (D.posRank j + 1), (untwistedDescentPair j).colsPlus τ h := by
        rw [sum_range_succ, h_top]
    _ = ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h :=
        (eventually_constant_sum h_zero h_lt).symm

/-- The number of determinants at the infinite place `τ` is at most `natB + offWeight + Δ + m Δ`:
`D.natB` is the weight b at the b-places as a natural number, `D.offWeight` the weight at the other
places, and Δ = `D.gap` = 2 r⁸ the gap of the data. -/
lemma card_detIndex_le (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap := by
  -- By `card_detIndex_add_firstFactorCharExp` the count is at most the weight `D.liftWeight j τ`,
  -- and `j ≤ m`.
  have h_mul : j * D.gap ≤ D.m * D.gap := mul_le_mul_left j.2.2 D.gap
  grind [card_detIndex_add_firstFactorCharExp j τ, D.weight_le_natB_add_offWeight τ]

/-- Let `l` be a column of μ⁺ and `h` its height. The factor `stackedDet` for `l` is the determinant
of the constant rows `constantRows j i Y τ l` stacked over rows of variables, with `posEquiv j`
matching rows and columns; `inFirstCols` reads it as a polynomial in the first r₊ columns X with
coefficients in the others, z. Specialised by `z` and `φ`, it is the polynomial of a vector whose
weight is one column of height `h` at `τ`, and the squared norm of this vector is at most
`(M ^ 9) ^ (12 m + 1)` if the values of `φ` at the conjugates of the entries of `Y` and at the
values of `z` are at most `M ^ 4`. -/
lemma hasWeightNormSqLeIf_stackedDet (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) (τ : D.Φ) (l : DetIndex j τ) {h : ℕ}
    (h_height : Sum.elim
      (fun x : Σ a : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ a) ↦ (x.fst : ℕ))
      (fun _ : Fin D.reducedHalfGap ↦ D.posRank j) l = h) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (Pi.single τ (Pi.single h 1))
      (.map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (↑(D.M ^ 9) ^ (12 * D.m + 1)) := by
  classical
  -- Clear the columns of `X` after the first `h` by their unit rows, and apply
  -- `exists_toPoly_eq_det_and_weylNormSq_le` to the cleared matrix.
  have h_le : h ≤ D.posRank j := by cases l <;> grind [descentPair]
  have h_rest : D.posRank j - h ≤ j := by
    cases l <;> grind [Fin, Sigma, descentPair, targetParameter_eq]
  have h_lt : h < card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  -- `colSplit` splits off the first `h` columns; `Z` is the rest after clearing.
  let firstCols : Fin (D.posRank j) ≃ Fin h ⊕ Fin (D.posRank j - h) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h_le))).symm
  let colSplit : Fin (D.posRank j) ⊕ AddedIndex j ≃ Fin h ⊕ Fin (D.posRank j - h) ⊕ AddedIndex j :=
    (firstCols.sumCongr (.refl _)).trans (.sumAssoc ..)
  let Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ :=
    of fun a b ↦
      φ ((constantRows j i Y τ l).fromRows (fromCols 0 (of fun u c ↦ z (τ, u, c))) a
        (colSplit.symm (.inr b)))
  have h_clear (x : (Σ _ : D.Φ, FirstFactorIndex j) × ℕ → ℂ) :
      eval x (MvPolynomial.map (φ.comp (eval z))
        (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j)))) =
      (((fromRows 0 (of fun u (c : Fin h) ↦ x (⟨τ, u⟩, c))).fromCols Z).submatrix id
        ((posEquiv j).trans colSplit)).det := by
    simp [stackedDet, AlgHom.map_det, RingHom.map_det, ↓ constantRows, ↓ inclMatrix]
    -- The two matrices differ by the unipotent factor (1 0; T 1), where T holds the cleared
    -- variables: it adds multiples of the upper rows.
    let T : Matrix (FirstFactorIndex j) (Fin (2 * D.m)) ℂ :=
      of fun u a ↦ if h + a < D.posRank j then x (⟨τ, u⟩, h + a) else 0
    refine det_eq_of_eq_det_one_mul (fromBlocks 1 0 T 1) (by simp)
      (ext fun a ↦ ((posEquiv j).trans colSplit).forall_congr_left.mpr ?_)
    -- Compare entries, by the kind of the factor and of the row.
    cases l <;> cases a
    all_goals
      simp [T, Z, Matrix.one_apply, ↓ Matrix.mul_apply, ↓ constantRows, ↓ inclMatrix,
        fromCols_map] at h_height ⊢
      simp +contextual [colSplit, firstCols, inFirstCols, h_height, Fin.cast]
    · -- an upper row vanishes in the first `h` columns
      lia
    · -- in a cleared column the sum over the upper rows has a single nonzero term
      intro b
      have hb_lt : (b : ℕ) < 2 * D.m := by grind
      have hb_pos : h + b < D.posRank j := by lia
      rw [Fintype.sum_eq_single ⟨b, hb_lt⟩]
      · simp [hb_pos]
      · intro a ha
        simp [Fin.val_ne_of_ne ha]
    · -- if `h = posRank j` there is no cleared column
      lia
  obtain ⟨ξ, h_eval, h_norm⟩ := exists_toPoly_eq_det_and_weylNormSq_le τ h_lt
    ((posEquiv j).trans colSplit) Z
  refine ⟨ξ, funext fun x ↦ by rw [h_eval, h_clear], ?_⟩
  rintro ⟨hY_small, hz_small⟩
  have hZ : ∀ a b, ‖Z a b‖ ≤ D.M ^ 4 := by
    -- Each entry is `0`, `1`, an entry of `Y` or a value of `z`.
    cases l <;> simp [Z, colSplit, firstCols, apply_ite, hY_small, hz_small, NeZero.one_le,
      one_le_pow₀, ↓ constantRows, ↓ inclMatrix, Matrix.one_apply, ↓ ite_apply]
  exact h_norm.trans (prod_sum_norm_sq_le_M_pow j h_rest hZ)

/-- At the `j`-th lift, take the product of the determinants of the constant rows
`constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the
first `D.posRank j` columns. Specialise the columns on `AddedIndex j` by `z` and apply `φ`. The
result is the polynomial of a vector of weight μ⁺, the diagram with
`(untwistedDescentPair j).colsPlus τ h` columns of height `h` at `τ`, whose squared norm is at most
`(M ^ 9) ^ ((12 m + 1) N)` if the specialised entries of `Y` and `z` are at most `M ^ 4`. Here `i`
chooses the rows of `Y`, `M = D.M`, and `N` is the total number of determinants over all places. -/
lemma hasWeightNormSqLeIf_stackedDetProd (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (untwistedDescentPair j).colsPlus
      (.map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))))
      (↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ))) := by
  -- `stackedDetProd` is a product of determinants; `HasWeightNormSqLeIf.prod` adds their weights
  -- and multiplies the bounds.
  let height (τ : D.Φ) : DetIndex j τ → ℕ := Sum.elim (fun x ↦ (x.fst : ℕ)) fun _ ↦ D.posRank j
  have h_factors : HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (∑ τ, ∑ l, Pi.single τ (Pi.single (height τ l) 1))
      (∏ τ, ∏ l,
        .map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (∏ τ : D.Φ, ∏ _l : DetIndex j τ, ↑(D.M ^ 9) ^ (12 * D.m + 1)) :=
    .prod fun τ _ ↦ .prod fun l _ ↦ hasWeightNormSqLeIf_stackedDet j i Y φ z τ l rfl
  -- The columns of all the factors together make up the diagram
  -- `(untwistedDescentPair j).colsPlus`.
  have h_weight : (∑ τ : D.Φ, ∑ l : DetIndex j τ, Pi.single τ (Pi.single (height τ l) 1)) =
      (untwistedDescentPair j).colsPlus := by
    -- Below `posRank j` a height occurs once for each such column; at `posRank j` it occurs
    -- `reducedHalfGap` times, which is the column count of the descent pair there.
    simp [height, funext_iff, Fintype.sum_sigma, sum_fin_eq_sum_range, ← mem_range,
      sum_add_distrib, Pi.single_apply]
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  rw [h_weight] at h_factors
  simpa [stackedDetProd, map_prod, mul_sum, ← prod_pow_eq_pow_sum, pow_mul] using h_factors

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables. Its coordinates in the first
`D.posRank j` columns of variables form the vector `stackedDetProdCoords j i Y` of polynomials in
the other columns. Give these other variables the values `z` and apply the ring map `φ`. If the
product becomes the polynomial (`toPoly`) of a vector `ξ`, then the vector of coordinates becomes
`ξ`. -/
lemma comp_eval_stackedDetProdCoords_eq_of_toPoly_eq (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    {ξ : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hξ : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus ξ =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)))) :
    φ ∘ eval z ∘ stackedDetProdCoords j i Y = ξ := by
  -- Coordinates commute with `φ` and with evaluation at `z`, and those of the polynomial of `ξ`
  -- are `ξ`.
  simp [funext_iff, firstColsCoord, map_fockPairing, MvPolynomial.map_map, ← hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. The polynomial of the result is the specialised product of
determinants. -/
lemma toPoly_comp_eval_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
        (φ ∘ eval z ∘ stackedDetProdCoords j i Y) =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
  obtain ⟨ξ, hξ, -⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ, hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. Suppose `φ` of every image `Φ τ (Y a b)` of an entry of `Y` and of
every value `z x` has norm at most `M ^ 4`. Then the squared norm `weylNormSq` of the result is at
most `(M ^ 9) ^ ((12 m + 1) · ∑ τ, card (DetIndex j τ))`. -/
lemma weylNormSq_comp_eval_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    (hY_small : ∀ (τ : D.Φ) (a b : D.FlatIndex), ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4)
    (hz_small : ∀ x : D.Φ × FirstFactorIndex j × AddedIndex j, ‖φ (z x)‖ ≤ D.M ^ 4) :
    weylNormSq (φ ∘ eval z ∘ stackedDetProdCoords j i Y) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ)) := by
  obtain ⟨ξ, hξ, h_norm⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ]
  exact h_norm ⟨hY_small, hz_small⟩

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables (`stackedDetProd`). Read it as
a polynomial in the first `D.posRank j` columns of variables, with coefficients polynomials in the
other columns (`inFirstCols`). It is the polynomial (`toPoly`) of its vector of coordinates
`stackedDetProdCoords j i Y`, of weight `(untwistedDescentPair j).colsPlus`. -/
lemma toPoly_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (stackedDetProdCoords j i Y) =
      inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)) := by
  -- Compare coefficients at every point `z`, using `toPoly_comp_eval_stackedDetProdCoords` for the
  -- identity of `ℂ`.
  refine MvPolynomial.ext _ _ fun d ↦ MvPolynomial.funext fun z ↦ ?_
  have h_spec : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (eval z ∘ stackedDetProdCoords j i Y) =
      MvPolynomial.map (eval z) (inFirstCols
        (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
    simpa using toPoly_comp_eval_stackedDetProdCoords j i Y (RingHom.id ℂ) z
  rw [← coeff_map, ← coeff_map, map_toPoly, h_spec]

/-- Replacing the variables `x` by `c • x` multiplies each coordinate `stackedDetProdCoords j i Y l`
at the `j`-th lift by `c ^ d` for the degree `d = ∑ τ, ∑ h, (N - h) κ(τ, h)`, where `N` is the
number of rows of variables, indexed by `FirstFactorIndex j`, and `κ` the weight
`(untwistedDescentPair j).colsPlus`. -/
lemma aeval_smul_X_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus) {c : ℂ} (hc : c ≠ 0) :
    aeval (fun x : D.Φ × FirstFactorIndex j × AddedIndex j ↦ c • MvPolynomial.X x)
        (stackedDetProdCoords j i Y l) =
      c ^ (∑ τ : D.Φ, ∑ h ∈ range (card (FirstFactorIndex j)),
          (card (FirstFactorIndex j) - h) * (untwistedDescentPair j).colsPlus τ h) •
        stackedDetProdCoords j i Y l := by
  -- The product of determinants is multiplied by `c ^ (N ∑ κ(h))` and the Schur matrix of `c • 1`
  -- is the scalar `c ^ ∑ h κ(h)`; the quotient of the two is `c ^ d`.
  let κ : D.Φ → ℕ → ℕ := (untwistedDescentPair j).colsPlus
  let N : ℕ := card (FirstFactorIndex j)
  have h_schur : schur (n := fun _ ↦ FirstFactorIndex j) (n' := fun _ ↦ FirstFactorIndex j) κ
      (c • 1 : D.Φ → Matrix (FirstFactorIndex j) (FirstFactorIndex j) ℂ) =
      c ^ (∑ τ, ∑ h ∈ range N, h * κ τ h) • 1 := by
    simp [Pi.smul_def, schur_smul, prod_pow_eq_pow_sum, rankAt, N]
  have h_subst : c ^ (∑ τ, ∑ h ∈ range N, h * κ τ h) •
      aeval (fun x ↦ c • MvPolynomial.X x) (stackedDetProdCoords j i Y l) =
      c ^ (∑ τ, ∑ h ∈ range N, N * κ τ h) • stackedDetProdCoords j i Y l := by
    simpa [h_schur, ↓ card_detIndex_eq_sum, -card_sum, prod_pow_eq_pow_sum, mul_sum, ← pow_mul,
      Matrix.one_apply, N, κ] using
      twoSidedSubst_firstColsCoord (c • 1) 1
        (twoSidedSubst_stackedDetProd (posEquiv j) (constantRows j i Y) ..) κ l
  have h_exp : ∑ τ, ∑ h ∈ range N, N * κ τ h =
      (∑ τ, ∑ h ∈ range N, h * κ τ h) + ∑ τ, ∑ h ∈ range N, (N - h) * κ τ h := by
    simp_rw [← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun h hh ↦ by grind
  rw [h_exp, pow_add, mul_smul] at h_subst
  exact smul_right_injective _ (pow_ne_zero _ hc) h_subst

/-- Take the product of the determinants of the constant rows `constantRows j i Y` stacked over
variables, with `posEquiv j` matching rows and columns. Read as a polynomial in the first
`D.posRank j` columns over the polynomials in the others (`inFirstCols`), it has coefficients in
every subring `A` of `ℂ` that contains all the conjugates `Φ τ (Y a b)`. -/
lemma inFirstCols_stackedDetProd_mem_range (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {A : Subring ℂ}
    (hA : ∀ (τ : D.Φ) (a b : D.FlatIndex), Φ τ (Y a b) ∈ A) :
    inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)) ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range := by
  suffices stackedDetProd (posEquiv j) (constantRows j i Y) ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range.comap inFirstCols.toRingHom from this
  refine prod_mem fun τ _ ↦ prod_mem fun k _ ↦ IsIntMatrix.det_mem fun a b ↦ ?_
  rcases a with a | a
  · -- a row of constants
    have h_entry : ∀ u : Fin (D.posRank j) ⊕ AddedIndex j, constantRows j i Y τ k a u ∈ A := by
      cases k <;> simp [apply_ite, hA, ↓ constantRows, ↓ inclMatrix, Matrix.one_apply]
    exact ⟨C (C ⟨_, h_entry (posEquiv j b)⟩), by simp [inFirstCols]⟩
  · -- a row of variables
    simp only [AlgHom.toRingHom_eq_coe, Subring.mem_comap, submatrix_apply]
    rcases posEquiv j b with b | b
    · exact ⟨MvPolynomial.X (⟨τ, a⟩, b.val), by simp [inFirstCols]⟩
    · exact ⟨C (MvPolynomial.X (τ, a, b)), by simp [inFirstCols]⟩

/-- There are a degree `d`, at most `10 m + 1` times the number of determinants over the infinite
places `D.Φ` of the CM field `D.E`, and an integer `0 < H ≤ (d ^ d) ^ 3`, both independent of `i`
and `Y`, such that every `H • stackedDetProdCoords j i Y l` is homogeneous of degree `d` and has its
coefficients in every subring of `ℂ` that contains all the conjugates `Φ τ (Y a b)`. -/
lemma exists_isHomogeneousOverEntries_smul_stackedDetProdCoords (j : D.LiftIndex) :
    ∃ d : ℕ, d ≤ (10 * D.m + 1) * ∑ τ : D.Φ, Fintype.card (DetIndex j τ) ∧
      ∃ H : ℤ, 0 < H ∧ H ≤ (d ^ d) ^ 3 ∧
        ∀ (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
          (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus),
          IsHomogeneousOverEntries j Y d (H • stackedDetProdCoords j i Y l) := by
  -- Let `N` be the number of rows of variables and `κ` the weight. The degree is
  -- `d = ∑ (N - h) κ(h)`, and `H` is the hook number of the complementary diagram `h ↦ κ(N - h)`,
  -- which has at most `d` boxes.
  let N : ℕ := card (FirstFactorIndex j)
  let κ : D.Φ → ℕ → ℕ := (untwistedDescentPair j).colsPlus
  let d : ℕ := ∑ τ, ∑ h ∈ range N, (N - h) * κ τ h
  let H : ℤ := hookNumber (fun τ h ↦ κ τ (N - h)) fun _ ↦ N
  have h_factor (τ : D.Φ) (h : ℕ) : (N - h) * κ τ h ≤ (10 * D.m + 1) * κ τ h := by
    -- `N - h ≤ 10 m + 1` whenever `κ(h) ≠ 0`.
    simp only [card_sum, ↓card_rowIndex, Fintype.card_fin, N, κ]
    grind [Nat.mul_lt_mul_right, descentPair, targetParameter]
  have hd_le : d ≤ (10 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ) := by
    simp only [↓card_detIndex_eq_sum, mul_sum]
    exact sum_le_sum fun τ _ ↦ sum_le_sum fun h _ ↦ h_factor τ h
  have hH_le : H ≤ (d ^ d) ^ 3 := by
    -- Count the boxes at each place, reversing the order of summation.
    refine hookNumber_le (sum_mono fun τ ↦ ?_)
    calc
      _ ≤ ∑ h ∈ range (N + 1), h * κ τ (N - h) := by
        grw [range_mono le_self_add]
      _ = ∑ h ∈ range (N + 1), (N - h) * κ τ (N - (N - h)) := by
        rw [← sum_flip]
      _ ≤ ∑ h ∈ range N, (N - h) * κ τ h := by
        grind only [sum_range_succ]
  refine ⟨d, hd_le, H, hookNumber_pos, hH_le, fun i Y l ↦ ⟨fun c hc ↦ ?_, fun A hA ↦ ?_⟩⟩
  · -- Homogeneity.
    rw [map_zsmul, aeval_smul_X_stackedDetProdCoords j i Y l hc, smul_comm]
  · -- Integrality: the product of determinants has coefficients in `A`, hence so have its
    -- coordinates `c` in the basis of products of minors.
    obtain ⟨F, hF : map (map A.subtype) F =
        inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))⟩ :=
      inFirstCols_stackedDetProd_mem_range j i Y hA
    have h_coord (k : WeylIndex (FirstFactorIndex j) κ) :
        (weylGramOver *ᵥ stackedDetProdCoords j i Y) k ∈ (map A.subtype).range := by
      refine coord_mem_of_coeff_mem (map A.subtype).range.toAddSubgroup 0
        (f := map (map A.subtype) F) ?_ (by simp [coeff_map]) k
      rw [hF, ← toPoly_stackedDetProdCoords j i Y, ← nablaCombination_weylGramOver_mulVec]
      simp [detPow, Fintype.linearCombination_apply, κ]
    choose c hc using h_coord
    -- Over the polynomials with coefficients in `A`, the combination with coordinates `c`, times
    -- `H`, is the polynomial of a vector `ζ`.
    obtain ⟨ζ, hζ⟩ : ∃ ζ : WeylIndex (FirstFactorIndex j) κ →
        MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) A,
        toPoly (fun _ ↦ FirstFactorIndex j) κ ζ = H • nablaCombination κ c :=
      exists_toPoly_eq_hookNumber_dual_smul (fun _ _ _ ↦ rfl) (range_nablaCombination.le ⟨c, rfl⟩)
    have h_map : map (map A.subtype) (nablaCombination κ c) =
        toPoly (fun _ ↦ FirstFactorIndex j) κ (stackedDetProdCoords j i Y) := by
      rw [← nablaCombination_weylGramOver_mulVec, ← funext hc]
      simp [Fintype.linearCombination_apply, ← C_mul']
    -- A vector is determined by its polynomial, so `ζ` maps to `H • stackedDetProdCoords`.
    have h_eq : map A.subtype ∘ ζ = H • stackedDetProdCoords j i Y :=
      toPoly_injective (by rw [← map_toPoly, hζ, map_zsmul, h_map, map_zsmul])
    exact ⟨ζ l, congrFun h_eq l⟩

end LineCoordinates

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.FirstFactors
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors: P_V along W_j and W^add, integrality and size

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for
the standard definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1
plus signs. This file writes P_V as a sum of products of a polynomial in X and a coordinate of
ζ(z), where X are the variables in the positive basis vectors of W_j and z those in W^add. Each
value of Υ is a double class sum of products of three theta kernels of definite spaces, and this
file bounds these kernels. By `New.Data.exists_isIntegralAndSmall_leftSideSeries`, for one constant
`c″ ≠ 0` the first factors φ″, the complex conjugates of c″Υ, are integral away from the norm of Q
and, if Q is empty, all their images under automorphisms of ℂ are small
(`New.Data.IsIntegralAndSmall`).

## Main definitions and results

* `New.Data.renameRowsCols_stackedDetProd_eq_sum`: P_V as a sum of products of a polynomial in X and
  a coordinate of ζ(z).
* `New.Data.exists_isIntegralAndSmall_leftSideSeries`: for 1 ≤ j ≤ m there is one c ≠ 0, independent
  of i, ϑ and h, such that every first factor y = conj (c · Υ) is integral and small in the sense of
  `New.Data.IsIntegralAndSmall`.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.
* `New.Data.stackedDetProdCoords`: the coordinates of the polynomial map ζ.
* `New.Data.leftSideSeries`: the series Υ, built from theta kernels of definite spaces.

## Relation to the literature

The first factors enter the comparison of twisted theta forms on U(W_j) with twist-free ones,
`New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` in
`New.OneLift.ComparisonOperator.ThreeExchanges`: for every twist, an explicit theta form times a
number is a twist-free function, and the squared modulus of the number is a constant independent of
the twist divided by a product of squared Hecke L-values and powers of norms of places. This file
proves that the first factors are integral off the conductor and small when untwisted. The rank one
case (the lift is a scalar of square modulus an L-value), twisting on a square block and integral
theta data are known in the literature. Related work: T. Yang, Theta liftings and Hecke L-functions,
1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner,
The Rallis inner product formula and p-adic L-functions, 2005.
-/

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Rows _root_.MvPolynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.ComplexConjugate _root_.Sum _root_.Fintype _root_.NeZero _root_.RingHom _root_.Real.RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- Replacing the matrix Y by Y·Bᵀ multiplies the matrices `constantRows` on the right by the
transpose of the block diagonal matrix (1, 1, τB, τA) at each τ, whatever A is. -/
lemma constantRows_mul_transpose_eq_mul_fromBlocks (j : D.LiftIndex) (i : D.RowChoice)
    (Y B : Matrix D.FlatIndex D.FlatIndex D.E) (A : Matrix D.CarrierIndex D.CarrierIndex D.E) :
    constantRows j i (Y * Bᵀ) = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((fromBlocks 1 0 0 (fromBlocks B 0 0 A)).map (Φ τ)))ᵀ := by
  ext τ k x z
  -- Write the entry of the product on the right as a sum.
  refine .trans ?_ Matrix.mul_apply.symm
  obtain k | k := k
  · -- A row that is a standard basis vector, in a block where the matrix is the identity.
    obtain z | z | z | z := z
    all_goals
      simp [constantRows, inclMatrix, one_apply]
      split <;> simp [one_apply, eq_comm]
  · -- A row of τ(Y), supported on the block of B.
    obtain z | z | z | z := z <;> simp [constantRows, mul_apply]

/-- The vector `y` of weight `(untwistedDescentPair j).colsPlus` is integral at `h` away from the
norm `ϑ.normQ` of Q (the product of the norms of the places in `ϑ.Q`), and has small conjugates if
`ϑ.Q` is empty: the bound is exp(f m b log² b), for the number f = `D.f` of infinite places, the
weight b = `D.b` and log b = `D.logB`. -/
structure IsIntegralAndSmall (ϑ : D.TameChar) (j : D.LiftIndex) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) : Prop where
  /-- `y` is `p`-integral at `h` for every prime `p` that does not divide `ϑ.normQ`. -/
  weylGauge_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h y ≤ 1
  /-- If `ϑ.Q` is empty, all conjugates of `y` have squared norm at most exp(f m b log² b). -/
  weylNormSq_le (hQ : ϑ.Q = ∅) (φ : ℂ ≃+* ℂ) :
    weylNormSq (φ ∘ y) ≤ Real.exp (D.f * D.m * D.b * D.logB ^ 2)

/-- Expansion of the conjugate of a multiple of the series Υ = `leftSideSeries ϑ j (u, i) h`, for a
tame character `ϑ`, a matrix `u` modulo ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen
places) and a class with rows `i`. Let g = `D.chosenGroupOrder`, a common multiple of the orders of
the stabilisers. There is `c` of modulus one, depending only on `j`, such that the conjugate of g²
c₂ H c₀ conj(c₁) c Υ is g² times a double class sum over U(E^{3m}) and U(E^m) of conjugates of
products of three theta kernels of definite spaces: `k₀` of (E^m, E^{3m}), the conjugate of `k₁` of
(E^j, V″), and c₂ times the kernel of (W^add, V″) at the polynomial vector
`H • stackedDetProdCoords j i (D.shortRows i)`, formed with a short basis of the class. V″ and W^add
are the spaces on `FirstFactorIndex j` and `AddedIndex j`, and the last two kernels have modulus
ϖ²Q. Here `Ψ x` is the conjugate, at `normNegOne • x` (a chosen element of norm −1, reduced), of the
indicator of the matrix of the inclusion E^j → V″ (`inclMatrix`), and `b'` is the inverse of the
character `firstFactorChar ϑ j` times the power rank V″ of `upsilonU1` (υ on the norm-one ideles).
The scalars `c₀`, `c₁`, `c₂` and the integer `H` are arbitrary. -/
lemma exists_star_leftSideSeries_eq_classSum (j : D.LiftIndex) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (c₀ c₁ c₂ : ℂ) (H : ℤ)
      (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
      (i : D.RowChoice) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      let Ψ : Matrix (FirstFactorIndex j) (Fin j) (D.twistModulus ϑ 2).ResidueRing → ℂ := fun x ↦
        (conj ∘ Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1)
          ((D.twistModulus ϑ 2).normNegOne • x)
      let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
        (FirstFactorIndex j)
      let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
        c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
          (1, v) w
      let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' (D.twistModulus ϑ 2) Ψ 1
        (1, 1) h
      star ((D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c : ℂ) •
          leftSideSeries ϑ j (u, i) h) =
        (D.chosenGroupOrder ^ 2 : ℂ) •
          stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
            stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
              star ((k₀ v w * conj k₁) • c₂ •
                modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
                  (firstFactorChar ϑ j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
                  (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
                  (addedDatum ϑ j u) ∘
                (H • stackedDetProdCoords j i (D.shortRows i))) := by
  -- The first factor of Υ, a kernel of ((E^j)⁻, V″), is a multiple of conj k₁. The other factor is
  -- a double class sum once `carrierCoeff` is expanded. Then conjugate term by term.
  obtain ⟨c, hc, h_neg⟩ :=
    exists_conj_modKernel_eq_mul_modKernel_neg (stdSpace D.E (Fin j))
      (stdSpace D.E (FirstFactorIndex j))
  refine ⟨c, hc, fun c₀ c₁ c₂ H u i ϑ h ↦ ?_⟩
  intro Ψ b' k₀ k₁
  ext l
  have h_char : b'⁻¹ * WeilData.upsilonU1 ^ card (FirstFactorIndex j) = firstFactorChar ϑ j := by
    rw [← Nat.card_eq_fintype_card, mul_inv, inv_inv, inv_mul_cancel_right]
  have h_first : conj k₁ = conj c₁ * c *
      modKernelStdSpace (stdSpace D.E (Fin j)).neg (WeilData.upsilonU1 ^ j.val)
        (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
        (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1) 1 1 h := by
    rw [map_mul, h_neg, h_char, mul_assoc]
    simp [Ψ, Prod.mk_one_one]
  -- `θ w` is the kernel of (W^add, V″) at the coordinate `l` of ζ.
  let θ (w : Gf D.E D.CarrierIndex) : ℂ :=
    modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2) (addedDatum ϑ j u) (stackedDetProdCoords j i (D.shortRows i) l)
      (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) h
  have h_series : c₂ * H * c₀ * conj c₁ * c * leftSideSeries ϑ j (u, i) h l =
      stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
        stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
          k₀ v w * conj k₁ * (c₂ * (H * θ w)) := by
    simp only [leftSideSeries, carrierCoeff, classSum_mul, mul_classSum, h_first, k₀, θ]
    ac_rfl
  -- Class sums of vectors are computed coordinate by coordinate.
  have h_coord {n : Type} [Fintype n] [DecidableEq n]
      (F : Gf D.E n → WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      stdClassSum (stdLevel D.E n) F l = stdClassSum (stdLevel D.E n) fun g : Gf D.E n ↦ F g l :=
    map_classSum (Pi.evalAddMonoidHom (fun _ ↦ ℂ) l) F
  have h_scalar : D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c *
      leftSideSeries ϑ j (u, i) h l =
        D.chosenGroupOrder ^ 2 * (c₂ * H * c₀ * conj c₁ * c * leftSideSeries ϑ j (u, i) h l) := by
    ring
  rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, h_scalar, h_series]
  simp [h_coord, map_classSum, θ, ← Int.cast_smul_eq_zsmul ℂ H]

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.adicFiltration
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

/-- `𝒜^⊕`: one copy of the forms on `V°` for each choice. The level `J (ϖ²)` is sufficiently small
(all stabilisers of classes are trivial), so a form is the table of its values at representatives
of the classes, and an inner product is a plain sum over the classes. -/
abbrev _root_.GRHReadable.New.Data.FormTuples : Type := PiLp 2 fun _ : ChoiceIndex j × D.SecondFactorClasses ↦
  SecondFactorFormValues j

/-- The rank `r + 9 m + 1` of `V″` is at most `2 n_m`. -/
lemma card_firstFactorIndex_le_two_mul_n : card (FirstFactorIndex j) ≤ 2 * D.n D.m := by
  rw [card_firstFactorIndex]
  linarith [D.six_mul_r_le_n, D.r_add_one, D.hundred_mul_m_add_nine_lt_k]

/-- The basis of `V″` is large enough to hold the divided directions: `D.CarrierIndex` embeds in
`FirstFactorIndex j`. -/
lemma nonempty_carrierIndex_embedding_firstFactorIndex :
    Nonempty (D.CarrierIndex ↪ FirstFactorIndex j) := by
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  refine nonempty_of_card_le ?_
  rw [card_firstFactorIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- If `card N ≤ card n` and the diagram `κ` has no column of height at least `card N`, then
`HasColumnsBelow n N κ` holds. -/
lemma hasColumnsBelow_of_eq_zero {Φ n N : Type} [Fintype n] [Fintype N] {κ : Φ → ℕ → ℕ}
    (h_card : card N ≤ card n) (h_zero : ∀ (τ : Φ) (h : ℕ), card N ≤ h → κ τ h = 0) :
    HasColumnsBelow n N κ := by
  refine ⟨fun τ ↦ ⟨h_card, fun h h_mem ↦ h_zero τ h (mem_Ioo.1 h_mem).1.le⟩, funext fun τ ↦ ?_⟩
  simp [schurDetExp, h_zero τ (card N) le_rfl]

/-- The indices of `V″ ⊕ V°` other than those of `W_j` in `V″` are `t` in number. -/
lemma card_padIndex_sum_flatIndex_sum_secondFactorIndex :
    card (PadIndex j ⊕ D.FlatIndex ⊕ D.SecondFactorIndex) = D.t := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
  have j_le : j.val ≤ D.m := j.2.2
  simp only [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex]
  omega

variable (ϑ : D.Twist)

/-- For the `j`-th pair `W_j, V_j` and the summand `V″` of `V_j` with basis `FirstFactorIndex j`:
the rank of `V″` is at most that of `V_j`, and the diagram `μ⁺`, given by its numbers `colsPlus τ h`
of columns of height `h` at the infinite place `τ`, has no column whose height is at least the rank
of `V″` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsPlus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
    rw [card_firstFactorIndex, D.card_rowIndex_sum_fin]
    omega
  · -- the entry `h - 1` of the row parameter lies below `-w_j`
    have h_rank : D.posRank j ≤ h - 1 := by
      have j_le : j.val ≤ D.m := j.2.2
      rw [card_firstFactorIndex] at h_le
      rw [posRank]
      omega
    have h_below : D.targetParameter τ (h - 1) + D.liftWeight j τ ≤ -D.halfGap :=
      D.targetParameter_add_liftWeight_le_neg_halfGap τ h_rank
    simp only [descentPair]
    omega

/-- For `D.descentPair ϑ j`, its diagram `μ⁻` (`colsMinus`) satisfies `HasColumnsBelow`: the rank of
`V°` is at most that of `V_j` (`D.RowIndex ⊕ Fin D.t`), and `μ⁻` has no column whose height is at
least the rank of `V°` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsMinus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) D.SecondFactorIndex (D.descentPair ϑ j).colsMinus := by
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · -- as `r ≤ h`, both entries of the row parameter in the formula are the entry `0`
    have h_index : D.r - h - 1 = D.r - h := by
      rw [Fintype.card_sum, D.card_rowIndex] at h_le
      omega
    simp only [descentPair, h_index]
    omega

/-- The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. The indices of `W_j`
come first in `V″`. The divided directions are given by an arbitrary embedding of `D.CarrierIndex`
in `FirstFactorIndex j`. The splitting and both embeddings in `FirstFactorIndex j` do not depend on
the twist. -/
def splittingV : DividedSplitting (FirstFactorIndex j) D.SecondFactorIndex D.CarrierIndex
  (D.descentPair ϑ j)
    Function.Embedding.inl where
  -- keep the indices of `W_j`, which come first in `V″`, and number the remaining ones
  ε := (Equiv.sumAssoc ..).trans <| (Equiv.sumAssoc ..).trans <|
    Equiv.sumCongr 1 (Fintype.equivFinOfCardEq
      (card_padIndex_sum_flatIndex_sum_secondFactorIndex j))
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb _ := rfl
  dividedEmb := (nonempty_carrierIndex_embedding_firstFactorIndex j).some
  hasColumnsBelow := ⟨hasColumnsBelow_colsPlus j ϑ, hasColumnsBelow_colsMinus j ϑ⟩

/-- The level `J_Λ` on `V″` of a matrix `Λ` modulo `ϖ²`. It is `rowFixingLevel` for the rows of `Λ`
and of `ϖ • 1`: its elements are `1` modulo `ϖ` and fix `Λ` modulo `ϖ²`, and modulo `ϖ² Q`, for `Q`
the product of the twist places, their columns off the indices of `W_j` are those of the identity
matrix. -/
abbrev gluingLevel
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
      (D.descentPair ϑ j).chosenModulusSq.ResidueRing) :
    Subgroup (Gf D.E (FirstFactorIndex j)) :=
  rowFixingLevel (D.descentPair ϑ j).toLevelPlaces ((splittingV j ϑ).stackOverGenScalar Λ)
    (splittingV j ϑ).fixedEmb

/-- The level `J_Λ` (`gluingLevel`) is sufficiently small: at every point `g` the stabiliser
`classAut` is trivial. -/
lemma classAut_gluingLevel_eq_bot
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ j).chosenModulusSq.ResidueRing)
    (g : Gf D.E (FirstFactorIndex j)) :
    classAut (stdSpace D.E (FirstFactorIndex j)).embFin.range (gluingLevel j ϑ Λ) g = ⊥ := by
  have h_le : gluingLevel j ϑ Λ ≤ D.chosenLevel := rowFixingLevel_le_levelOf (splittingV j ϑ) Λ
  exact D.classAut_eq_bot_of_le_chosenLevel h_le (card_firstFactorIndex_le_two_mul_n j) g

/-! ### The first factors -/

/-! ### The gluing map and the slices of lifts -/

/-! ### Integrality and size of the gluing map -/

/-! ### Periods of false lifts -/

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-! ### Injectivity of `Θ°` -/

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainValuation
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.IsSplitLevel end GRHReadable.New.IsSplitLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file proves that the value of a chain of theta lifts is a sum over classes. It deduces a
general p-adic gauge bound for the chain. It then gives gauge and norm bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `New.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `New.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.chainCombination_eq_sum`: take a chain that is jointly invariant for the kernels
  `D.liftKernel ϑ`. Its value at `g D.m` is a sum over tuples of classes for the levels
  `D.levelX j`, `j < D.m`, and over the tuples x in the support of Ψ. The terms are the kernel
  products times Ψ x.
* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `New.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

/-! ## Gauge and norm bounds for the restriction of forms -/

section RestrictionGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.WithZero _root_.GRHReadable.New _root_.GRHReadable.New.IsSplitLevel _root_.GRHReadable.New.Gf _root_.NeZero _root_.Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
open scoped _root_.Classical in
/-- Let `φ : D.FormX D.m` be an algebraic automorphic form on the unitary group of the hermitian
space `X_m`, and `D.restrictToY φ` its restriction to the subspace `Y_m` orthogonal to the last
basis vector. For each infinite place `τ : D.Φ` of `E`, let `w = inducedPlace τ` be the place above
`p` that `ιₚ ∘ τ` induces; the map `adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[p]`
through its component at the conjugate place `w̄`. Suppose that this component of `d` is
`diag (1, …, 1, N)` if `w̄` lies in `D.piNPlaces`, the primes dividing `π = D.piN` (where
`π π̄ = N`), and `1` otherwise. Then `GaugeLe d c φ` implies the bound `c` for the restriction, with
base point `1`. -/
lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by
  -- The branching map turns the action of `d⁻¹` into a scalar with the absolute value of the scalar
  -- in `restrictToY`; and it has integer entries, so it does not increase norms.
  have h_integral (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ_[p]) :
    ‖D.branching.map (↑) *ᵥ ξ‖ ≤ ‖ξ‖ := by
    simpa using norm_mulVec_le (c := 1) (by simp [IsUltrametricDist.norm_intCast_le_one]) ξ
  intro g
  suffices h_eq : weylGauge D.columnsY (D.lastEntry D.m) (g * 1) ((D.restrictToY φ).1 g) =
      ‖D.branching.map (↑) *ᵥ weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) *ᵥ
        (ιₚ ∘ φ.1 (D.borderU g))‖ from
    h_eq.trans_le ((h_integral _).trans (hφ (D.borderU g)))
  -- At `τ`, `(diag (g, 1) * d)⁻¹` is the block matrix `diag (g⁻¹, s τ)`.
  let s (τ : D.Φ) : ℂ_[p]ˣ := (d.1.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_block (τ : D.Φ) : ((D.borderU g * d)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1 =
      GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl _))
        (fun τ ↦ ((g * 1)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1) (fun τ ↦ s τ) τ := by
    simp [s, ← map_inv, ← ext_iff, borderU, GL.blockScalar, map_inv _ d.1, hd]
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have h_restrict : (D.restrictToY φ).1 g = a • D.branching.map (↑) *ᵥ φ.1 (D.borderU g) := rfl
  have h_intertwine : D.branching.map (↑) * weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) =
      (∏ τ, s τ ^ D.branchExponent τ) • (weylRep D.columnsY (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.1) *
        D.branching.map (↑)) :=
    D.isBranchingMap_branching.mul_weylRep _ _ s _ h_block
  -- The scalars: `weightEmbedding ιₚ τ π = ιₚ (Φ τ π̄)` has the absolute value of `N` if
  -- `star (inducedPlace τ)` divides `π`, and is a unit if not.
  have h_norm (τ : D.Φ) : NormedField.valuation.comap (weightEmbedding ιₚ τ) D.piN =
      NormedField.valuation.comap (weightEmbedding ιₚ τ)
        (if star (inducedPlace τ) ∈ D.piNPlaces then D.N else 1) := by
    rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
    split <;> simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation, intValuation_piN, D.isSplitLevel_piNPlaces.v_natCast, piNPlaces]
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ D.branchExponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ (D.piN : D.E)‖ ^ D.branchExponent τ =
        ∏ τ, ‖weightEmbedding ιₚ τ (if star (inducedPlace τ) ∈ D.piNPlaces then (D.N : D.E) else 1)‖
          ^ D.branchExponent τ :=
      prod_congr rfl fun τ _ ↦ congrArg (· ^ D.branchExponent τ) (congrArg NNReal.toReal (h_norm τ))
    simpa [a, s, hd, apply_ite, starRingEnd_apply (R := D.E)] using h_prod
  have h_comp : ιₚ ∘ (D.branching.map (↑) *ᵥ φ.1 (D.borderU g)) =
      D.branching.map (↑) *ᵥ (ιₚ ∘ φ.1 (D.borderU g)) := funext (by simp [mulVec_eq_sum])
  rw [h_restrict, weylGauge_smul, mulVec_mulVec]
  -- `erw`, as `D.X D.m` and `InitIndex ⊕ Unit` agree only after unfolding
  erw [h_intertwine, smul_mulVec, ← mulVec_mulVec, Units.smul_def, norm_smul]
  rw [h_scalar, weylGauge, h_comp]

/-- For `p ≠ N`, a form that has gauge at most `c` at every point has a restriction to `Y_m` with
the same bound. -/
lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D
    (by simp [D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp, p_mem_inducedPlace,
      Units.ext_iff]) hφ

end New.Data

end RestrictionGauge

/-! ## Values of source forms -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourLattice
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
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
# The neighbour lattice of a pair of edges

Take definite spaces with bases indexed by `X ⊕ Unit`, `X'` and `X'' ⊕ Unit`, written `X`, `X'`,
`X''` for short, and let `e` and `e''` be the last basis vectors of the first and of the third. An
explicit unitary carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to `neighbourLattice`. Away
from `N` this lattice is the standard one with scaled rows. Above `N` it is a neighbour of the
standard lattice, and the translations `neighbourTranslation` represent it modulo its integral
points. The sums `neighbourCosetRep` of these and of scaled rows away from `N` represent the whole
lattice modulo its integral points.

Notions from other files:
* `𝔸f E` is the ring of finite adeles of the CM field `E` and `Ô E` its subring of integral adeles;
  `star` is complex conjugation and `idem S` is the adele that is `1` on `S` and `0` off it.
* `IsSplitLevel P N`: the places above the prime `N` are those in `P` and their conjugates, all
  split of degree one and unramified.
* `IsSplitSquarefree P N π`: the idele `π` is a uniformiser on `P` and a unit elsewhere,
  `N = π π̄`, and `P` does not meet its conjugate.
* `stdLattice E ι` consists of the vectors with integral entries, `integralBox ι S` of those whose
  entries are integral at the places of `S`; `S.conjClosure` is `S` with its conjugate places.
* `residueOverN y` is the adele `y / N` at `P`, for residues `y` modulo `N` at the places of `P`.
* `Gf E ι` is the group of unitary matrices over `𝔸f E` with rows and columns indexed by `ι`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.stdLattice

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ}
  {β : Ô E}
  {δ : 𝔸f E}

section Entries

omit [Fintype X] [Fintype X'] [Fintype X'']

lemma normNegOne_mem : (normNegOne (E := E) : 𝔸f E) ∈ Ô E :=
  SetLike.coe_mem _

end Entries

end Unitary

end

end New.Seesaw
end GRHReadable
end


