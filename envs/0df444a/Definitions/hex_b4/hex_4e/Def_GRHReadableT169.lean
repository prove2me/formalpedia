-- Prove2me | Definitions.hex_b4.hex_4e.Def_GRHReadableT169
-- name    : GRHReadableT169
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:45.797687+00:00
-- url     : https://prove2.me/theorems/b44e8a5a-2349-5d13-90af-0dfe275320db
-- title:
--   Definitions bundle GRHReadableT169 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 54 declarations of that development: 5 definitions, 3 instances and 46 theorems. The definitions and types are `GRHReadable.New.Data.gluingTuple`, `GRHReadable.New.Data.liftLoss`, `GRHReadable.New.Data.neighborCharge`, `GRHReadable.New.Data.neighborExponent`, `GRHReadable.New.Data.triangleGLCard`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Congruences.GaloisRepresentations.RowsFromEigensystems`, `New.Derivatives.Vacuum.Divisibility`, `New.Derivatives.Vacuum.JetIntegrality`, `New.Derivatives.Vacuum.StandardDataProducts`, `New.Determinant.AuxiliaryForms.PathData`, `New.OneLift.ComparisonOperator.GluingMaps`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.UpperBound.Divisibility.ChainDatumExpansion`, `New.UpperBound.Divisibility.ChainValuation`, `New.UpperBound.Divisibility.JetExponent`, `New.UpperBound.Divisibility.MarkedPrimes`, `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes`, `New.UpperBound.Kernels.DefiniteKernelSize`, `New.UpperBound.Kernels.ThetaLiftGauge`, `New.UpperBound.Objects.LiftChains`.
--
--   **Imports.** It imports the bundles `GRHReadableT158`, `GRHReadableT159`, `GRHReadableT160` and `GRHReadableT161` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT177`, `GRHReadableT178` and `GRHReadableT179`; the proofs of `GRHReadable.New.Data.exists_isTestForm_le_norm_inner_trivialLift`, `GRHReadable.New.Data.injective_lift_targetLattice`, `GRHReadable.New.Selmer.denominatorLe_range_goodLift`, `GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe`, `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`, `GRHReadable.New.Selmer.isNegligible_denominatorError`, `GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound`, `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`, `GRHReadable.New.Selmer.sum_localDefectBound_mul_log_le` and `GRHReadable.New.Selmer.sum_padicValNat_mul_log_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_2a.hex_51.Def_GRHReadableT160
import Definitions.hex_51.hex_f7.Def_GRHReadableT161

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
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

/-! ### The residue characters, and size bounds -/

variable (D) in
/-- The logarithm of `D.chosenGroupOrder` is at most `D.x ^ 32`, where `D.x = exp D.logX` is a scale
of the data `D`. -/
lemma log_chosenGroupOrder_le : log D.chosenGroupOrder ≤ D.x ^ 32 := by
  -- `GL n` over a field with `q` elements has at most `q ^ n²` elements.
  have h_order : D.chosenGroupOrder ≤ D.M ^ ((D.r * D.t) ^ 2 * D.f) :=
    calc _ = ∏ i : Fin 2, Nat.card (GL (Fin (D.r * D.t)) (ZMod (D.levelPrime i))) ^ D.f :=
          D.card_pi_GL_chosenPlace (D.r * D.t)
      _ ≤ ∏ i : Fin 2, (D.levelPrime i ^ (D.r * D.t) ^ 2) ^ D.f := by
          gcongr with i
          simpa using card_GL_le (n := Fin (D.r * D.t)) (ZMod (D.levelPrime i))
      _ = D.M ^ ((D.r * D.t) ^ 2 * D.f) := by
          simp only [← pow_mul, Fin.prod_univ_two, Data.M, mul_pow (D.levelPrime 0)]
  calc log D.chosenGroupOrder ≤ log (D.M ^ ((D.r * D.t) ^ 2 * D.f) : ℕ) :=
        log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 h_order)
    _ = (D.r * D.t) ^ 2 * D.f * log D.M := by simp
    _ ≤ exp (32 * D.logX) := D.le_of_hasLogBound
    _ = D.x ^ 32 := exp_nat_mul D.logX 32

/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) :=
  hasLogUpper_of_le_of_nonneg D.log_chosenGroupOrder_le (log_natCast_nonneg _)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.RowsFromEigensystems
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq
namespace GRHReadable.New.Data end GRHReadable.New.Data
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Main summand conditions on Hodge–Tate jumps and existence of main summands for Hecke eigensystems

This file passes from Hecke eigensystems of forms to the main summands (`New.Selmer.IsMainSummand`)
that enter the Selmer groups. The Hodge–Tate jumps occurring for the main summands of the descent
pairs (W_j, V_j) satisfy the numerical conditions `New.Selmer.IsMainSummandWeights`. Each such jump
is small or near `∓ w_j`, and few jumps are small. At a pair of conjugate embeddings at most
rank-many jumps are negative.

## Main definitions and results

* `New.Selmer.isMainSummandWeights_mainPair`: the single jump of a main pair obeys
  `New.Selmer.IsMainSummandWeights` in rank `1`.
* `New.Selmer.isMainSummandWeights_descentPair`: the jumps built from `New.Data.targetParameter` and
  `New.Data.liftWeight` obey `New.Selmer.IsMainSummandWeights` in rank `D.r`.
* `New.Selmer.exists_isMainSummand_of_isRepOfType`: take a representation `R` with admissible labels
  whose shifted jumps obey `New.Selmer.IsMainSummandWeights`. Assume its traces are limits of the
  values of `b`. Then it gives a representation `T` with `New.Selmer.IsMainSummand O b T`.
* `New.Selmer.exists_isMainSummand_descentPair`: a Hecke eigensystem of a good form on
  `D.spaceW D.m` gives a main summand for each descent pair of the trivial twist.

Notions from other files:
* `New.Selmer.IsMainSummandWeights D r t J`: numerical conditions on the jumps `J σ`, a multiset of
  integers for each complex embedding `σ` of the CM field `D.E`.
* `New.Selmer.IsMainSummand O z T`: `T` is like a main summand, and for every twist of the pair `O`
  by a tame character `ϑ` the normalised representation attached to a lift of the system `z` has the
  trace of `T` twisted by `ϑ⁻¹` plus a string of powers of the inverse cyclotomic character.
* `New.Selmer.IsLiftSetting O c ϑ`: the descent pair `O` fits the twist `ϑ` and the labels `c` are
  admissible.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of level `S`
  (`New.Selmer.IsConjSelfDualOfLevel`) with jumps `J`, and inertia at the chosen places acts through
  the roots of the labels `c`.
* `New.Data.goodForms`, `New.Data.eigenPart`: the image of the idempotent e₀ on forms of principal
  level at the chosen places, and the forms on which the Hecke operators act by given scalars.

## Relation to the literature

The Galois representation of each eigenform in a space of theta lifts has the trace of a twisted
block, which does not depend on the twist, plus a string of powers of the inverse cyclotomic
character. This shape follows from the unramified theta correspondence. Related work: Rallis,
Langlands' functoriality and the Weil representation, 1982; Khare–Larsen–Savin, Functoriality and
the inverse Galois problem, 2008; Arias-de-Reyna–Dieulefait–Shin–Wiese, Compatible systems of
symplectic Galois representations III, 2015.
-/

namespace New.Selmer

/-! ## The jumps of descent pairs and of main pairs satisfy the conditions on a main summand -/

section RowJumps

open _root_.NumberField _root_.Multiset _root_.GRHReadable.New.Data _root_.Int

variable {P : Parameters} {D : Data P}

/-- The sign `cmSign` of a complex embedding (`1` on the CM type, `-1` off it) changes under complex
conjugation. -/
@[simp]
lemma cmSign_star (σ : D.E →+* ℂ) : cmSign (E := D.E) (star σ) = -cmSign σ := by
  grind [cmSign, neg_neg, Φ_mk_eq_or_star_eq, InfinitePlace.mk_eq_iff]

end RowJumps

/-! ## One main summand for all twists, and main summands from eigensystems of good forms -/

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.JetIntegrality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperHSubRealHAddMaxOfNat _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instHasLogUpperSumRealHAddOfCastCard _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instTraceOne𝔸f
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

/-- Let `V` be a hermitian space over the cyclotomic extension `P.E s` of the imaginary quadratic
field `P.K`, and let `δ` be an integer of `P.K`. The integral vacuum `intVacuum V` is the vacuum
vector of `𝒮 V` times the power `vacuumScale ^ card n` of a fixed nonzero scalar. Its translate by
the Heisenberg operator of a finite adelic vector `x` with `δ x` integral above `p` is one of the
generators of the standard data of level `δ`. -/
lemma finHeisenbergOp_intVacuum_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    V.finHeisenbergOp x (intVacuum V) ∈ standardData V δ :=
  subset_span ⟨x, hx, rfl⟩

end New.Parameters
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.StandardDataProducts
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard data as products of theta functions of the curve

* `New.IsTightFrame.isResolution`: a tight frame of length `b²` gives a resolution of the identity
  on `Eⁿ`.
* `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`: a product of translates of `θ` by
  `δ`-division points, taken at `δ̄ z`, is a power of a product of copies of `θ` times an integral
  series.
* `New.Parameters.exists_isVacuumExpansion`: the integral vacuum is an integral combination of
  translates of a vector whose theta function is a product of copies of `θ` along a tight frame;
  `New.Parameters.IsVacuumExpansion` collects the properties of this expansion.
* `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`: the theta function of standard data of
  level `δ ≠ 0`, taken at `δ̄ (√(2π / √d) / Ω₀) z` with `d` and `Ω₀` as below, is the power `δ δ̄`
  of the product of `θ` along a resolution of the identity times an integral series in the
  parameters of these copies.

Standard data are integral combinations of translates of the integral vacuum. The proof has three
steps. Fourier inversion writes the integral vacuum through the translates of one product of copies
of `θ`, with a denominator prime to `p`. A translate of this product is a product of translates.
Each translated factor falls under the integrality principle on one curve.

Notions from other files:
* `finiteImage x` is the finite adelic vector `α⁻¹ x` of a rational vector `x`, where `α` is the
  idele of the Weil data of `E`; its coordinates lie in `Ô E` exactly when those of `x` lie in the
  lattice `𝔞₀ = E ∩ α Ô`.
* `V.ϱ (finVec x)` is the Heisenberg translation of `𝒮 V` by the finite adelic vector `α x`, called
  the translation by `x` below, and `V.finHeisenbergOp x` is this translation times a root of unity.
* `intVacuum V`, the integral vacuum, is the vacuum `V.vacElem` (a Gaussian times the signed
  indicator of the standard lattice) times a fixed power of the vacuum scale of the parameters.
* `daggerForms u` are the linear forms `u_j† z` read in `ℂ_p`, and `C.thetaProd μ m` is the product
  `∏ θ(μ_j z) ^ m j` of copies of the theta function of the curve `C`.
* `V.jetSeries c f` is the Taylor series of the theta function of `f` in Fock's coordinates, taken
  at `c z`. Here `P.areaScale` is the number `√(2π / √d)`, where `K = ℚ(√-d)`, and `P.cmPeriod` is
  the fixed period `Ω₀` of `K`: the lattice of the curve `P.cmCurve` is `Ω₀ 𝓞_K`. The factor
  `P.areaScale / P.cmPeriod` passes from Fock's coordinates to those of the curve
  `ℂ / cmPeriod 𝓞_K`.
* `finiteImage id a ∈ Ô E` says that the element `a` of `E` lies in `𝔞₀`; `Φ τ` is the complex
  embedding of the infinite place `τ` in the CM type.
* `IsTightFrame w m M` says that the `w i` lie in `𝔞₀` and that the matrix
  `(∑ m i τ(w i) conj σ(w i))`, indexed by infinite places `τ` and `σ`, is `M` times the identity.
  The number `M` is called the length of the frame.
* `V : Space E n ε` is a hermitian space of rank `n` with signs `ε` at the infinite places, together
  with an adelic point, `𝒮 V` is its Weil model, `V.θ` the theta functional on it, and
  `V.finitePart` the span of the images of the vacuum under the operators `V.finHeisenbergOp x`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` read in `ℂ_p`, and `linearSeries μ` the linear
  form `μ` as a power series. `C.twistedTranslate k a f` is the translate of `f`, of weight `k`, by
  `a` times the factor that keeps it a theta function.
-/

open _root_.NumberField _root_.ComplexConjugate

namespace New

namespace Parameters
open _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.New.QuadField _root_.GRHReadable.New.CMLattice

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

/-- Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral
combination of images of the integral vacuum under the finite Heisenberg operators of points that
`δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j`
forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at
the places above `p`. For these, the Taylor series of the theta function of `f` at
`δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an
integral series in the parameters of the curve at the forms `u_j† z`. -/
lemma exists_jetSeries_map_eq_thetaProd_pow_mul {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
        (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) f).map ιₚ =
          P.cmCurve.thetaProd (daggerForms u) m ^ N * H := by
  obtain ⟨b, I, _, w, F, J, _, y, a, h_exp⟩ :
      ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V) (J : Type) (_ : Fintype J)
        (y : J → n → 𝔸f (P.E s)) (a : J → embValRing), IsVacuumExpansion p V b w F y a :=
    exists_isVacuumExpansion p V
  have hb : p.Coprime b := h_exp.coprime
  have hw_int : ∀ i : I, finiteImage w i ∈ Ô (P.E s) := h_exp.isTightFrame.finiteImage_mem
  -- `M k` consists of the vectors for which the claim holds with the resolution `w / (b k)`.
  let μ (k : ℕ) : I × n → InfinitePlace (P.E s) × n → ℂ_[p] :=
    daggerForms (resolutionVectors w (b * k))
  let M (k : ℕ) : Submodule embValRing (𝒮 V) := thetaMultiples V (μ k)
    (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) (P.cmCurve.thetaProd (μ k) (fun _ ↦ k * k) ^ N)
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  -- A translate of `F` by a point `x` with `δ x` integral above `p` is the translate by a rational
  -- `γ` with `m δ γ` in the lattice, so its series is a product of translates of `θ` by points
  -- that `m b δ` takes to periods. It lies in `M k` for the nonzero multiples `k` of `m b`.
  have h_translate (x : n → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal) :
      ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → V.ϱ (finVec x) F ∈ M k := by
    obtain ⟨γ, m, h_eq, hm, hγ⟩ : ∃ (γ : n → P.E s) (m : ℕ),
        V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧ p.Coprime m ∧
        ∀ c : n, finiteImage id (m * (algebraMap P.K (P.E s) δ * γ c)) ∈ Ô (P.E s) :=
      exists_rho_finiteImage_eq_and_coprime_mul_mem h_exp.mem_finitePart hx
    refine ⟨m * b, hm.mul_right hb, fun k hk h_dvd ↦ ?_⟩
    rw [← h_eq]
    exact mem_thetaMultiples_of_jetSeries_eq_prod hδ_ne hN hk
      (fun i ↦ mul_neg_sum_mul_conj_mem_cmCurve_lattice (hγ i.2) (hw_int i.1) hb_ne h_dvd)
      (h_exp.jetSeries_eq_prod γ (conj δ))
  obtain ⟨m, hm, hf_mem⟩ : ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → f ∈ M k := by
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      -- A generator is a combination of the translates of `F` by the `x + y j`, and the `y j` are
      -- integral above `p`. Take the product over `j` of the numbers given by `h_translate`.
      choose m hm h_mem using fun j : J ↦ h_translate (x + y j)
        (add_mem hx (mem_integralAfter_of_nsmul_mem hb (h_exp.nsmul_mem_stdLattice j)))
      refine ⟨∏ j : J, m j, .prod_right fun j _ ↦ hm j, fun k hk h_dvd ↦ ?_⟩
      rw [h_exp.intVacuum_eq_sum, map_sum]
      refine sum_mem fun j _ ↦ ?_
      obtain ⟨c, hc⟩ : ∃ c : embValRing,
          V.finHeisenbergOp x (V.ϱ (finVec (y j)) F) = c • V.ϱ (finVec (x + y j)) F :=
        exists_finHeisenbergOp_rho_eq_smul x (y j) F
      rw [(V.finHeisenbergOp x).map_smul_of_tower, hc]
      exact (M k).smul_mem (a j) <| (M k).smul_mem c <|
        h_mem j k hk ((Finset.dvd_prod_of_mem m (Finset.mem_univ j)).trans h_dvd)
    | zero => exact ⟨1, by simp, fun k _ _ ↦ zero_mem (M k)⟩
    | add g g' _ _ hg hg' =>
      rcases hg, hg' with ⟨⟨m, hm, hg⟩, ⟨m', hm', hg'⟩⟩
      exact ⟨m * m', hm.mul_right hm', fun k hk h_dvd ↦ add_mem
        (hg k hk (dvd_of_mul_right_dvd h_dvd)) (hg' k hk (dvd_of_mul_left_dvd h_dvd))⟩
    | smul c g _ hg =>
      exact hg.imp fun m ⟨hm, hg⟩ ↦ ⟨hm, fun k hk h_dvd ↦ (M k).smul_mem c (hg k hk h_dvd)⟩
  have hm_ne : m ≠ 0 := ne_zero_of_prime_coprime hm
  -- Membership of `f` in `M m` is the asserted factorization for the resolution `w / (b m)`.
  exact ⟨I × n, inferInstance, resolutionVectors w (b * m), fun _ ↦ m * m,
    h_exp.isTightFrame.isResolution hb_ne hm_ne,
    finiteImage_resolutionVectors_mem hw_int (hb.mul_right hm), hf_mem m hm_ne dvd_rfl⟩

end Parameters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.Divisibility
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality and divisibility of the derivatives of standard data

This file bounds the valuations of the derivatives of the Taylor series of standard data along
homogeneous integral polynomials.

* Standard data of level `δ` at `p` (`standardData`): the span over the `p`-integral complex numbers
  (`embValRing`) of the translates of the integral vacuum by the points `x` for which `δ * x` is
  integral above `p`.
* `V.jetSeries a f`: the Taylor series at `0` of the theta function of `f`, with the variables
  scaled by `a`; the scale `P.jetScale s` is `periodFactor * areaScale / cmPeriod`.
* `jet R Q F`: the derivative `Q(∂) F` at `0`.
* The normal form (`HasNormalForm`): after scaling the variables by `ϖ`, an integral series times
  the exponential of a multiple of the coupling series of the pairs of partner places.
* `ιₚ`: the embedding of `ℂ` into `ℂ_[p]` that comes with `PadicPlace p`.

## Main definitions and results

* `New.Parameters.norm_jet_jetSeries_le_pow`: a lower bound for the valuations of the derivatives of
  the Taylor series of standard data along homogeneous integral polynomials.
* `New.Parameters.exists_hasNormalForm_jetSeries`: at a non-split prime the Taylor series of
  standard data of level one has the normal form.
* `New.Parameters.norm_jet_minorProd_jetSeries_le`: so its derivatives along products of minors have
  the predicted divisibility up to a loss of `card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ
  N) 1))`, where `N = card n'`.
* `New.Parameters.norm_schurJet_jetSeries_le_of_charges`: the bound with removed columns and charges
  for the derivatives along the entries of the Schur matrices.
-/

/-!
## Integrality of the derivatives of standard data at all primes

The theta function of standard data of level `δ`, taken at `conj δ * (areaScale / cmPeriod) * z`, is
a power of the product of copies of `θ` along a resolution of the identity times an integral series
in copies of the parameter.
-/

section JetIntegrality

open _root_.NumberField _root_.ComplexConjugate

namespace New.Parameters

/-- **Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of
`K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix
as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the
combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in
`ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that
`δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the
theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in
`embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F`
at `0` (`jet`) has norm at most one in `ℂ_[p]`. -/
lemma norm_jet_jetSeries_le_one {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ)
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype)
      (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f))‖ ≤ 1 := by
  -- The theta function at `conj δ * (areaScale / cmPeriod) * z` is a power of the product of copies
  -- of `θ` along a resolution `u` times an integral series `H` in the parameters. Scaling `z` by
  -- `a = d * periodFactor` turns the forms `u† z` into `d` times integral forms `ν`. The exponent
  -- is `N = δ δ̄`, the degree of multiplication by `δ` on the curve.
  obtain ⟨N, -, h_area_mul⟩ := exists_isIsogeny_of_mul_mem_lattice
    (P.cmCurve.mul_mem_of_quadInt (a := δ) ⟨δ, rfl⟩)
  have hN : δ * conj (δ : ℂ) = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos _).ne') h_area_mul
  obtain ⟨J, _, u, m, -, hu, H, hH, h_series⟩ := exists_jetSeries_map_eq_thetaProd_pow_mul hδ hN hf
  let a : ℂ := P.d * P.periodFactor s
  let ν : J → InfinitePlace (P.E s) × n → ℂ_[p] := ιₚ (P.periodFactor s) • daggerForms u
  let H' : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p] := H.rescale fun _ ↦ ιₚ a
  have hν (j : J) (x : InfinitePlace (P.E s) × n) : ‖ν j x‖ ≤ 1 :=
    norm_periodFactor_mul_daggerForms_le_one (hu j) x
  have h_forms : ιₚ a • daggerForms u = (P.d : ℂ_[p]) • ν := by rw [map_mul, map_natCast, mul_smul]
  have hH' : H' ∈ P.cmCurve.multiSeriesRing ((P.d : ℂ_[p]) • ν) := by
    simpa only [h_forms] using P.cmCurve.rescale_mem_multiSeriesRing (ιₚ a) hH
  have h_scale : star (δ : ℂ) * P.d * P.jetScale s =
      a * (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) := by
    simp only [a, jetScale, starRingEnd_apply]
    ring
  have h_scaled : (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ =
      P.cmCurve.thetaProd ((P.d : ℂ_[p]) • ν) m ^ N * H' :=
    calc _ = (P.cmCurve.thetaProd (daggerForms u) m ^ N * H).rescale fun _ ↦ ιₚ a := by
          rw [h_scale, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
      _ = _ := by rw [map_mul, map_pow, CMLattice.rescale_thetaProd, h_forms]
  rw [map_jet, h_scaled, MvPolynomial.map_map]
  exact P.cmCurve.norm_jet_thetaProd_pow_mul_le_one hν m N hH' (fun x : embValRing ↦ x.property) Q

end New.Parameters

end JetIntegrality

/-!
## The normal form and the divisibility of standard data

At a non-split prime, which is automatically prime to `q₁`, the Taylor series of standard data of
level one is a product of copies of `θ` along a resolution of the identity that is integral above
the prime, times an integral series, so it has the normal form. Scaling by an integral number keeps
the normal form, and the count of the divisibility of series in normal form applies to it.
-/

section StandardDataNormalForm

open _root_.NumberField _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Parameters
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

/-- **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic
extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity
matrix), and let `p` be non-split: the character `chiK` of `ℚ(√-d)` is not `1` at `p`. Let `f` be
standard data of level one, a `p`-integral combination of the translates of the integral vacuum by
points integral above `p`, and let `c` be `p`-integral. With
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant), let `F` be the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, in the variables `z_(τ,i)` (place, coordinate). Then `F` has the normal form
(`HasNormalForm`) `F(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑_e ∑_j l e j * Γ_e ^ p ^ j)`: the series `W`
has coefficients in the valuation ring `valRingCp p` of `ℂ_[p]`, as are all `l e j`. Here `e` runs
over `partnerExponents P.d p` (`e` odd, or any `e` if `p = d`), the coupling `Γ_e` is the sum of all
`z_(τ,i) ^ p ^ e * z_(τ',i)` with `τ' = P.partner s p e τ` the place `τ` moved by the class of
`-p ^ e`, and `ϖ` has valuation `varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and
`1 / (2 p - 2)` if `p = d`. -/
theorem exists_hasNormalForm_jetSeries [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : chiK P.d p ≠ 1) {f : 𝒮 V}
    (hf : f ∈ standardData V 1) {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
        ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by
  -- A resolution writes the series as a theta product times an integral series; such series have
  -- the normal form, and scaling by a `p`-integral number keeps it.
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (P.chiK_eq_one_of_dvd Fact.out h_dvd)
  obtain ⟨ϖ, l, hϖ, -, h_normalForm_thetaProd⟩ := P.exists_hasNormalForm s hp_nonsplit
  obtain ⟨J, _, u, m, h_resolution, hu, H, hH, h_theta⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul (N := 1) one_ne_zero (by simp) hf
  have h_integral (j : J) : ∀ i : n, IsIntegralAbove p (u j i) :=
    isIntegralAbove_of_finiteImage_mem hp_not_dvd (hu j)
  have h_series : (V.jetSeries (P.areaScale / P.cmPeriod) f).map ιₚ =
      P.cmCurve.thetaProd (daggerForms u) m * H := by simpa using h_theta
  have h_scale : ‖ιₚ (c * P.periodFactor s)‖ ≤ 1 := by
    rwa [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
  have h_factor : c * P.jetScale s = c * P.periodFactor s * (P.areaScale / P.cmPeriod) := by
    rw [jetScale, mul_assoc, mul_div_assoc]
  rw [h_factor, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
  exact ⟨ϖ, _, hϖ,
    (h_normalForm_thetaProd u m h_resolution h_integral H hH).rescale ⟨_, h_scale⟩⟩

variable [Fintype n] [DecidableEq n] [PadicPlace p] {n' : Type} [Fintype n'] [DecidableEq n']
  {κ : P.Φ s → ℕ → ℕ}

/-- **Divisibility at non-split primes.** Let `f` be standard data of level one on the space of
`n' × n` matrices (`hom` of the spaces `stdSpace`, whose forms are sums of norms of coordinates).
Let `c` be `p`-integral and `F` the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, where `jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period,
`periodFactor` a normalising constant); its variable `(τ, b, a)` is the entry `(b, a)` of the matrix
`z_τ`. Let `κ τ h` be the number of columns of height `h` of a diagram at the place `τ`, let `i'` be
standard fillings of these diagrams by elements of `n'` (`WeylIndex`) and `y τ` integral matrices
with rows indexed by `n`. For a column of height `h < N = card n'`, take the minor of `z_τ y_τ` on
the rows that `i'` puts into the column and on the first `h` columns of `y_τ`; `minorProd i' y` is
the product of these minors. The derivative of `F` along it has valuation at least `D` less
`f₀ * N ^ 3 * (1 + log_p max (B, 1))`, where `f₀` is the number of infinite places and
`B = boxes κ N` the number of boxes in columns of height below `N`. Here `D = predictedDivisibility`
is `v ∑_e ∑_τ ((a_τ / p ^ e - a_τ' - a'_τ')⁺ + (l_τ / p ^ e - l_τ')⁺ - a'_τ / p ^ e)`: among the
heights below `N`, `a_τ` counts the columns of height one at `τ`, `a'_τ` the others and `l_τ` their
boxes; `τ'` is the place `-p ^ e τ`, `v = piPrimeValuation P.d p`, and `e` runs over the odd numbers
(all `e ≥ 1` if `p = d`). If `p = d`, half of `∑_τ (min (a_τ, a_τ' + a'_τ') + a'_τ + min (l_τ,
l_τ'))`, with `e = 0`, is subtracted from it. -/
theorem norm_jet_minorProd_jetSeries_le
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ} (hp_nonsplit : chiK P.d p ≠ 1)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p]))
        ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
          (c * P.jetScale s) f).map ιₚ)‖ ≤
      p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ) := by
  obtain ⟨ϖ, l, hϖ, h_form⟩ := exists_hasNormalForm_jetSeries hp_nonsplit hf hc
  exact P.norm_jet_minorProd_le_of_hasNormalForm s hp_nonsplit hϖ h_form i' y

/-- **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level
one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number.
Let `F` be the Taylor series of the theta function of `f` at `c * jetScale * z`, where
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant); its variable `(τ, b, a)` is the entry `(b, a)` of the matrix `z_τ`. The Schur matrix of
the diagrams `κ` is the matrix of the map of Weyl modules of shape `κ` that the family `z` induces,
in the bases of chosen standard fillings; `schurJet κ F i' i` is the derivative at `0` of `F` along
the polynomial at its entry `(i', i)`. Let `κ` fit the ranks.

Remove the columns of height one at the places of `erasedPlaces`, and give charges
`p ^ chargeExp τ h b` (place, height, row) such that, for each `e` in `partnerExponents P.d p` with
partner `τ' = -p ^ e τ` of `τ`, each row `b` and each height `h`: if `τ ∈ erasedPlaces`, or `h = 1`
and `τ' ∈ erasedPlaces`, then `chargeExp τ 1 b` or `chargeExp τ' h b` is nonzero
(`IsChargeExponent`). Let `N = card n'` and `B` the number of boxes of `κ` in columns of height
below `N`. Then the sum `fillingCharge chargeExp i'` of the exponents over the boxes of the filling
`i'`, plus the valuation of the derivative, is at least the predicted divisibility of the remaining
diagrams, plus the gain `gammaPrime P.d p` for each removed box among these `B`, less
`f₀ * N ^ 3 * (1 + log_p max (B, 1))`, where `f₀` is the number of infinite places. -/
theorem norm_schurJet_jetSeries_le_of_charges
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ}
    (hp_nonsplit : chiK P.d p ≠ 1) (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ)
    (h_charge : ∀ e ∈ partnerExponents P.d p,
      IsChargeExponent (P.partner s p e) erasedPlaces chargeExp)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
        (c * P.jetScale s) f) i' i)‖ ≤
      p ^ (fillingCharge chargeExp i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by
  -- Bound the Schur entry by a derivative along a product of minors, then use the normal form.
  obtain ⟨ϖ, l, hϖ, h_form⟩ := exists_hasNormalForm_jetSeries hp_nonsplit hf hc
  set F : MvPowerSeries (P.Φ s × n' × n) ℂ :=
    ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries (c * P.jetScale s) f
  obtain ⟨y, h_le_minorProd⟩ :=
    exists_norm_schurJet_le_norm_jet_minorProd hκ (F.map ιₚ) i' i
  rw [show ιₚ (schurJet κ F i' i) = schurJet κ (F.map ιₚ) i' i by
    simp [schurJet, map_jet, map_schur hκ]]
  exact h_le_minorProd.trans (P.norm_jet_minorProd_le_of_charges s hp_nonsplit hϖ h_form
    erasedPlaces chargeExp (fun e he τ h b _ _ ↦ h_charge e he τ h b) i' y)

end New.Parameters

end StandardDataNormalForm
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-- The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. -/
abbrev triangleGLCard (z : Bool) (ϑ : D.MFoldTwist) (n : ℕ) : ℕ :=
  card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResidueRing)

/-! ### Edges and identifications of spaces -/

/-! ### Transposed lifts and lifts -/

end GridDefs

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.ThetaLiftGauge
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for one theta lift and data from functions modulo an ideal

This file derives `p`-adic bounds for one theta lift between the definite spaces with index types
`n` and `n'` from bounds on jets. A function `Ψ` on `n' × n` matrices modulo a modulus `𝔪`, put at
the places dividing `𝔪` with the integral vacuum elsewhere, gives a datum. If the values of `Ψ` are
integral away from `q`, an integer multiple of this datum is a standard datum at the primes not
dividing `q`.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.Parameters.omega_mem_raises_of_schurJet_le`: a standard datum translated by `(1, x * d * y)`,
  with `d` diagonal at the places above `p` that define the gauge and `x`, `y` integral above `p`,
  raises gauges by at most `max B 0` for any bound `B` on the weighted entries of the jet matrices.
* `New.Parameters.mem_raises_of_standardData`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
* `New.Parameters.smul_vacuumDatum_mem_standardData`: if `q * N` lies in `𝔪` and the values of `Ψ`
  are integral away from `q`, an explicit integer multiple of the datum is a standard datum at every
  prime `l` prime to `q`.
* `New.Parameters.isVacuumCombination_vacuumDatum`: the datum is a combination of translates of the
  scaled vacuum by finite adelic vectors, with coefficients of controlled size.

Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`; its jet
  matrix is `schurJet κ (jetSeries _ c f)`, with derivatives scaled by `c`.
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.
* `New.Seesaw.IsAdmissibleCombination`: a finite linear combination with conditions on the support,
  the denominators and the size of the conjugates of its coefficients.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Kernels.JetConjugatesAndBounds` for related work.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/

namespace New.Parameters

open _root_.NumberField _root_.Fintype _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.New.Seesaw _root_.GRHReadable.Function _root_.Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- Let `V` be a hermitian space over the CM field `E = P.E s` with basis indexed by `n` and signs
`ε`, let `𝔪` be a modulus, that is, an ideal of `𝓞_E` prime to its conjugate, and let `N q ∈ 𝔪`.
Let `Ψ` be a function on `(𝓞_E/𝔪)ⁿ` with values in `integralAway q`, that is, integral in every
embedding into `ℂ_[l]` for `l` prime to `q`. Its lift `𝔪.liftFn Ψ` to finite adelic vectors reduces
the components at the places dividing `𝔪` modulo `𝔪` and is `0` where they are not integral. The
operator `V.schrodingerOp 𝔪.places` is the combination of Heisenberg operators at those places
which puts this function there; it is applied to the integral vacuum
`intVacuum V = vacuumScale ^ card n • V.vacElem`. Then, for a prime `l` not dividing `q`,
`N^(2f|n|)` times this datum is a standard datum for `N` at the chosen place above `l`: a
combination, with coefficients integral at that place, of translates of the integral vacuum by
vectors `y` with `N y` integral above `l`. Here `f` is the number of infinite places of `E`. -/
lemma smul_schrodingerOp_mem_standardData {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (E P s) n ε) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hNq : ((N * q : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hΨ : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hlq : ¬l ∣ q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card n) : ℕ) : ℂ) •
        V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V) ∈ standardData (p := l) V N := by
  have hl : l.Coprime q := (Fact.out : l.Prime).coprime_iff_not_dvd.2 hlq
  -- The vectors `y` for which `N y` is integral at the places that do not divide `q`.
  let A : Set (n → 𝔸f (P.E s)) := translations n q (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) N))
  -- Fourier inversion modulo `𝔪`: the datum combines translates of `intVacuum V` by vectors of `A`,
  -- with denominator the norm of `N` to the power `|n|`. No bound on the size is stated.
  have h_comb : IsAdmissibleCombination (fun y : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp y (intVacuum V))
    A q
      (absNorm (span {(N : 𝓞 (P.E s))}) ^ card n) False 0
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simpa using hNq) hΨ nofun (by simp [intVacuum])
  -- A place above `l` does not divide `q`, so these translates are standard data for `N`.
  have h_translate : ∀ y ∈ A, V.finHeisenbergOp y (intVacuum V) ∈ standardData (p := l) V N := by
    refine fun y hy ↦ Submodule.subset_span ⟨y, ?_, rfl⟩
    simpa [integralAfter] using
      fun (i : n) (w : FinPlace (P.E s)) (hw : (l : 𝓞 (P.E s)) ∈ w.asIdeal) ↦
        hy i w (IsPrime.notMem_of_isCoprime_of_mem hl.cast hw)
  rw [pow_mul, ← absNorm_span_natCast_eq_pow_numInfPlaces]
  exact h_comb.smul_mem hl h_translate

/-- Let `q N ∈ 𝔪`, let the values of `Ψ` on matrices modulo `𝔪` be integral away from `q`
(`integralAway`), and let `l` be a prime not dividing `q`. The vacuum datum of `Ψ`, scaled to be
integral and multiplied by `N^(2f|n'||n|)`, is then a standard datum for `N` at the chosen place
above `l`: an integral combination there of translates of the integral vacuum by vectors `y` with
`N y` integral above `l`. Here `f` is the number of infinite places of `P.E s`. -/
lemma smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hqN : ((q * N : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix n' n 𝔪.ResidueRing, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) : ℕ) : ℂ) •
        P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val ∈
      standardData (p := l) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N := by
  rw [vacuumScale_pow_smul_vacuumDatum]
  exact smul_schrodingerOp_mem_standardData _ (by rwa [mul_comm]) (fun x ↦ hΨ (vecToMatrix x))
    ((Fact.out : l.Prime).coprime_iff_not_dvd.1 hl)

end New.Parameters
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.DefiniteKernelSize
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational equivariance, integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. Moving these points by rational elements acts through the two-sided substitutions
`New.Rows.twoSidedSubst`. Here `p` is a number whose prime divisors in `E` are the places at which
integrality is asked. The file builds the normalising constant `New.Rows.modKernelScale` and bounds
the conjugates of a polynomial `Q` homogeneous of degree `d` on polydiscs.

## Main definitions and results

* `New.Rows.modKernelStdSpace_embFin_mul`: moving the points by rational elements substitutes the
  variables of `Q` (`New.Rows.twoSidedSubst`) and multiplies by determinants.
* `New.Rows.IsModKernelScale`, `New.Rows.exists_ne_zero_isModKernelScale`: after one
  normalising constant, kernels with `p`-integral input are `p`-integral and, under bounds on the
  sizes of the input, their conjugates are bounded.

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
* `New.Rows.twoSidedSubst`: the substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the
  entries of `N × L` matrices `x_τ`.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.New.Parameters _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom _root_.NeZero
open _root_.NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

omit [WeilData E]

/-- Let `L`, `N` have at most `D.gap = 2 * D.r ^ 8` elements and let `d ≤ D.M`. Let the automorphic
characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite places and residue
characters `ψ`, `ψ'` (`HasWeight`), and let `𝔪` contain `D.M ^ 2`. Let all conjugates of the values
of `Ψ` have norm at most the integer `A`, and let `Q` be homogeneous of degree `d` with
`‖σ (Q z)‖ ≤ B` whenever all `‖σ (z i)‖ ≤ D.M ^ 4`. Then the `σ`-conjugate of
`modKernelScale L N D d` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      exp D.x₁ * A * B := by
  -- The normalised kernel is `(D.M ^ 2) ^ denomExp` times the jet along `Q` of the Taylor series
  -- of `ω f₀`, where `f₀` is a combination of translates of the vacuum with small coefficients. The
  -- conjugates of the jet are bounded by `norm_jet_le_of_isVacuumCombination`, and `exp D.x₁`
  -- absorbs the constants.
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f₀ : 𝒮 V := P.vacuumScale D.towerExp ^ card (N × L) • (vacuumDatum _ _ 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  let J : ℂ := jet ℂ Q (V.jetSeries (D.M ^ 2 * P.d * P.jetScale D.towerExp) (ω f₀))
  have jet_eq : modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      (D.M ^ 2) ^ denomExp * J := by
    simp only [J, V, ω, f₀, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScale, denomExp, mul_assoc]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  -- The coefficients of `f₀` have total size at most `card (N × L → 𝔪.ResidueRing) * A`; the free
  -- exponent is taken to be `0`, and `ha`, `hb` enter as instance arguments.
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_jet : ‖σ J‖ ≤ card (N × L → 𝔪.ResidueRing) * A * exp e * B := by
    simpa only [jetSizeBound, add_zero] using P.norm_jet_le_of_isVacuumCombination
      (isVacuumCombination_vacuumDatum A hA) g h hB₀ le_rfl
      (hasConjugateGrowth_of_isHomogeneous hd hQ σ hB)
  calc _ = (D.M ^ 2) ^ denomExp * ‖σ J‖ := by simp [jet_eq]
    _ ≤ (D.M ^ 2) ^ denomExp * (card (N × L → 𝔪.ResidueRing) * A * exp e * B) := by gcongr
    _ = (D.M ^ 2) ^ denomExp * card (N × L → 𝔪.ResidueRing) * exp e * A * B := by ring
    _ ≤ exp D.x₁ * A * B := by grw [M_pow_mul_card_mul_exp_le hL hN hd h𝔪]

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Three exchanges: the carrier, the third exchange and its left side as a theta series

The exchange identity (`New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`) is applied three
times, until only a number is left of the twist. The first two exchanges evaluate a class sum of
twisted square kernels on the space S of signature (2m, m) as a multiple of the carrier φ° =
`New.Rows.carrierForm`, the theta lift of the constant function 1 from the definite group U(0, m) to
U(S). The third exchange equates a multiple of a double class sum of kernels with 𝖥_i =
`New.Data.choiceFn j i`, the function on U(W_j) given by the integral of the carrier against a theta
kernel. The modulus of the product of the three constants is given by the product Γ_j of Hecke
values at three pairs (ν, z) of a character and an integer.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exchangePair`: three pairs for each `1 ≤ j ≤ m`, indexed by `none` and the two signs.
* `New.Data.heckeValueProd`: the product `Γ_j` of the values `Exchange.lValueProd` at the inverses
  of the characters of these pairs, twisted by a tame character or its inverse. It is not divided by
  its value at the trivial twist.
* `New.Rows.exists_mul_stdClassSum_eq_carrierForm`, from the first two exchanges: for even `m` and a
  character c of weight 0 that is tame for (𝔪, χ), the carrier is a constant γ of known size times a
  class sum of `New.Rows.carrierCoeff` times a theta kernel twisted by χ∘det.
* `New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`: for even `m`, if there is a tame
  character of weight 0, the carrier lies in `New.Rows.rapidOfLevel` for every level. So it has full
  level and is rapidly decreasing. It is also holomorphic.
* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Data

open _root_.GRHReadable.New.WeilData

variable {P : Parameters} (D : Data P)

/-- The weight `w j v = D.liftWeight j v` of the character of the `j`-th lift at an infinite
place `v` is at least `k + t + 1`, with `k` the rank of the source and `t = 5 r`. This holds for
every natural number `j`. -/
lemma k_add_t_add_one_le_liftWeight (j : ℕ) (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by
  grind [D.liftWeight_eq, D.k_add_t_add_one_le_halfGap]

variable {D} (j : D.LiftIndex)

lemma chiMLocal_zpow_eq_one_of_not_isChosen (n : ℤ) (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) :
    (D.chiMLocal ^ n) w = 1 := by
  rw [Pi.pow_apply, D.chiMLocal_eq_one_of_not_isChosen hw, one_zpow]

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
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

instance instNormedAddCommGroupSecondFactorFormValues : NormedAddCommGroup (SecondFactorFormValues j) :=
  Matrix.toNormedAddCommGroup _ weylGramOver_posDef

instance instInnerProductSpaceComplexSecondFactorFormValues : InnerProductSpace ℂ (SecondFactorFormValues j) := .ofCore (F := _ → ℂ) _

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
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.JetExponent
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumns` and `lowBoxes`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.Data.divisibilityBound`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
* `New.Data.le_divisibilityBound`: the lower bound for the divisibility bound by the gain at `p`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
-/

noncomputable section

namespace New.Data

section DivisibilityBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P}

variable {p : ℕ} [q : Fact p.Prime]

variable {j : ℕ}

/-- Let `p` be a prime and `j < m`, the number of lifts. The diagram at an infinite place `τ` of `E`
has `D.columnCount τ h` columns of height `h`. Let `B` be the number of boxes of these diagrams, at
all places, in the columns of height below the rank `n_{j+1} = D.n (j + 1)`. Then
`1 + log_p (max B 1)` is at most `(log b) ^ 2`, where `b` is the largest scale of the data and
`log b = D.logB`. -/
lemma one_add_logb_boxes_le (hj : j < D.m) :
    1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) ≤ D.logB ^ 2 := by
  have h_low (σ : D.Φ) : (D.lowBoxes j σ : ℝ) ≤ D.M :=
    (lowBoxes_le hj σ).trans D.le_of_hasLogBound
  have h_boxes : ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) ≤ D.f * D.a + D.f * D.M +
    1 := by
    grw [max_le_add_of_nonneg (Nat.zero_le _) zero_le_one, cast_add_one,
      boxes_eq_aPlaces_add_low hj,
      h_low, card_le_univ]
    simp [f, Core.numInfPlaces]
  have h_log : 1 / 2 ≤ Real.log p := by
    grw [← q.out.two_le]
    linarith [Real.log_two_gt_d9]
  calc _ ≤ 1 + Real.log (D.f * D.a + D.f * D.M + 1) / (1 / 2) := by
        grw [logb, ← h_log, h_boxes]
    _ ≤ D.logB ^ 2 := D.le_of_hasLogBound

/-- **Only collisions lose.** Let the prime `p` be below the cut-off `x₁` and non-split in
`K = ℚ(√-d)`, let `j < m`, the number of lifts, and let `S` be any set of infinite places of `E`.
The bound `divisibilityBound p j S` is the predicted divisibility at `p` of the diagrams
`D.columnCount`, read below height `n_{j+1}` and with the columns of height one at `S` removed, plus
`γ_p` for each removed box, less a logarithmic term. It is at least
`gain p / m = ∑_τ s_p(a, τ) + k ∑_σ s_p(w(σ), σ)` (with `τ` an a-place, that is, of class `1` modulo
`q₀`, `σ` any place, `s_p = localPrimeSum p` and `w = D.weight`), less `collisionSum p S`, the sum
of `a / p ^ e` over the pairs `(τ, e)` with `e ∈ I_p` and both `τ` and `(-p ^ e) τ` a-places outside
`S`, plus `v(π_p) a / x₁` for each a-place in `S`, less `f a (log b)² / (m p)`. Here
`v(π_p) = piPrimeValuation P.d p`, `a = x b` is the length of a long row, `log b = D.logB`, and `f`
is the number of infinite places of `E`. -/
lemma le_divisibilityBound (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
      D.divisibilityBound p j S := by
  classical
  -- Put `u = a / (p m)`. Apart from collisions the losses at one place add up to at most `5 u`.
  -- The sizes of the rank and of `p`, as instances for `D.le_of_hasLogBound`.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  set γ : ℝ := gammaPrime P.d p
  set v : ℝ := piPrimeValuation P.d p
  have hv_pos : 0 < v := piPrimeValuation_pos P.d p
  have hv_le : v ≤ 1 := piPrimeValuation_le_one P.d p
  have h_err : v * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
    grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
      Nat.ceil_lt_add_one (HasLogBound.pos D).le]
    exact D.le_of_hasLogBound
  have h_place (τ : D.Φ) :
      (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
          D.k * D.localPrimeSum p (D.weight τ) τ +
          v * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
        v * ∑' e, partnerTerm p j S τ e + γ * (if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + 2 * u := by
    -- A collision costs at most `v ≤ 1` times its term.
    linarith [localPrimeSum_add_le_mul_tsum_partnerTerm_add hj hp S τ,
      gammaPrime_mul_lowColumns_le (p := p) hj τ,
      mul_le_of_le_one_left (tsum_nonneg fun e ↦ by positivity :
        0 ≤ ∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) hv_le]
  have h_sum : ∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p +
        v * #(D.aPlaces ∩ S) * (D.a / D.x₁) ≤
      v * ∑ τ, ∑' e, partnerTerm p j S τ e + γ * (#(D.aPlaces ∩ S) * D.a) + D.collisionSum p S +
        D.f * (2 * u) := by
    simpa [sum_add_distrib, ← mul_sum, localPrimeSumTotal, collisionSum, mul_assoc, mul_left_comm,
      f,
      Core.numInfPlaces, -mem_inter] using
      sum_le_sum (s := univ) fun τ _ ↦ h_place τ
  have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
    u := by
    grw [one_add_logb_boxes_le hj]
    exact D.le_of_hasLogBound
  have h_losses : D.f * (5 * u) ≤ D.f * D.logB ^ 2 * (D.a / p) / D.m := by
    grw [mul_div_assoc, mul_assoc, ← hu, (D.le_of_hasLogBound : 5 ≤ D.logB ^ 2)]
  rw [divisibilityBound, boxes_sub_boxes_eraseHeightOne hj, gain,
    mul_div_cancel_left₀ _ (HasLogBound.pos D).ne', mul_assoc (D.f : ℝ) (_ ^ 3)]
  have h_predicted : v * ∑ τ, ∑' e, partnerTerm p j S τ e - D.f * (2 * u) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) :=
    sub_le_predictedDivisibility (p := p) hj S
  linarith [mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))]

end DivisibilityBound

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.MarkedPrimes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

noncomputable section

namespace New.Data

/-! ## Induced primes and marked sets -/

section MarkedDefs

open _root_.GRHReadable.Finset _root_.Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- The numbers `A_𝔩` for `𝔩 ∈ Λ` add up to `a` times the number of a-places whose induced prime
lies in `Λ`. -/
lemma sum_heckeScalingExponent : ∑ l ∈ Λ,
  heckeScalingExponent l = D.a * #(D.aPlaces ∩ placesInducing Λ) := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  -- The `convert` only matches the decidability instances of the two filters.
  convert congrArg (D.a * ·) (sum_card_fiberwise_eq_card_filter D.aPlaces Λ inducedPlace) using 4

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

variable (D) [PadicPlace p]

/-! ### Induced primes and the existence of a marked set -/

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-! ### Properties of marked sets -/

/-- If `Λ` is a marked set above `p`, multiplying a place by the place named by `-p` conjugates the
induced prime, because `p` is inert in `K`. -/
lemma IsMarked.inducedPlace_placeOfInt_neg_mul (h : D.IsMarked Λ) (σ : D.Φ) :
    inducedPlace (D.placeOfInt (-p) * σ) = star (inducedPlace σ) := by
  simpa using D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one odd_one σ

/-- For a marked set `Λ` and odd `e`, multiplication by the place named by `-p ^ e` carries the
places whose induced prime lies in `Λ` onto the places whose conjugate induced prime lies in `Λ`. -/
lemma IsMarked.neg_pow_mul_mem_placesInducingConj_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    D.placeOfInt (-p ^ e) * σ ∈ placesInducingConj Λ ↔ σ ∈ placesInducing Λ := by
  simp [D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one he]

open scoped _root_.Classical in
/-- Let `l` be a prime of a set `Λ` that is marked: it is disjoint from its conjugate, its primes
are induced by a-places, and `p < x₁` is exceptional. For any function `G`, the sum of
`G (D.liftWeight j τ)` over the places `τ` that induce `l` equals the sum over the places that
induce the conjugate of `l`. Here `D.liftWeight j τ = D.weight τ + (j + 1/2) D.gap` is the weight at
`τ` of the character of the `j`-th lift in the chain. -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  -- Multiplication by the place named by `-p` carries the places inducing `l` onto those inducing
  -- its conjugate.
  refine sum_equiv (.mulLeft (D.placeOfInt (-p)))
    (fun τ ↦ by simp [h.inducedPlace_placeOfInt_neg_mul]) fun τ hτ ↦ ?_
  have h_mem : inducedPlace τ ∈ Λ := by rwa [(mem_filter.1 hτ).2]
  -- Both `τ` and `-p τ` have the weight `a / x₁`.
  have h_weight : (D.weight τ : ℝ) = D.weight (D.placeOfInt (-p) * τ) := by
    simp [h.cast_weight_eq, h.inducedPlace_placeOfInt_neg_mul, h_mem]
  simp [liftWeight_eq, Nat.cast_injective h_weight]

open scoped _root_.Classical in
/-- Let the set `Λ` of primes of `E` be marked: it is disjoint from its conjugate, its primes are
induced by a-places, and `p < x₁` is exceptional. Let `w_j(τ) = D.liftWeight j τ` be the weight at
`τ` of the character of the `j`-th lift. For any function `G` of a weight and a prime, the sum of
`G (w_j(τ), 𝔩)` over the places `τ` whose induced prime `𝔩` lies in `Λ` (`placesInducing Λ`) equals
the sum of `G (w_j(τ), 𝔩̄)` over the places `τ` for which the conjugate `𝔩̄` of the induced prime
lies in `Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ ∈ placesInducing Λ, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ ∈ placesInducingConj Λ, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  -- Group each sum by the prime of `Λ` that occurs, and use the balance at that prime.
  have h_group (f : D.Φ → FinPlace D.E) :
      ∑ τ : D.Φ with f τ ∈ Λ, G (D.liftWeight j τ) (f τ) =
        ∑ l ∈ Λ, ∑ τ : D.Φ with f τ = l, G (D.liftWeight j τ) l := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [h_group, h_group fun τ ↦ star (inducedPlace τ)]
  refine sum_congr rfl fun l hl ↦ ?_
  simp [h.sum_inducedPlace_eq_sum_star hl j fun c ↦ G c l,
    star_eq_iff_star_eq (r := inducedPlace _), eq_comm (a := star l)]

open scoped _root_.Classical in
/-- The balance `IsMarked.sum_placesInducing_eq_sum_placesInducingConj` as one sum over all infinite
places `τ`: with `𝔩 = inducedPlace τ`, add `G (D.liftWeight j τ) 𝔩` if `𝔩 ∈ Λ` and subtract
`G (D.liftWeight j τ) (star 𝔩)` if `star 𝔩 ∈ Λ`. The total is zero. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj j G]

/-! ### Collisions and full marks -/

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

section LowColumns

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- Let `j < m`, the number of lifts, and let the set `Λ` of primes of `E` be marked: it is disjoint
from its conjugate, its primes are induced by a-places, and `p < x₁` is exceptional. Let `L` be the
number of low columns, those of height below the rank `n_{j+1}` and other than `1`, in the diagrams
`D.columnCount` at the places that induce a prime of `Λ`. Let `r = ceilLogLifts p` be least with
`m ≤ p ^ r`, and `ν_p = transferExponent p = r f (n_m + r)`, where `f` is the number of infinite
places and `n_i = D.n i`. Then `#Λ ν_p + r L` is at most `loss p / m`, plus `a / x₁` for each
a-place inducing a prime of `Λ`. Here `a = x b` is the product of two scales of the data, and
`loss p` is `f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.card_mul_transferExponent_add_sum_lowColumns_le (hj : j < D.m) [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ ≤
      D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
  -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp : 0 < p := q.1.pos
  have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
      D.ceilLogLifts p * (D.lowColumns j σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
        0 := by
    obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
    -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
    grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
    obtain hpm | hmp := le_total p D.m
    · grw [hpm]
      split <;> simpa using D.le_of_hasLogBound
    · -- Here `ceilLogLifts p = 1`, so the odd number `o₀ p ≤ ceilLogLifts p` is `1`: the orbit of
      -- the a-place that induces `inducedPlace σ` under `-p` consists of a-places, and `σ` lies on
      -- it.
      have h_one : D.ceilLogLifts p = 1 := clog_eq_one D.nat_le_of_hasLogBound hmp
      have h_aPlace : σ ∈ D.aPlaces := by
        grind [inducedPlace_eq_or_star_iff, hΛ.induced_by_aPlace, aPlaces, one_pow, o₀,
          orderOf_eq_one_iff]
      grw [h_one, ite_eq_left h_aPlace, add_comm]
      simpa using D.le_of_hasLogBound
  grw [cast_sum, mul_sum, sum_le_sum h_place, ← le_loss, hΛ.card_le, transferExponent]
  -- What remains once the sums over the a-places cancel holds by orders of magnitude.
  suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * D.logB ^ 2 / D.m by
    simpa [inter_comm, ← add_assoc, sum_add_distrib, field]
  exact D.le_of_hasLogBound

end LowColumns

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainValuation
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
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

namespace New.Data

/-!
## Standard data at p and the chain value as a sum over classes

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Space

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- Let S be a set of finite places, and let x_j be integral at the places of `Set.conjClosure S`,
those in S and their conjugates. Then the datum of x at j, the integral vacuum of the space
Hom(X_j, X_{j+1}) (`homX j`) translated by x_j, is fixed by `projOn (homX j) S`. This operator is
the mean, over integral vectors y, of the Heisenberg translations by the part of y at S and the
conjugate places. -/
lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S : Set (FinPlace (P.E D.towerExp))}
    (h_int : x j ∈ integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn (homX j) S (D.translateDatum x j).val = (D.translateDatum x j).val := by
  simp_all [translateDatum, projOn_finHeisenbergOp, intVacuum, mem_integralBox, idem_mul_mem_Ô,
    integralAfter]

variable {D} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`; only the support condition is used: each tuple
`x` in the support of `Ψ` is integral, up to the factor `star D.piM`, at the places prime to
`ϑ.normQ * N`. For a prime `p ≠ N` coprime to `ϑ.normQ`, the datum of `x` at `j` lies in
`New.Parameters.standardData` (the span of the translates of the integral vacuum by points that `δ`
makes integral above `p`) for `δ = D.piMBar`, and for every `δ` if `p` does not divide
`D.M = p₀ p₁`. -/
lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers P.K}
    (hδ : δ = D.piMBar ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  -- The datum is the translate of the vacuum by `x j`, which `δ` has to make integral above `p`.
  suffices h_int : x j ∈ Parameters.integralAfter δ fun w ↦ ↑p ∈ w.asIdeal from
    Submodule.subset_span ⟨x j, h_int, rfl⟩
  refine D.mem_integralAfter_of_mem_admissibleTranslations (h_weak.support_subset x hx) fun w hw ↦
    ⟨?_, ?_⟩
  · -- `w` lies above `p`, which is prime to `ϑ.normQ` and to `N`
    rw [Nat.cast_mul, w.2.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨w.2.notMem_of_isCoprime_of_mem hQ.cast hw,
      (D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp hw).1⟩
  -- as `M = piM * star piM`, a chosen `star w` above `p` forces `p ∣ M`
  refine hδ.imp_right fun h ↦ ?_
  simp_all [← piM_mul_star, IsChosen, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem]

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`New.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

end New.Data

/-! ## Gauge and norm bounds for the restriction of forms -/

/-! ## Values of source forms -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainDatumExpansion
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`); this serves for sums of norms and for the
primes `p ≠ N`. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`); this serves for `p = N`.

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `D.gluedDoubleLiftDatum v i`: the gluing, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `plainTensor Ψ`, `gluedTensor Ψ`: the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ`, `IsWeakChainDatum ϑ Ψ`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

variable {D} in
/-- The tuple of translations `z` attached to the classes `y`: in the `i`-th double lift, `z (2 i)`
has last column `-y i / N` and the last row of `z (2 i + 1)` is its conjugate; all other entries
are `0`. -/
noncomputable def gluingTuple (y : D.GluingClasses) : D.Translations :=
  ∑ i : Fin (D.ϱ + 1), (Pi.single (2 * (i : ℕ)) (poleColumn (D.InitIndex (2 * i)) (y i)) +
    Pi.single (2 * (i : ℕ) + 1) (poleRow (D.InitIndex (2 * i + 1 + 1)) (y i)))

variable {D} in
lemma gluingTuple_two_mul (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i) = poleColumn (D.InitIndex (2 * i)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    simp [show (i : ℕ) ≠ i' by lia, show 2 * (i : ℕ) ≠ 2 * i' + 1 by lia]

variable {D} in
lemma gluingTuple_two_mul_add_one (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i + 1) = poleRow (D.InitIndex (2 * i + 1 + 1)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    simp [show (i : ℕ) ≠ i' by lia, show 2 * (i : ℕ) + 1 ≠ 2 * i' by lia]

variable {D} in
/-- For each class `y` in `D.GluingClasses`, the tuple of translations `gluingTuple y` lies in
`D.supportedTranslations D.N`: it vanishes at all places prime to `N`. -/
lemma gluingTuple_mem_supportedTranslations (y : D.GluingClasses) :
    gluingTuple y ∈ D.supportedTranslations D.N := by
  intro j k w hw
  obtain ⟨hw_notMem, hw_star⟩ : w ∉ D.piNPlaces ∧ star w ∉ D.piNPlaces := by
    simpa [D.isSplitLevel_piNPlaces.natCast_mem_iff] using hw
  have h_single (l : ℕ) (z : D.X (l + 1) × D.X l → 𝔸f D.E)
      (hz : ∀ k' : D.X (l + 1) × D.X l, z k' w = 0) :
      (Pi.single l z : D.Translations) j k w = 0 := by
    obtain rfl | h_ne := eq_or_ne j l <;> simp [*]
  refine Finset.sum_induction _ (fun z : D.Translations ↦ z j k w = 0)
    (by simp +contextual) (by simp) fun i _ ↦ ?_
  simp [h_single _ _ fun k' ↦ poleColumn_apply_eq_zero (y i) k' w hw_notMem,
    h_single _ _ fun k' ↦ poleRow_apply_eq_zero (y i) k' w hw_star]

open scoped _root_.Classical in
/-- A class of the gluing assigns a residue modulo `N` to each double lift `i`, basis index of
`X_{2i+1}` and place `w ∣ π`. There are at most `N ^ (f m n_m / 2)` of them. -/
lemma card_gluingClasses_le : Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) := by
  -- There are `m / 2 = ϱ + 1` double lifts, each with at most `N ^ (f n_m)` classes.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exponent : D.f * D.m * D.n D.m = D.f * D.n D.m * (D.ϱ + 1) * 2 := by
    linear_combination (D.f * D.n D.m) * hm
  have h_pair (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N) ≤ D.N ^ (D.f * D.n D.m) :=
    calc _ = D.N ^ (D.f * D.n (2 * i + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, card_piNPlaces,
            card_X, pow_mul]
      _ ≤ D.N ^ (D.f * D.n D.m) :=
        Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul_left _ (D.n_mono (by lia)))
  calc Fintype.card D.GluingClasses
    _ = ∏ i : Fin (D.ϱ + 1), Fintype.card (D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N) :=
      Fintype.card_pi
    _ ≤ (D.N ^ (D.f * D.n D.m)) ^ (D.ϱ + 1) := by
      simpa using Finset.prod_le_pow_card .univ _ _ fun i _ ↦ h_pair i
    _ = D.N ^ (D.f * D.m * D.n D.m / 2) := by
      rw [h_exponent, Nat.mul_div_cancel _ two_pos, ← pow_mul]

open scoped _root_.Classical in
/-- If the translations `t` vanish at the places above `N`, the glued tensor `D.gluedVacuum t` is
the sum, over the classes `y` of the gluing, of `D.ungluedVacuum (t + gluingTuple y)`: the tensors,
not glued, of the translates of the integral vacuum by `t + gluingTuple y`. -/
lemma gluedVacuum_eq_sum_translates {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0) :
    D.gluedVacuum t = ∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y) := by
  have h_datum (x : D.Translations) (j : ℕ) :
      D.translateDatum x j = (D.homX j).heisenbergFinPart (x j) (D.translateDatum 0 j) :=
    Subtype.ext (by simp [translateDatum, finHeisenbergOp_finHeisenbergOp])
  -- Expand each double lift, then the tensor product of the sums.
  unfold gluedVacuum ungluedVacuum
  rw [pure_congr fun i _ ↦ D.gluedDoubleLiftDatum_translateDatum ht i]
  refine pure_sum _ _ fun y i ↦ ?_
  rw [h_datum, h_datum _ (2 * i + 1), add_comm t, Pi.add_apply, Pi.add_apply, gluingTuple_two_mul,
    gluingTuple_two_mul_add_one]

open scoped _root_.Classical in
variable {D} in
/-- A class `y` of the gluing gives a residue modulo `N` for each double lift, middle basis index
and place `w ∣ π`, and `gluingTuple y` puts `-y / N` in the corresponding last columns and its
conjugate in the last rows. `D.ungluedVacuum t` is the tensor product over `j` of the translates of
the integral vacuum by `t j`.

Let the tuple `t` be admissible for `q`: each `t j`, times the conjugate of `D.piM`, is integral at
the places prime to `q`. Then the sum of `D.ungluedVacuum (t + gluingTuple y)` over all classes `y`
equals `∑ x, r x • D.ungluedVacuum x` with `r` supported on tuples admissible for `q N`. The values
of `r` are integral away from `q` with denominator `1`, and all conjugates of `r` have `ℓ¹`-norm at
most `N ^ (f m n_m)`. The norm bound is only asked when `boundRequired` holds. -/
lemma isAdmissibleCombination_sum_ungluedVacuum {q : ℕ} {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (boundRequired : Prop) :
    IsAdmissibleCombination D.ungluedVacuum (D.admissibleTranslations (q * D.N)) q 1 boundRequired
      (D.N ^ (D.f * D.m * D.n D.m))
      (∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y)) := by
  -- The coefficients are `1`, so the sum of norms is the number of classes.
  have h_card : (Fintype.card D.GluingClasses : ℝ) ≤ D.N ^ (D.f * D.m * D.n D.m) :=
    mod_cast D.card_gluingClasses_le.trans
      (Nat.pow_le_pow_right NeZero.one_le (Nat.div_le_self _ 2))
  have h_classes : IsAdmissibleCombination
      (fun y : D.GluingClasses ↦ D.ungluedVacuum (t + gluingTuple y))
      .univ q 1 boundRequired (D.N ^ (D.f * D.m * D.n D.m))
      (∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y)) := by
    simpa using IsAdmissibleCombination.of_sum (c := 1) (d := 1)
      (v := fun y : D.GluingClasses ↦ D.ungluedVacuum (t + gluingTuple y)) (s := .univ)
      (by simp) fun _ _ ↦ by simpa using h_card
  exact h_classes.bind 1 1 (fun y _ ↦ .single (t + gluingTuple y)
    (add_mem_admissibleTranslations_mul_N ht (gluingTuple_mem_supportedTranslations y)))
    (by simp) (by simp)

variable {D}

open scoped _root_.Classical in
/-- **Expanding the gluing.** Fix admissible data `D`: a CM field `E` with `f` infinite places, a
chain of `m` theta lifts `X_0 → ⋯ → X_m` with `X_j` of rank `n_j`, and a prime level `N = π π̄`. A
twist `ϑ` is a character of `U(1)(𝔸)` of weight `0` with tame part non-trivial exactly at a finite
set of places of norm prime to `N`. A tuple of translations (`D.Translations`) is a finite adelic
matrix for each lift. A chain datum `Ψ` for `ϑ` is a finitely supported coefficient function on such
tuples, with bounded support and size, whose glued tensor `gluedTensor Ψ` (its tensor, glued in each
double lift) is invariant.

Then `gluedTensor Ψ` is the double sum, over `x` and over the classes `y` in `D.GluingClasses` (a
residue modulo `N` for each double lift, middle basis index and place above `π`), of `Ψ x` times
`D.ungluedVacuum (x + gluingTuple y)`, the tensor product over the lifts of the integral vacuum (a
fixed scalar multiple of the vacuum vector of `Hom(X_j, X_{j+1})`) translated by
`x + gluingTuple y`. There are at most `N ^ (f m n_m / 2)` classes `y`, and the tuples
`gluingTuple y` vanish at the places not above `N`. -/
lemma IsChainDatum.gluedTensor_eq_sum_translates {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    (gluedTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦
      c • ∑ y : D.GluingClasses, D.ungluedVacuum (x + gluingTuple y)) ∧
    Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) ∧
    ∀ y : D.GluingClasses, gluingTuple y ∈ D.supportedTranslations D.N := by
  refine ⟨Finsupp.sum_congr fun x hx ↦ ?_, D.card_gluingClasses_le,
    gluingTuple_mem_supportedTranslations⟩
  -- `x` vanishes at the places prime to `D.M * ϑ.normQ`, hence above `N`.
  have hx_zero : x ∈ D.supportedTranslations (D.M * ϑ.normQ) :=
    Set.inter_subset_right (hΨ.support_subset x hx)
  rw [D.gluedVacuum_eq_sum_translates fun j k w hw ↦
    hx_zero j k w (ϑ.M_mul_normQ_notMem_of_N_mem hw)]

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises`: the bound for one lift evaluated at a neighbor.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul`: at a prime of `Λ` of norm
  `q = z ^ 2`, with t = `D.t`, the operator `z ^ ((t + 1) i) * q ^ i.choose 2 • T_i` passes through
  one lift as an integral combination of the Hecke operators `T_{i'}` with i' ≤ i.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul`: so for i ≤ 𝔯 the same holds
  with the factor `p ^ (f 𝔯 t)`, where f = `D.f`.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul`: the iteration of this over
  the lifts of the chain.
* `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator`: the operators
  `New.Data.IsMarked.scaledHeckeOperator` are moved onto the data of the lifts, with a bound on the
  changed data that involves `New.Data.liftLoss`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

/-! ## One lift, evaluated at a neighbor -/

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open _root_.Fact _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Polynomial _root_.Real.Polynomial _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Kernel

/-- The loss of the lift from `X_j` to `X_{j+1}` evaluated at a neighbor: `𝔯 = D.ceilLogLifts p` for
each low column (height below `n_{j+1}` and different from one) at a place of `placesInducing Λ`,
less the divisibility bound for the set `placesInducing Λ`. -/
noncomputable def liftLoss (Λ : Finset (FinPlace D.E)) (j : ℕ) : ℝ :=
  D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
    D.lowColumns j σ - D.divisibilityBound p j (placesInducing Λ)

open scoped _root_.Classical in
/-- The exponent of `p` by which a box with index `b` at `τ` is divided when the lift is evaluated
at the neighbor given by `J`: it is `1` on the marked indices at the places inducing a prime of `Λ`,
`-1` on those at the places inducing its conjugate, and `0` elsewhere. -/
noncomputable def neighborExponent {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (b : n') : ℤ :=
  (if τ ∈ placesInducing Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0) -
    if τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped _root_.Classical in
/-- The charge of a box with index `b` in a column of height `h` at `τ`. It is `1` at a place
inducing a prime of `Λ` if `h = 1` and `b` is not marked, and at a place inducing the conjugate of a
prime of `Λ`, for any `h`, if `b` is marked; otherwise it is `0`. -/
noncomputable def neighborCharge {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (h : ℕ) (b : n') : ℕ :=
  if τ ∈ placesInducing Λ ∧ h = 1 ∧ b ∉ markedIndices Λ J τ ∨
      τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped _root_.Classical in
/-- Let `T` be a filling by indices in `X_{j+1}` of the Young diagrams with `D.columnCount τ h`
columns of height `h` at each infinite place `τ` of `E`; `(T τ).1 h c b` is the index in box `b` of
column `c` of height `h`. Let `I` be a set of at most `r` indices. Count the boxes at `τ` whose
index lies in `I`, and those in columns of height one whose index does not. There are at most
`D.a + r * D.lowColumns j τ` of them if `τ ∈ D.aPlaces` (the places with `D.a` columns of height
one), and `r * D.lowColumns j τ` elsewhere. -/
lemma sum_card_boxes_le {j r : ℕ} (T : WeylIndex (D.X (j + 1)) D.columnCount) (τ : D.Φ)
    {I : Finset (D.X (j + 1))} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ := by
  have h_height (h : Fin (Fintype.card (D.X (j + 1)))) : ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if h.1 = 1 then D.columnCount τ h else 0) +
        r * if h.1 = 1 then 0 else D.columnCount τ h := by
    have h_col (c : Fin (D.columnCount τ h)) : #{b : Fin h | (T τ).1 h c b ∈ I} ≤ r :=
      (card_le_card_of_injOn _ (by simp [Set.MapsTo]) (tableau_col_injective T τ h c).injOn).trans
        hI
    split_ifs with h_one
    · simp [h_one, card_filter_add_card_filter_not]
    · simpa [h_one, mul_comm] using sum_le_card_nsmul univ _ _ fun c _ ↦ h_col c
  have h_one_lt : 1 < D.n (j + 1) := by grind [n]
  have h_top : (if τ ∈ D.aPlaces then D.a else 0) =
      ∑ h ∈ range (D.n (j + 1)), if h = 1 then D.columnCount τ h else 0 := by
    simp [columnCount, h_one_lt]
  grw [sum_le_sum fun h _ ↦ h_height h]
  simp only [h_top, lowColumns, mul_sum, ← card_X, sum_range, sum_add_distrib, le_refl]

/-- Let `J l` be a set of indices for each prime `l`, and let `τ' = -p ^ e τ` be the partner of the
infinite place `τ` for an exponent `e` in `partnerExponents P.d p`. Suppose that the prime induced
by `τ` lies in `Λ`, or that `h = 1` and the prime induced by `τ'` lies in `Λ`. Then the index `b` is
charged in a column of height one at `τ` or in a column of height `h` at `τ'`. -/
lemma IsMarked.neighborCharge_ne_zero_or_partner (hΛ : D.IsMarked Λ) {ι : Type}
    (J : FinPlace D.E → Finset ι) (e : ℕ) (he : e ∈ partnerExponents P.d p) (τ : D.Φ) (h : ℕ)
    (b : ι)
    (h_inducing : τ ∈ placesInducing Λ ∨ h = 1 ∧ P.partner D.towerExp p e τ ∈ placesInducing Λ) :
    neighborCharge Λ J τ 1 b ≠ 0 ∨ neighborCharge Λ J (P.partner D.towerExp p e τ) h b ≠ 0 := by
  have h_inert : chiK P.d p = -1 := hΛ.isExceptional.1
  have h_odd : Odd e := by rwa [partnerExponents_of_inert h_inert] at he
  have h_conj : inducedPlace (P.partner D.towerExp p e τ) = star (inducedPlace τ) :=
    D.inducedPlace_neg_pow_mul_of_odd h_inert h_odd τ
  have h_same (hτ : τ ∈ placesInducing Λ ∨ τ ∈ placesInducingConj Λ) :
      markedIndices Λ J (P.partner D.towerExp p e τ) = markedIndices Λ J τ := by
    simp only [mem_filter, mem_univ, true_and] at hτ
    grind [markedIndices, hΛ.star_notMem, star_star]
  have h_unmarked {σ : D.Φ} (hσ : σ ∈ placesInducing Λ) (hb : b ∉ markedIndices Λ J σ) :
      neighborCharge Λ J σ 1 b ≠ 0 :=
    (ite_eq_left (.inl ⟨hσ, rfl, hb⟩)).trans_ne one_ne_zero
  have h_marked {σ : D.Φ} (hσ : σ ∈ placesInducingConj Λ) (hb : b ∈ markedIndices Λ J σ) (h' : ℕ) :
      neighborCharge Λ J σ h' b ≠ 0 :=
    (ite_eq_left (.inr ⟨hσ, hb⟩)).trans_ne one_ne_zero
  -- The other place induces the conjugate prime and has the same marked indices. An index that is
  -- not marked is charged at the place inducing a prime of `Λ`, a marked one at the place inducing
  -- its conjugate.
  obtain hτ | ⟨rfl, h_partner⟩ := h_inducing
  · have h_partner : P.partner D.towerExp p e τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducingConj_iff h_odd τ).2 hτ
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inr (h_marked h_partner (by rwa [h_same (.inl hτ)]) h)
    · exact .inl (h_unmarked hτ hb)
  · have hτ : τ ∈ placesInducingConj Λ :=
      (hΛ.neg_pow_mul_mem_placesInducing_iff h_odd τ).1 h_partner
    by_cases hb : b ∈ markedIndices Λ J τ
    · exact .inl (h_marked hτ hb 1)
    · exact .inr (h_unmarked h_partner (by rwa [h_same (.inr hτ)]))

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`. The element
`ofSplitPlaces _ (neighborDiagonal p Λ J)` of the finite adelic unitary group is diagonal with `p`
on `J l` at each `l ∈ Λ`, `p⁻¹` on `J l` at the conjugate of `l`, and `1` elsewhere. For an infinite
place `τ`, read it in `ℂ_[p]` through the extension `adeleExtension` to the finite adeles of the
embedding `weightEmbedding ιₚ τ : x ↦ ιₚ (τ x̄)`, which takes the component at the conjugate of the
prime induced by `τ`. The result is diagonal with entries `p ^ (-neighborExponent Λ J τ b)`. -/
lemma IsMarked.map_ofSplitPlaces_neighborDiagonal (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (J : FinPlace D.E → Finset ι) (τ : D.Φ) :
    (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b) := by
  classical
  have h_place (w : FinPlace D.E) (f : LocField w →+* ℂ_[p]) :
      (Gf.atPlace w (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J))).val.map f =
        .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ ((if w ∈ Λ ∧ b ∈ J w then 1 else 0) -
          if star w ∈ Λ ∧ b ∈ J (star w) then 1 else 0 : ℤ) := by
    by_cases hw : w ∈ Λ
    · simp [neighborDiagonal, apply_ite, hw, hΛ.star_notMem w hw, atPlace_ofSplitPlaces _ _ ⟨w, hw⟩]
    · by_cases hw' : star w ∈ Λ
      · simp [neighborDiagonal, apply_ite, hw, hw', ← map_inv, atPlace_star (star_star w),
          atPlace_ofSplitPlaces _ _ ⟨star w, hw'⟩]
      · simp [hw, hw', mem_supportedOn.1 (ofSplitPlaces_mem_supportedOn _ _)]
  -- The map read at `τ` factors through the completion at the place of `weightEmbedding ιₚ τ`.
  refine (h_place (placeOfEmb (weightEmbedding ιₚ τ)) _).trans ?_
  rw [show placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) from placeOfEmb_comp_star _,
    star_star]
  congr! 2 with b
  simp only [neighborExponent, markedIndices, mem_filter, mem_univ, true_and]
  grind [hΛ.star_notMem, star_star]

/-- Let `Λ` be a marked set of primes (`D.IsMarked Λ`). For any `J` and `j`, the sum over places `τ`
of `∑ b, neighborExponent Λ J τ b` times `D.lastEntry (j + 1) τ` is `0`: the weights on `X_{j+1}`
balance a prime of `Λ` against its conjugate. -/
lemma IsMarked.sum_neighborExponent_mul_lastEntry_eq_zero (hΛ : D.IsMarked Λ) {ι : Type}
    [Fintype ι] (J : FinPlace D.E → Finset ι) (j : ℕ) :
    ∑ τ : D.Φ, (∑ b : ι, neighborExponent Λ J τ b : ℝ) * D.lastEntry (j + 1) τ = 0 := by
  classical
  rw [← hΛ.sum_inducedPlace_sub_star_eq_zero (j + 1) fun c w ↦ #(J w) * ((D.n j / 2 : ℤ) - c)]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h_mem : inducedPlace τ ∈ Λ
  · simp [lastEntry, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem]
  · by_cases h_star_mem : star (inducedPlace τ) ∈ Λ <;>
      simp [lastEntry, neighborExponent, markedIndices, h_mem, h_star_mem]

/-- Let `Λ` be a marked set of primes, let `J l` be sets of at most `r` indices in `X_{j+1}` at the
primes `l` of `Λ`, and let `T` be a filling of the diagrams `D.columnCount`. Summed over the boxes
of `T`, the exponents `neighborExponent` plus the charges `neighborCharge` are at most
`∑ l ∈ Λ, heckeScalingExponent l` plus `r` times the number of low columns at the places inducing a
prime of `Λ`. -/
lemma IsMarked.sum_neighborExponent_add_neighborCharge_le (hΛ : D.IsMarked Λ) {j r : ℕ}
    {J : FinPlace D.E → Finset (D.X (j + 1))} (hJ : ∀ l ∈ Λ, #(J l) ≤ r)
    (T : WeylIndex (D.X (j + 1)) D.columnCount) :
    ∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
      ((neighborExponent Λ J τ ((T τ).1 h c b) : ℝ) +
        neighborCharge Λ J τ h.1 ((T τ).1 h c b)) ≤
    ∑ l ∈ Λ, heckeScalingExponent l + r * ∑ τ ∈ placesInducing Λ, D.lowColumns j τ := by
  classical
  let cost (τ : D.Φ) (h : ℕ) (b : D.X (j + 1)) : ℝ :=
    neighborExponent Λ J τ b + neighborCharge Λ J τ h b
  -- At a place inducing a prime of `Λ` a box of a long row costs `1`, whether its index is marked
  -- or it is charged, and a low column costs at most `r`. At a place inducing the conjugate of a
  -- prime of `Λ` the entries `p` pay for the charges.
  have h_inducing (τ : D.Φ) (hτ : τ ∈ placesInducing Λ) : ∑ h, ∑ c, ∑ b,
      cost τ h.1 ((T τ).1 h c b) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ := by
    have h_mem : inducedPlace τ ∈ Λ := by simpa using hτ
    have h_box (h : ℕ) (b : D.X (j + 1)) : cost τ h b =
        (if b ∈ J (inducedPlace τ) then 1 else 0) +
          if h = 1 ∧ b ∉ J (inducedPlace τ) then 1 else 0 := by
      simp [cost, neighborCharge, neighborExponent, markedIndices, h_mem, hΛ.star_notMem _ h_mem]
    -- So the cost counts the boxes that `sum_card_boxes_le` bounds.
    simpa [h_box, sum_add_distrib] using
      (Nat.cast_le (α := ℝ)).2 (sum_card_boxes_le T τ (hJ _ h_mem))
  have h_other (τ : D.Φ) (hτ : τ ∉ placesInducing Λ) (h : ℕ) (b : D.X (j + 1)) :
      cost τ h b = 0 := by
    simp only [cost, neighborCharge, neighborExponent, hτ, false_and, false_or, ite_false]
    split_ifs <;> simp
  calc ∑ τ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b)
      = ∑ τ ∈ placesInducing Λ, ∑ h, ∑ c, ∑ b, cost τ h.1 ((T τ).1 h c b) :=
        (sum_subset (subset_univ _) fun τ _ hτ ↦ by simp [h_other τ hτ]).symm
    _ ≤ ∑ τ ∈ placesInducing Λ,
          ((if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ : ℝ) :=
        sum_le_sum h_inducing
    _ = _ := by simp [sum_heckeScalingExponent, sum_add_distrib, mul_sum, inter_comm, mul_comm]

/-! ## Hecke transfer along the chain of lifts -/

/-- Let `Ψ` be a weak chain datum for `ϑ`, let `Λ` be a marked set of primes above `p`, a prime
coprime to the norm of `ϑ.Q`, and let `x` be in the support of `Ψ`. At a prime `l` of `Λ` the data
`D.translateDatum x j` of the lifts are the vacuum: the projection to the vacuum at `l` fixes
them. -/
lemma IsWeakChainDatum.projOn_translateDatum_eq_self (H : IsWeakChainDatum ϑ Ψ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  refine D.projOn_translateDatum (D.mem_integralAfter_of_mem_admissibleTranslations
    (H.support_subset _ hx) ?_)
  simp_all [star_eq_iff_star_eq, IsChosen, l.isPrime.mul_mem_iff_mem_or_mem]

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, for the `p`-adic place `ιₚ : ℂ → ℂ_p`,
and let `l ∈ Λ`. For a character `ϑ` of `U(1)(𝔸)` of weight `0` with given tame part, let
`ν = D.chainChar ϑ e` be the character of lift `e` of the chain, the product of
`D.untwistedLiftChar e` and `ϑ ^ e`. The value of the base change `x ↦ ν(x/x̄)` at a uniformizer at
`l` is a `p`-adic unit, as the weights `D.liftWeight e τ` have the same sum over the places `τ` that
induce `l` and over those that induce `star l`. -/
lemma IsMarked.norm_baseChange_atUniformizer (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  classical
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  -- As `p` is a uniformizer at `l`, the idele of the uniformizer has the norm of `p` at the
  -- embeddings that induce `l`, and norm `1` at the others.
  have h_unif (σ : D.E →+* ℂ_[p]) :
      ‖adeleExtension σ (locIdele l (uniformizer l)).val‖ =
        ‖adeleExtension (F := ℂ_[p]) σ (if placeOfEmb σ = l then p else 1)‖ := by
    split_ifs with h
    -- `↓` compares valuations before `simp` evaluates the right-hand side.
    · subst h
      simp [↓norm_adeleExtension_eq_iff, ← hΛ.valuation_natCast_eq_exp_neg_one hl,
        ← v_algebraMap_eq_valuation]
    · simp [h, ↓norm_adeleExtension_eq_iff]
  -- Write `w e τ` for the weight `D.liftWeight e τ` of lift `e` at the infinite place `τ`.
  -- The norm is `p` to the sum of `-w e τ` over the `τ` that induce `l` and of `w e τ` over those
  -- that induce `star l`, and this sum is `0` by the balance.
  set a : (𝔸f D.E)ˣ := locIdele l (uniformizer l)
  have h_balance := hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦ if w = l then -c else 0
  -- The base change at `l` is by definition the character at `a / star a`.
  change ‖ιₚ ((D.chainChar ϑ e).val (divStar (finIdeleIncl a)))‖ = 1
  have h_arch : ((divStar (finIdeleIncl a) : unitary (𝔸 D.E)) : 𝔸 D.E).fst = 1 :=
    (unitary _).one_mem.2
  rw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ h_arch, ← rpow_zero p, ← h_balance,
    rpow_sum_of_pos hp_pos]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- At each `τ` compare the norm of `a / star a` with the corresponding power of `p`.
  change ‖adeleExtension (ιₚ.comp (Φ τ))
    ((a : 𝔸f D.E) * star ((a⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E))‖ ^ _ = _
  rw [map_mul, adeleExtension_star, inducedPlace, ← placeOfEmb_comp_star, map_units_inv, norm_mul,
    norm_inv, h_unif, h_unif]
  split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `l ∈ Λ` have norm `q = z ^ 2`. Write `T(U) = ∑ i, (-U) ^ i q ^ (i choose 2) T_i` for
the Hecke polynomial `heckePolyOp`. Let `Θ` be the theta lift from forms on `X_e` to forms on
`X_{e+1}` with datum `D.translateDatum x e`, for `x` in the support of `Ψ`. There is a polynomial
`R`, independent of `x`, with `R(0) = 1` and coefficients `p`-integral (in `embValRing`, the complex
numbers integral at the `p`-adic place), such that `Θ` takes each form `φ` spherical at `l` to a
form spherical at `l`, and `T(U) (Θ φ) = R(U) • Θ (T(z ^ (t + 1) U) φ)` for all complex `U`. -/
lemma IsWeakChainDatum.exists_heckePolyOp_lift (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ R : embValRing[X], R.coeff 0 = 1 ∧ ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ U : ℂ, heckePolyOp (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split U
            ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
          R.aeval U • (D.liftKernel ϑ e).lift (D.translateDatum x e)
            (heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split
              (z ^ (D.t + 1) * U) φ) := by
  have hz : (z : ℂ) ≠ 0 := fun hz ↦ by simpa [hq, Nat.cast_eq_zero.1 hz] using l.one_lt_q
  -- The value of the character of the lift at a uniformizer is integral.
  let χ : embValRing := ⟨_, (hΛ.norm_baseChange_atUniformizer hl ϑ.toTameChar (e + 1)).le⟩
  refine ⟨∏ k ∈ range (D.t + 1), (1 - C (l.q ^ k * z ^ D.n e * χ) * .X), by simp [coeff_zero_prod],
    fun x hx φ hφ ↦ ?_⟩
  have hk : Fintype.card (D.X (e + 1)) = Fintype.card (D.X e) + (D.t + 1) := by
    rw [card_X, card_X, n_succ]
  have h_unram (k : ℕ) :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (e + 1)) (D.X k)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (e + 1) k
  have h_vacuum : Space.projOn (homX e) {l} (D.translateDatum x e).val =
      (D.translateDatum x e).val :=
    H.projOn_translateDatum_eq_self hQ hΛ hl hx e
  have h_equivariant (g : Gf D.E (D.X e)) (g' : Gf D.E (D.X (e + 1))) (v : D.FormX e) :
      algFormRep D.columnCount (D.lastEntry (e + 1)) g'
          ((D.liftKernel ϑ e).lift (D.translateDatum x e) v) =
        (D.liftKernel ϑ e).lift ((D.liftKernel ϑ e).ω (g, g') (D.translateDatum x e))
          (algFormRep D.columnCount (D.lastEntry e) g v) :=
    ((D.liftKernel ϑ e).lift_equivariant g g' (D.translateDatum x e) v).symm
  obtain ⟨h_sph, h_lift⟩ :=
    hecke_transfer_of_pairing hk (h_unram e) (h_unram (e + 1)) hl_split h_vacuum
      (D.liftKernel ϑ e).lift (D.translateDatum x e).property
      (fun g g' v ↦ ⟨_, rfl, h_equivariant g g' v⟩) hφ
  refine ⟨h_sph, fun U ↦ (h_lift U).trans ?_⟩
  -- The ranks are even, so both characters are the base change of the character of the lift.
  have h_frob (i : ℕ) : (rankTwist (D.chainChar ϑ (e + 1)) (D.X i)).frobValue (D.X i) l =
      z ^ D.n i * χ := by
    simp [hq, AutChar.frobValue, ↓spaceChar_rankTwist, ↓card_X, χ, HeckeChar.atUniformizer,
      mul_comm]
  have hχ : (χ : ℂ) ≠ 0 := by simp [χ, HeckeChar.atUniformizer]
  have h_scale : (l.q : ℂ) ^ (D.t + 1) * (z ^ D.n e * χ) / (z ^ D.n (e + 1) * χ) =
      z ^ (D.t + 1) := by
    simp only [hq, n_succ, Nat.cast_pow]
    field
  rw [h_frob, h_frob, h_scale]
  simp [qPochhammer, map_prod, mul_assoc]

/-- **One lift.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples
`x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors
`⊗_j D.translateDatum x j`, where `D.translateDatum x j` is the integral vacuum of
`Hom(X_j, X_{j+1})` translated by `x_j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let
`Λ` be a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` have norm `q = z ^ 2`. Forms on
the definite hermitian space `X_e` of rank `n_e` are algebraic forms of the weight given by
`D.columnCount` and `D.lastEntry e`, with the finite adelic unitary group acting by right
translation (`algFormRep`); spherical at `l` means fixed by the maximal compact group at `l`. Let
`Θ` be the theta lift from forms on `X_e` to forms on `X_{e+1}` with datum `D.translateDatum x e`,
for `x` in the support of `Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of
`diag(ϖ 1_i, 1)` at the split prime `l`. On forms spherical at `l`, the values of `Θ` are spherical,
and for `i ≤ n_e` the number `z ^ ((t + 1) i) * q ^ i.choose 2`, with `t = D.t`, times `Θ T_i` is a
combination of the `T_{i'} Θ` with `i' ≤ i` and coefficients that are independent of `x` and
`p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.n e,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  -- Divide the identity for the Hecke polynomial by `R` in power series and compare the
  -- coefficients of degree `i`.
  obtain ⟨R, hR, h_transfer⟩ := H.exists_heckePolyOp_lift hQ hΛ hl hl_split hq e
  -- `b i i'` is the coefficient of degree `i` of `R⁻¹ X ^ i'`. In `c` it is multiplied by the
  -- factor of `T_{i'}` in the Hecke polynomial and by the sign of that of `T_i` on the other side.
  let b (i i' : ℕ) : embValRing :=
    PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ i')
  let c (i i' : ℕ) : embValRing := (-1) ^ i * (b i i' * ((-1) ^ i' * l.q ^ i'.choose 2))
  refine ⟨c, fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
  let T (k i : ℕ) : Module.End ℂ (D.FormX k) :=
    heckeSplit (algFormRep D.columnCount (D.lastEntry k)) hl_split i
  let s : ℂ := z ^ (D.t + 1)
  have h_poly (U : ℂ) :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          U ^ i' • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        R.aeval U • ∑ i' ∈ range (D.n e + 1),
          U ^ i' • ((-s) ^ i' * l.q ^ i'.choose 2 : ℂ) • Θ (T e i' φ) := by
    rw [← heckePolyOp_mul_apply hl_split (e + 1) 1 U, one_mul, h_lift U, heckePolyOp_mul_apply]
    simp only [map_sum, map_smul, Θ, T, s]
  have h_coeff :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          (b i i' : ℂ) • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  -- Only the `i' ≤ i` contribute to the coefficient of degree `i`.
  have h_subset : Iic i ⊆ range (D.n (e + 1) + 1) := fun i' hi' ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hi').trans (hi.trans (D.n_mono e.le_succ)))
  rw [← sum_subset h_subset fun i' _ hi' ↦ by
    simp [b, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hi']] at h_coeff
  calc ∑ i' ≤ i, (c i i' : ℂ) • T (e + 1) i' (Θ φ)
      = ((-1) ^ i : ℂ) • ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        simp [← h_coeff, smul_sum, c, smul_smul]
    _ = (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        rw [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, pow_mul]

/-- **The cost of one lift.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the
coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the
tensors `⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be
a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts; `f = D.f` is the number of infinite
places of `E` and the rank grows by `t + 1` at each lift, `t = D.t`. Let `Θ` be the theta lift from
forms on `X_e` to forms on `X_{e+1}` with datum `D.translateDatum x e`, for `x` in the support of
`Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of `diag(ϖ 1_i, 1)` at the
split prime `l`. On forms spherical at `l`, the values of `Θ` are spherical, and for `i ≤ 𝔯` the
operator `p ^ (f 𝔯 t) Θ T_i` is a combination of the `T_{i'} Θ` with `i' ≤ i` and coefficients that
are independent of `x` and `p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  -- Multiply the identity for one lift by the missing power of `p`.
  obtain ⟨halfDeg, hq, h_le_f⟩ : ∃ halfDeg : ℕ, l.q = (p ^ halfDeg) ^ 2 ∧ 2 * halfDeg ≤ D.f :=
    hΛ.exists_q_eq_sq hl
  obtain ⟨c, h_transfer⟩ := H.exists_sum_heckeSplit_lift_eq_smul hQ hΛ hl hl_split hq e
  have h_le_t : D.ceilLogLifts p ≤ D.t := D.nat_le_of_hasLogBound
  have h_le_k : D.ceilLogLifts p ≤ D.k := D.nat_le_of_hasLogBound
  have h_dvd (i : ℕ) (hi : i ≤ D.ceilLogLifts p) : ∃ a : ℕ, p ^ (D.f * D.ceilLogLifts p * D.t) =
      a * ((p ^ halfDeg) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := by
    rw [hq]
    exact exists_eq_mul_left_of_dvd (pow_mul_pow_choose_two_dvd h_le_f hi h_le_t)
  choose! a ha using h_dvd
  refine ⟨fun i i' ↦ a i * c i i', fun x hx φ hφ ↦ ?_⟩
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  have h_power : (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) =
      a i * ((p ^ halfDeg : ℕ) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := mod_cast ha i hi
  rw [h_power, mul_smul, ← h_lift i (hi.trans (h_le_k.trans (D.k_le_n e))), smul_sum]
  simp [mul_smul]

/-- **Iteration over the lifts.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the
coefficients, on tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the
tensors `⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be
a marked set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts; `f = D.f` is the number of infinite
places of `E` and the rank grows by `t + 1` at each lift, `t = D.t`. Let `F` be the composite
`chain` of the first `e` theta lifts with data `D.translateDatum x j`, for `x` in the support of
`Ψ`; `T_i = heckeSplit … i` is the Hecke operator of the double coset of `diag(ϖ 1_i, 1)` at the
split prime `l`. On forms spherical at `l`, the values of `F` are spherical, and
`p ^ (e f 𝔯 t) F T_𝔯` is a combination of the `T_i F` with `i ≤ 𝔯` and coefficients that are
independent of `x` and `p`-integral. -/
lemma IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ D.ceilLogLifts p, (c i : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * D.ceilLogLifts p * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by
  set r : ℕ := D.ceilLogLifts p
  induction e with
  | zero =>
    refine ⟨Pi.single r 1, fun x _ φ hφ ↦ ⟨hφ, ?_⟩⟩
    simp [chain, compUpTo, Pi.single_apply, apply_ite]
  | succ e ih =>
    -- Apply the next lift `Θ` to the identity for `e` lifts, multiply by `p ^ (f r t)`, and move
    -- each `T_i` through `Θ`.
    obtain ⟨c, h_chain⟩ := ih
    obtain ⟨d, h_lift⟩ := H.exists_sum_heckeSplit_lift_eq_pow_smul hQ hΛ hl hl_split e
    refine ⟨fun i' ↦ ∑ i ∈ Icc i' r, c i * d i i', fun x hx φ hφ ↦ ?_⟩
    obtain ⟨h_sph, h_chain⟩ := h_chain x hx φ hφ
    obtain ⟨h_sph', h_lift⟩ := h_lift x hx _ h_sph
    refine ⟨h_sph', ?_⟩
    let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
    let F : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
    let T (j i : ℕ) : Module.End ℂ (D.FormX j) :=
      heckeSplit (algFormRep D.columnCount (D.lastEntry j)) hl_split i
    -- By definition, the chain of `e + 1` lifts is `Θ` after `F`.
    calc ∑ i' ≤ r, ((∑ i ∈ Icc i' r, c i * d i i' : embValRing) : ℂ) • T (e + 1) i' (Θ (F φ))
        = ∑ i ≤ r, (c i : ℂ) • ∑ i' ≤ i, (d i i' : ℂ) • T (e + 1) i' (Θ (F φ)) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm' (t' := Iic r) (s' := fun i' ↦ Icc i' r) (by simp; omega)]
          simp [sum_smul]
      _ = (p : ℂ) ^ (D.f * r * D.t) • Θ (∑ i ≤ r, (c i : ℂ) • T e i (F φ)) := by
          rw [map_sum, smul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [h_lift i (mem_Iic.1 hi), map_smul, smul_comm]
      _ = (p : ℂ) ^ ((e + 1) * (D.f * r * D.t)) • Θ (F (T 0 r φ)) := by
          rw [h_chain, map_smul, smul_smul, ← pow_add, Nat.succ_mul, add_comm (e * _)]

omit hp in
/-- With `𝔯 = D.ceilLogLifts p`, the exponent `j f 𝔯 t` of the power of `p` needed for `j ≤ m` lifts
is at most `D.transferExponent p = 𝔯 f (n_m + 𝔯)`, as `m t ≤ n_m`. -/
lemma mul_le_transferExponent {j : ℕ} (hj : j ≤ D.m) :
    j * (D.f * D.ceilLogLifts p * D.t) ≤ D.transferExponent p := by
  have h_rank : j * D.t ≤ D.n D.m := (Nat.mul_le_mul hj D.t.le_succ).trans le_add_self
  calc j * (D.f * D.ceilLogLifts p * D.t) = D.ceilLogLifts p * D.f * (j * D.t) := by ring
    _ ≤ D.transferExponent p := Nat.mul_le_mul_left _ (h_rank.trans le_self_add)

/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `l ∈ Λ` and let `x` be in the support of `Ψ`. The datum `D.translateDatum x j` of the
theta lift `D.liftKernel ϑ j` from `X_j` to `X_{j+1}` is spherical at `l` for the finite adelic
unitary group `Gf` of `X_{j+1}`: under the twisted Weil action, `ω (1, b)` fixes it for every `b` in
the maximal compact group at `l`. -/
lemma IsWeakChainDatum.liftKernel_omega_translateDatum_of_mem_maxCompactAt
    (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  -- The datum is the vacuum at `l`, so `b` acts by a character of its determinant. The scalar is
  -- `1`, as this character is unramified at `l`.
  have h_unram :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (j + 1)) (D.X j)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (j + 1) j
  refine Subtype.ext ?_
  rw [liftKernel_ω]
  refine (pairWeil_eq_smul_of_projOn_eq {l}
    (H.projOn_translateDatum_eq_self hQ hΛ hl hx j) (one_mem _) hb).trans ?_
  simp [h_unram.det_maxCompactAt_eq_one (hΛ.isSplit hl) hb, Prod.mk_one_one]

/-- **Hecke transfer.** Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on
tuples `x = (x_j)` of finite adelic matrices, of a jointly invariant sum of the tensors
`⊗_j D.translateDatum x j`. Let `p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked
set of primes of `E = D.E` above `p`. Let `l ∈ Λ` and `𝔯 = D.ceilLogLifts p`, the least exponent
with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. Further, `T_i = heckeSplit … i` is the Hecke
operator of the double coset of `diag(ϖ 1_i, 1)` at the split prime `l`.
* For every `x` in the support of `Ψ`, the datum `D.translateDatum x j` of the theta lift from `X_j`
  to `X_{j+1}` is fixed by the maximal compact group at `l` of `X_{j+1}`, under the twisted Weil
  action `ω`.
* There are numbers `c i`, independent of `x` and `p`-integral if `j < m`, such that on forms
  spherical at `l` the operator `∑ i ≤ 𝔯, c i • T_i` after the composite `chain` of the first
  `j + 1` lifts is `p ^ D.transferExponent p` times the chain after `T_𝔯`. -/
lemma IsWeakChainDatum.exists_hecke_transfer (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (hl_split : star l ≠ l) (j : ℕ) :
    (∀ x ∈ Ψ.support, ∀ b ∈ maxCompactAt (D.X (j + 1)) l,
      (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j) ∧
    ∃ c : ℕ → ℂ,
      (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by
  refine ⟨fun x hx b hb ↦
    H.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ hΛ hl hx j hb, ?_⟩
  -- Multiply the identity for the chain by the missing power of `p`. Its exponent is taken in `ℤ`;
  -- it is nonnegative, and the power integral, if `j < m`.
  obtain ⟨c, h_chain⟩ := H.exists_sum_heckeSplit_chain_eq_pow_smul hQ hΛ hl hl_split (j + 1)
  set u : ℕ := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  refine ⟨fun i ↦ p ^ (D.transferExponent p - u : ℤ) * c i, fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · rw [← Nat.cast_sub (mul_le_transferExponent hj), zpow_natCast]
    exact mul_mem (pow_mem (natCast_mem _ p) _) (c i).property
  · obtain ⟨-, h_chain⟩ := h_chain x hx φ hφ
    have h_power : (p : ℂ) ^ D.transferExponent p = p ^ (D.transferExponent p - u : ℤ) * p ^ u := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (NeZero.ne _), sub_add_cancel]
    simp [h_power, mul_smul, ← h_chain, smul_sum]

/-! ## The valuation on the image of the scaled Hecke operators -/

/-- The lift takes the Hecke operators of the target group on the data to the Hecke operators on
the lifted forms. -/
lemma liftKernel_lift_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E} (hl_split : star l ≠ l)
    (i : ℕ) (ψ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) φ =
      heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
        ((D.liftKernel ϑ j).lift ψ φ) :=
  map_heckeSplit hl_split i ((D.liftKernel ϑ j).lift.flip φ) (by simp [← lift_equivariant _ 1])

end New.Data
end GRHReadable
end


