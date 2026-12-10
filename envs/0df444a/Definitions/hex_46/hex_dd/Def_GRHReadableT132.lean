-- Prove2me | Definitions.hex_46.hex_dd.Def_GRHReadableT132
-- name    : GRHReadableT132
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:40:48.343439+00:00
-- url     : https://prove2.me/theorems/46ddd701-aaa0-564c-b41e-24d89f5c01fe
-- title:
--   Definitions bundle GRHReadableT132 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 65 declarations of that development: 5 definitions and 60 theorems. The definitions and types are `GRHReadable.New.FreeEntry`, `GRHReadable.New.IsSplitLevel.lastBasisVector`, `GRHReadable.New.Orbital.numeratorExponent`, `GRHReadable.New.besselCut`, `GRHReadable.New.besselCutoff`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Character.FormalDegree`, `Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral`, `Lib.DiscreteSeries.Character.OpenOrbitIntegral`, `Lib.DiscreteSeries.Character.WeylCharacterFormula`, `New.Spanning.Bessel.CutTailBound`, `New.Spanning.Unfolding.Climbing`, `New.Spanning.Unfolding.ReducedGroups`, `New.UpperBound.Objects.LiftLawsModuloN`.
--
--   **Imports.** It imports the bundles `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT111` and `GRHReadableT113` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT149` and `GRHReadableT150`; the proofs of `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` and `GRHReadable.New.Filling.sum_discriminant_inv_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_0c.hex_18.Def_GRHReadableT111
import Definitions.hex_f0.hex_71.Def_GRHReadableT113

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.WeylCharacterFormula
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

variable {ε : n → ℤˣ} (l : HCParam ε) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r]
  {ν : n → ℤ} {P Q : ℂ[n → ℤ]} (w : Perm n)

/-! ### Top monomials, alternants and class functions -/

/-- For injective `l`, the product `l.rootProd Ne` of `x a - x b` over `ε a ≠ ε b` and `l b < l a`
(the positive noncompact roots) is, up to a sign that does not depend on `x`, the product of
`x a - x b` over the pairs `oppositePairs ε` with `ε a = 1`, `ε b = -1`. -/
lemma torusEval_rootProd_noncompact {l : HCParam ε} (hl : l.Injective) (x : n → Circle) :
    torusEval x (l.rootProd Ne) =
      (∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then 1 else -1) *
        ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) := by
  -- A pair `(a, b)` with `ε a ≠ ε b` and `l b < l a` lies in `oppositePairs ε` or does so after a
  -- swap, and the swap changes the sign of `x a - x b`.
  let roots : Finset (n × n) := {p | ε p.1 ≠ ε p.2 ∧ l p.2 < l p.1}
  have h_opp (a b : n) : ε a ≠ ε b ↔ (ε a = 1 ↔ ε b ≠ 1) := by
    grind [units_eq_one_or (ε a), units_eq_one_or (ε b)]
  calc torusEval x (l.rootProd Ne)
    _ = ∏ p ∈ roots, (x p.1 - x p.2 : ℂ) :=
      (torusEval_rootProd l _ x).trans (prod_finset_product' roots univ _ (by simp [roots])).symm
    _ = ∏ p ∈ oppositePairs ε, (if l p.2 < l p.1 then 1 else -1) * (x p.1 - x p.2 : ℂ) := by
      refine prod_nbij' (fun p ↦ if ε p.1 = 1 then p else p.swap)
        (fun p ↦ if l p.2 < l p.1 then p else p.swap) ?_ ?_ ?_ ?_ ?_
      -- Each of the five conditions is a case split on the signs and on the order of `l a`, `l b`.
      all_goals
        rintro ⟨a, b⟩
        grind [mem_oppositePairs]
    _ = _ := prod_mul_distrib

/-- For injective `l`, the values of the product `l.rootProd Ne` over the positive noncompact roots
are invariant under the permutations `w` of the coordinates that preserve the signs `ε`. -/
lemma torusEval_rootProd_noncompact_comp {l : HCParam ε} {w : Perm n} (hl : l.Injective)
    (hw : ε ∘ w = ε) (x : n → Circle) :
    torusEval (x ∘ w) (l.rootProd Ne) = torusEval x (l.rootProd Ne) := by
  -- In the formula `torusEval_rootProd_noncompact` the signs do not depend on `x`, and `w` permutes
  -- the pairs of `oppositePairs ε`.
  have hw_apply (a : n) : ε (w a) = ε a := congrFun hw a
  have h_perm : ∏ p ∈ oppositePairs ε, ((x ∘ w) p.1 - (x ∘ w) p.2 : ℂ) =
      ∏ p ∈ oppositePairs ε, (x p.1 - x p.2 : ℂ) :=
    prod_equiv (w.prodCongr w) (by simp [mem_oppositePairs, hw_apply]) (by simp)
  rw [torusEval_rootProd_noncompact hl, torusEval_rootProd_noncompact hl, h_perm]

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
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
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
# K-type multiplicities of the discrete series and orbital integrals as Laurent polynomials

Let `G = New.USign ε` be the unitary group of `diag ε`, and let `K = New.maxCompactU ε` be its
subgroup of unitary matrices. Let `ψ = New.HCParam.dsCoeff l` be the discrete series coefficient
with parameter `l = 2λ`. On the torus `New.diagTorus ε`, consider the normalised orbital integral
Θ(x) = `New.HCParam.formalDegree l` ∫_G ψ(g⁻¹ x g) dg. Θ times suitable products of differences
`x_a - x_b` is a Laurent polynomial, and the integrality of the multiplicities is the key input for
this.

## Main definitions and results

* `New.Orbital.exists_kType_multiplicity`: for a dominant weight ν and a large gap,
  `formalDegree * ∫_G ∫_K conj (kTypeChar ν k) ψ(g⁻¹ k g)` is a natural number, `1` for ν equal to
  the lowest `K`-type `New.HCParam.lowestKType l` and `0` for ν off
  `lowestKType l + New.HCParam.rootCone l`.
* `New.Orbital.integrable_mul_dsCoeff_conj`: for the gap 500 n³ + 10 n⁵, the orbital integrals times
  a power of the product over the noncompact roots converge absolutely, uniformly on `K`.
* `New.Orbital.IsConeSeriesMultiple`: `P` is `D` times a formal series with coefficient `1` at
  `x^a` whose exponents lie in alternants of weights in `a` plus the root cone.
* `New.Orbital.exists_laurent_orbital_integral`: the orbital integral times the denominators is a
  Laurent polynomial that is such a multiple.

Notions from other files:
* `New.weightMinors`: the coefficient m_ν of a highest vector of weight ν, a product of principal
  minors and a power of the determinant.
* `New.HCParam.HasLargeGap`: l = 2λ is a parameter with |λ_i - λ_j| ≥ 500 n³ + A whenever
  ε_i ≠ ε_j.
* `New.IsKDominant ε (-l) ν`, below "`K`-dominant in the order of `-l`": `ν j ≤ ν i` whenever
  `ε i = ε j` and `l j < l i`, so ν is dominant for the compact roots that are positive for l.
* `New.HCParam.lowestKType`: Λ = λ + ρ - 2ρ_c, the highest weight of the lowest K-type.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the compact dual measure.

## Relation to the literature

See `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Multiplicities of K-types computed via characters

`K` carries the Haar probability measure `New.haarK ε`. `New.HCParam.kTypeChar ν` is the mean over
conjugation by `K` of `New.weightMinors ν`, divided by `New.HCParam.kTypeNormSq ν`.
-/

namespace New.Orbital

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.GRHReadable.New.DiscreteSeries _root_.InnerProductSpace _root_.GRHReadable.New.GlModule _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.HCParam

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {A : ℕ} {l ν : HCParam (n := n) ε}

/-- Let `l` have a large gap and let `ν` be `K`-dominant in the order of `-l`. For
`u = l.dsGenerator` and `ι = hg.toL2` the embedding of the discrete series module in `L²`, let
`φ w = ∫_K conj (weightMinors ν k) * ⟪ι u, rightRegularL2 x (rightRegularL2 k w)⟫`. For indices
`a`, `c` with `ε a = ε c` and `l c ≤ l a`, applying the matrix unit `E c a` to a vector `y` of the
module multiplies `φ (ι y)` by `ν c` if `c = a`, and by `0` otherwise. -/
lemma mean_coefficient_lowering [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε)
    (y : l.DsModule) {a c : n} (hε : ε a = ε c) (hl : l c ≤ l a) :
    φ (hg.toL2 (l.dsAction.E c a y)) = (if c = a then (ν c : ℂ) else 0) * φ (hg.toL2 y) := by
  -- Extend `j ↦ φ (rightRegularL2 j (ι y))` from `K` to a function `Φ` analytic at `1`, and
  -- differentiate it in two ways.
  have h_mem : Matrix.single c a 1 ∈ blockDiagAlg ε := mem_blockDiagAlg.2 fun i j hij ↦
    single_apply_of_ne (h := fun ⟨hi, hj⟩ ↦ hij (by rw [← hi, ← hj, hε])) ..
  let Φ (g : Matrix n n ℂ) : ℂ :=
    ∫ k : maxCompactU ε, weightMinors ν (g * k⁻¹) * y.val.val (x * k) ∂haarK ε
  have Φ_an : AnalyticAt ℂ Φ 1 := IsAnalyticFamily.analyticAt_integral _
    (.of_analyticAt (.prodMk (by fun_prop) (by fun_prop))
      (fun (g, p, q) ↦ weightMinors ν (g * p) * q)
      (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
  have hΦ : HasFDerivAt Φ (fderiv ℂ Φ 1) 1 := Φ_an.differentiableAt.hasFDerivAt
  have Φ_K (j : maxCompactU ε) : φ (rightRegularL2 j (hg.toL2 y)) = Φ j := by
    refine .trans ?_ (integral_mul_right_eq_self _ j)
    simp [hφ, ← weightMinors_unitary_inv, -map_mul, hg.inner_toL2_dsGenerator_rightRegularL2,
      rep_apply_apply]
  -- Along the Lie algebra of `K`, hence on all of `blockDiagAlg ε`, the derivative is the action
  -- `l.dsAction`.
  have h_lie : fderiv ℂ Φ 1 (Matrix.single c a 1) = φ (hg.toL2 (l.dsAction.E c a y)) := by
    refine fderiv_eq_on_blockDiagAlg hΦ (φ.toLinearMap ∘ₗ hg.toL2 ∘ₗ l.dsAction.ρ.flip y)
      (fun Y hY ↦ ?_) h_mem
    simpa [Φ_K ⟨_, hY _⟩] using ((hg.isDerivedAction_toL2 Y y).map_clm φ).deriv
  -- On triangular `g ∈ blockDiagAlg ε`, `Φ g = diagChar ν g * Φ 1`, as `ν` is `K`-dominant.
  have h_equivariant : ∀ᶠ g : Matrix n n ℂ in nhds 1, ∀ b ∈ blockDiagAlg ε,
      IsBorelMatrix (- -l) b → g = id b → Φ g = diagChar ν b * Φ 1 := by
    simp +contextual [Φ, hν.weightMinors_oppBorel_mul hg.neg.injective,
      GeneralLinearGroup.det_ne_zero, mul_assoc, integral_const_mul]
  have h_tri : fderiv ℂ Φ 1 (Matrix.single c a 1) = (if c = a then (ν c : ℂ) else 0) * Φ 1 :=
    fderiv_eq_of_borel_equivariant ε hΦ (o := -l) (by simpa) hε.symm id h_equivariant fun _ ↦ rfl
  have Φ_one : φ (hg.toL2 y) = Φ 1 := by simpa using Φ_K 1
  rw [← h_lie, h_tri, Φ_one]

/-- Let `l = 2λ` have a large gap and let `ν` be `K`-dominant in the order of `-l`. Let `φ` be the
mean `w ↦ ∫_K conj (weightMinors ν k) * ⟪ι u, rightRegularL2 x (rightRegularL2 k w)⟫`, where
`weightMinors ν` is the product of principal minors of weight `ν`, `u = l.dsGenerator` is `c_λ` as
generator of the discrete series module `U(𝔤)c_λ`, and `ι = hg.toL2` (`f ↦ √deg_λ · f`) is its
embedding in `L²`. Let `s` bound the excess of the `K`-Casimir eigenvalue of `ν` over that of the
lowest `K`-type. Then some vector of weight `ν` in step `s` of the filtration (increasing
finite-dimensional subspaces, each stable under `E c a` for `ε a = ε c`), killed by the compact
raising operators, represents `y ↦ φ (ι y)` on every step. -/
lemma exists_isKHighest_inner_eq_mean_coefficient [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε) :
    ∃ v ∈ l.dsAction.filtration ε l.dsGenerator s, l.IsKHighest l.dsAction ν v ∧
      ∀ t : ℕ, ∀ y ∈ l.dsAction.filtration ε l.dsGenerator t, φ (hg.toL2 y) = ⟪v, y⟫_ℂ := by
  let W : ℕ → Submodule ℂ l.DsModule := l.dsAction.filtration ε l.dsGenerator
  have h_high : l.IsKHighest l.dsAction l.lowestKType l.dsGenerator := isKHighest_dsGenerator hg
  have h_inv : IsUnitaryCasimirGe l l.dsAction := hg.isUnitaryCasimirGe
  have h_fin : ∀ t : ℕ, Module.Finite ℂ (W t) := h_high.finite_filtration h_inv
  -- `z t` represents the functional `φ ∘ ι` on the finite-dimensional space `W t`.
  let z (t : ℕ) : W t := ((φ.toLinearMap ∘ₗ hg.toL2).domRestrict (W t)).adjoint 1
  have hz {t t' : ℕ} {y : l.DsModule} (hy : y ∈ W t) (ht : t ≤ t') :
      ⟪(z t').val, y⟫_ℂ = φ (hg.toL2 y) :=
    (LinearMap.adjoint_inner_left _ (⟨y, filtration_mono ht hy⟩ : W t') 1).trans (by simp)
  -- By `mean_coefficient_lowering` and the invariance of the inner product, `z t` is `K`-highest of
  -- weight `ν`.
  have z_high (t : ℕ) : l.IsKHighest l.dsAction ν (z t).val := by
    refine .of_E_eq_smul fun a c hε hl ↦ Subtype.mk.inj (ext_inner_right ℂ (x := ⟨_,
      E_mem_filtration (z t).2 hε⟩) (y := (if a = c then (ν a : ℂ) else 0) • z t) fun y ↦ ?_)
    calc
      _ = φ (hg.toL2 (l.dsAction.E c a y.val)) := by
        simp [h_inv.inner_E_left a, hε, hz (E_mem_filtration y.2 hε.symm) le_rfl]
      _ = _ := by
        rw [mean_coefficient_lowering hν hφ y hε hl]
        simp +contextual [↓inner_smul_left, hz y.2 le_rfl, apply_ite conj, eq_comm (a := c)]
  -- Rigidity: `z (s ⊔ t) - z s` is an eigenvector of `casimirK` orthogonal to `W s`. Since
  -- `casimirK` grows along the filtration and `s` is large, it is orthogonal to `W t`.
  refine ⟨z s, (z s).prop, z_high s, fun t y hy ↦ ?_⟩
  have h_perp : (z (s ⊔ t)).val - z s ∈ (W t)ᗮ :=
    mem_orthogonal_filtration_of_casimirK (θ := l.casimirKValue ν) s h_inv h_high _
      (by simp [(z_high _).casimirK_eq_smul, smul_sub]) (sub_le_iff_le_add'.1 hs)
      (fun y' hy' ↦ inner_eq_zero_symm.mpr (by simp [hz hy', inner_sub_left])) t
  simpa [hz hy, sub_eq_zero, inner_sub_left] using congrArg conj (h_perp y hy)

/-- Let `n` be nonempty, let `l = 2λ` have a large gap (`hg : l.HasLargeGap A`), and let `ν` be
`K`-dominant in the order of `-l`. Let `s` bound the excess of the `K`-Casimir eigenvalue of `ν`
over that of the lowest `K`-type. Let `b` be an orthonormal basis of the space `V` of `K`-highest
vectors of weight `ν` in step `s` of the filtration (increasing finite-dimensional subspaces, each
stable under `E c a` for `ε a = ε c`) of the discrete series module `U(𝔤)c_λ` generated by
`dsGenerator = c_λ`; its elements are functions on the group, and `b i x` is the value at `x`. Then
the mean `∫_K conj (weightMinors ν k) * dsCoeff (x * k * x⁻¹)`, divided by
`ν.kTypeNormSq = ∫_K |weightMinors ν k|²`, is `∑ i, |b i x|²`. Here `dsCoeff` is `c_λ`,
`weightMinors ν` is the product of principal minors of weight `ν`, and `K` carries Haar measure of
mass one. -/
lemma mean_coefficient_eq_sum_norm_sq [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s) {V : Submodule ℂ l.DsModule}
    (hV : ∀ v : DsModule (l := l),
      v ∈ V ↔ l.IsKHighest l.dsAction ν v ∧ v ∈ l.dsAction.filtration ε l.dsGenerator s)
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℂ V) (x : USign ε) :
    (ν.kTypeNormSq : ℂ)⁻¹ *
        ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε =
      ∑ i : I, (b i).val.val.val x * conj ((b i).val.val.val x) := by
  -- With `u = l.dsGenerator` and `ι = hg.toL2`, put `φ w = ∫_K conj (weightMinors ν k) * ⟪ι u,
  -- rightRegularL2 x (rightRegularL2 k w)⟫`. A vector `v` of `V` represents `φ ∘ ι`; compare the
  -- two at the translate `rightRegularL2 x⁻¹ (ι u)`.
  have hd : IsDerivedAction rightRegularL2 hg.toL2 l.dsAction := hg.isDerivedAction_toL2
  have h_coef (y : l.DsModule) (g : USign ε) :
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g :=
    hg.inner_toL2_dsGenerator_rightRegularL2 y g
  have h_cont : ∀ w : Lp ℂ 2 volume, Continuous fun g : USign ε ↦ rightRegularL2 g w :=
    (isUnitaryRep_rightRegularL2 (ε := ε)).continuous
  let T : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ := innerSL ℂ (hg.toL2 l.dsGenerator) ∘L rightRegularL2 x
  let φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ :=
    strongIntegral (haarK ε) fun k ↦ conj (weightMinors ν k) • T ∘L rightRegularL2 k
  have hφ (w : Lp ℂ 2 volume) : φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε :=
    strongIntegral_apply _ _ (fun _ ↦ by
      simpa using integrable_of_compactSpace
        (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))) w
  obtain ⟨v, v_mem, v_high, v_rep⟩ := exists_isKHighest_inner_eq_mean_coefficient hν hs hφ
  have norm_eq (g : USign ε) (y : l.DsModule) : ‖rightRegularL2 g (hg.toL2 y)‖ = ‖y‖ :=
    -- the norm of `y` is by definition that of `hg.toL2 y`
    show _ = ‖hg.toL2 y‖ by simp [rightRegularL2]
  -- `u` is an analytic vector: a bounded coefficient map that kills all steps of the filtration at
  -- `1` kills `u` at every group element. So `v` also represents `φ` at the translate of `u`.
  have h_rep : (φ - innerSL ℂ (hg.toL2 v)) (rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)) = 0 :=
    (isKHighest_dsGenerator hg).coeffMap_eq_zero hg.isUnitaryCasimirGe
      (hd.isCoeffMap (φ - innerSL ℂ (hg.toL2 v)))
      (fun g y ↦ (φ - _).le_opNorm_of_le (norm_eq g y).le)
      (fun t y hy ↦ by simpa [sub_eq_zero] using! v_rep t y hy) x⁻¹
  -- Compute both terms; for the second expand `v` in the basis `b`.
  have φ_u : φ (rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)) = ∫ k : maxCompactU ε,
      conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε := by
    simp [hφ, -map_mul, h_coef, rep_apply_apply, mul_assoc]
  -- The mean against `conj (weightMinors ν)` multiplies a highest vector of weight `ν` by
  -- `ν.kTypeNormSq`.
  have v_b (i : I) : ⟪v, (b i).val⟫_ℂ = ν.kTypeNormSq * (b i).val.val.val x := by
    obtain ⟨b_high, b_mem⟩ := (hV _).mp (b i).prop
    rw [← v_rep s _ b_mem, (hφ (hg.toL2 (b i))).trans
      (b_high.integral_conj_weightMinors_mul isUnitaryRep_rightRegularL2 hd hν T)]
    simp [T, h_coef]
  have b_u (i : I) : ⟪hg.toL2 (b i), rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)⟫_ℂ =
      conj ((b i).val.val.val x) := by
    simpa [← h_coef] using isUnitaryRep_rightRegularL2.form_apply_eq_form_inv_apply x⁻¹
      (hg.toL2 (b i)) (hg.toL2 l.dsGenerator)
  have v_sum : hg.toL2 v = ∑ i : I, ⟪(b i).val, v⟫_ℂ • hg.toL2 (b i) := by
    simpa using (congrArg (fun w : V ↦ hg.toL2 w) (b.sum_repr' ⟨v, (hV v).2 ⟨v_high, v_mem⟩⟩)).symm
  simpa [φ_u, v_sum, v_b, b_u, ← mul_sum, sub_eq_zero, ← inv_mul_eq_iff_eq_mul₀, mul_assoc,
    ne_of_gt] using h_rep

/-- Let `n` be nonempty, let `l = 2λ` have a large gap (`New.HCParam.HasLargeGap` with constant `A`)
and let `ν` be `K`-dominant in the order of `-l`. Put `R g = ∫_K ψ(g⁻¹ k g) conj (kTypeChar ν k) dk`
with `ψ = New.HCParam.dsCoeff l` the discrete series coefficient and `kTypeChar ν` the character of
the `K`-type of highest weight `ν`. Then `R` is integrable over the group, and
`formalDegree l * ∫ R` is a natural number `m`, the multiplicity of that `K`-type: `m = 1` for the
lowest `K`-type `ν = lowestKType l`, and `m = 0` unless `ν - lowestKType l` lies in the cone
`rootCone l` of positive roots. Here `m` is the dimension of the space of `K`-highest vectors of
weight `ν` in a large step of the filtration of the discrete series; no formula for `m` is given. -/
lemma exists_kType_multiplicity [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν) :
    let R (g : USign ε) :=
      ∫ k : maxCompactU ε, l.dsCoeff (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε
    Integrable R ∧ ∃ m : ℕ, l.formalDegree * ∫ g : USign ε, R g = m ∧
      (ν = l.lowestKType → m = 1) ∧ (m ≠ 0 → ν - l.lowestKType ∈ l.rootCone) := by
  -- The multiplicity is the dimension of the space `V` of `K`-highest vectors of weight `ν` in a
  -- large step `s` of the filtration: integrate `key` over the group.
  obtain ⟨s, hs⟩ := exists_nat_ge (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ)
  have h_fin := (isKHighest_dsGenerator hg).finite_filtration hg.isUnitaryCasimirGe s
  let V : Submodule ℂ l.DsModule :=
    .ofLinearComb {v | l.IsKHighest l.dsAction ν v} ⟨0, by simp [IsKHighest]⟩ (by simp +contextual
      [smul_smul, mul_comm, IsKHighest]) ⊓ l.dsAction.filtration ε l.dsGenerator s
  let b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  let S (g : USign ε) : ℂ := ∑ i, (b i).val.val.val g * conj ((b i).val.val.val g)
  have key (x : USign ε) : (ν.kTypeNormSq : ℂ)⁻¹ * ∫ k : maxCompactU ε,
      conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε = S x :=
    mean_coefficient_eq_sum_norm_sq hν hs (fun _ ↦ .rfl) b x
  have h_int (y : l.DsModule) : Integrable fun g : USign ε ↦ y.val.val g * conj (y.val.val g) := by
    simpa [Pi.mul_def] using (hg.memLp y).integrable_mul (hg.memLp y).star
  have b_norm (i : Fin (Module.finrank ℂ V)) : ‖hg.toL2 (b i)‖ = 1 := b.norm_eq_one i
  have b_int (i : Fin (Module.finrank ℂ V)) :
      l.formalDegree * ∫ g : USign ε, (b i).val.val.val g * conj ((b i).val.val.val g) = 1 := by
    simpa [b_norm] using (hg.inner_toL2_rightRegularL2 (b i) (b i) 1).symm
  have h_dim : (Module.finrank ℂ V : ℂ) = l.formalDegree * ∫ g : USign ε, S g := by
    simp [S, integral_finsetSum, h_int, mul_sum, b_int]
  intro R
  -- `ν.kTypeChar` is the mean of `weightMinors ν / ν.kTypeNormSq` under conjugation by `y ∈ K`;
  -- this mean is absorbed by the invariance of the measure under `g ↦ g⁻¹ * y`.
  have hR : R = fun g ↦ ∫ y : maxCompactU ε, S (g⁻¹ * y) ∂haarK ε :=
    funext fun g ↦ .trans integral_mul_conj_kTypeChar (by simp [← key, div_eq_inv_mul, mul_assoc])
  have S_int : Integrable S := integrable_finsetSum univ fun i _ ↦ h_int (b i)
  obtain ⟨R_int, R_eq⟩ := integral_skew_product
    (fun y : maxCompactU ε ↦ ((Measure.measurePreserving_inv _).mul_right _ y.val).map_eq)
    (S_int.comp_snd (haarK ε))
  refine ⟨by rwa [hR], Module.finrank ℂ V, by simp [hR, h_dim, R_eq], ?_, fun hm ↦ ?_⟩
  · -- For `ν = l.lowestKType` the left side of `key` is `|dsCoeff x|²`, of integral
    -- `1 / l.formalDegree`.
    rintro rfl
    have hS (x : USign ε) : S x = l.dsCoeff x * conj (l.dsCoeff x) := by
      rw [← key, integral_conj_weightMinors_lowestKType_mul_dsCoeff hg x x⁻¹]
      simp [↓dsCoeff_inv, ne_of_gt]
    exact Nat.cast_eq_one.1 (h_dim.trans (by simpa [hS] using dsCoeff_schur_orthogonality hg 1 1))
  · -- Off the cone the left side of `key` vanishes.
    by_contra h_cone
    have hS (x : USign ε) : S x = 0 := by
      rw [← key, integral_conj_weightMinors_mul_dsCoeff_eq_zero hg x x⁻¹ hν h_cone, mul_zero]
    exact hm (by simpa [hS] using h_dim)

end New.Orbital

/-!
## Orbital integrals times root products as Laurent polynomials

The idea: let D be a power of the product of `x_a - x_b` over `ε a ≠ ε b`, `l a < l b`. Then D Θ
converges and extends to a continuous class function on K. Its coefficients against the characters
of K are integers (`New.Orbital.exists_kType_multiplicity`) and square-summable, so only finitely
many are not zero.

Conventions: `ℂ[n → ℤ]` is the ring of Laurent polynomials, `P.coeff` the coefficient function,
`New.Orbital.torusEval x` evaluation at a point of the torus. `New.HCParam.rootProd l r` is the
product of `x_a - x_b` over the pairs with `r (ε a) (ε b)`, `l b < l a`. `New.Orbital.alternant ε μ`
is the alternant ∑ sgn(w) x^(μ ∘ w) over the permutations w that preserve `ε`; for injective `l`,
δ = `l.lowerCount Eq` is the exponent whose alternant is the Weyl denominator `l.rootProd Eq`.
-/

section OrbitalLaurent

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.AddMonoidAlgebra _root_.Equiv _root_.ConjAct _root_.InnerProductSpace _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.CStarRing _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.Metric _root_.Int _root_.Finset.Int

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam ε)

/-- Let `n` be nonempty, let `l = 2λ` have a large gap for `A = 10 (card n)⁵`, and let
`K = U(diag ε) ∩ U(n)`. Let `d` be a continuous class function on `K` whose value at `diag(x)` is
`D(x)^N`, with `N = 4 (card n)² + 1` and `D(x) = ((-l).rootProd Ne)(x) = ∏ (x_a - x_b)` over the
pairs with `ε a ≠ ε b` and `l a < l b` (the noncompact roots positive for `-l`). Let
`ψ g k = l.dsCoeff (g⁻¹ k g)`, where `l.dsCoeff` is the function `c_λ`. Then `g ↦ d * ψ g` on
`U(diag ε)`, with values in the continuous functions on `K` with the supremum norm, is integrable.
In particular the orbital integral of `l.dsCoeff` converges absolutely at each point of the torus
with distinct entries, where `d` is not zero. -/
lemma New.Orbital.integrable_mul_dsCoeff_conj [Nonempty n] (hg : l.HasLargeGap (10 * card n ^ 5))
    {d : C(maxCompactU ε, ℂ)} (hd : ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)))
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :)) :
    Integrable fun g : USign ε ↦ d * ψ g := by
  -- |d(k) l.dsCoeff(x⁻¹ k x)| ≤ 4^(mN) (2 / ‖x‖)^(2N), m = `#(oppositePairs ε)`, integrable as
  -- 2N > 8 (card n)² (`integral_decay_le`). The bound combines `sq_norm_mul_norm_prod_sub_le` with
  -- the decay |l.dsCoeff g| ≤ (2 / ‖g‖)^(mN) of `norm_dsCoeff_le_pow`.
  set N : ℕ := 4 * card n ^ 2 + 1
  refine ((DiscreteSeries.integral_decay_le _ .monoidHom_id (c := 2 * N) (by omega) 1).1.const_mul
    (2 ^ (#(oppositePairs ε) * N * 2))).mono' (by fun_prop)
    (.of_forall fun x ↦ (norm_le_of_nonempty _).2 fun k ↦ ?_)
  obtain ⟨y, t, rfl⟩ := exists_conj_diagTorusK k
  let u : USign ε := y⁻¹ * x
  let g : USign ε := u⁻¹ * diagTorus ε t * u
  have gap : #(oppositePairs ε) * N ≤ gapThreshold n (10 * card n ^ 5) := by
    grw [card_le_univ]
    simp only [N, gapThreshold, Fintype.card_prod]
    have card_pow (k : ℕ) : 1 ≤ card n ^ k := Nat.one_le_pow k _ Fintype.card_pos
    nlinarith [card_pow 1, card_pow 2, card_pow 3, card_pow 4]
  have minor : ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ≤
      (2 * ‖g.val.val‖) ^ #(oppositePairs ε) / (‖u.val.val‖ / 2) ^ 2 :=
    (le_div_iff₀' (by simp)).2 (sq_norm_mul_norm_prod_sub_le u t)
  have norm_u : ‖u.val.val‖ = ‖x.val.val‖ := by
    simp [u, norm_mem_unitary_mul, Unitary.mem_iff, star, ← maxCompactU.coe_inv,
      conjTranspose_nonsing_inv]
  have g_eq : x.val.val⁻¹ * (y.val.val.val * (diagTorus ε t).val.val * y.val.val.val⁻¹) *
      x.val.val = g.val.val := by simp [g, u, mul_assoc]
  suffices key : ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ^ N * ‖l.dsCoeff g.val.val‖ ≤
      ((2 ^ #(oppositePairs ε)) ^ N) ^ 2 * ((2 / ‖x.val.val‖) ^ 2) ^ N by
    simpa [g_eq, hd, hψ, pow_mul, torusEval_rootProd_noncompact hg.neg.injective, -norm_prod,
      prod_ite] using key
  calc
    _ ≤ ((2 * ‖g.val.val‖) ^ #(oppositePairs ε) / (‖u.val.val‖ / 2) ^ 2) ^ N *
        (2 / ‖g.val.val‖) ^ (#(oppositePairs ε) * N) := by
      grw [minor, DiscreteSeries.norm_dsCoeff_le_pow hg gap]
    _ = _ := by simp [norm_u, div_pow, field, mul_pow, ← pow_mul, mul_comm]

/-- Let `l` have a large gap and let the virtual characters of a straightening `s`, `ν` satisfy
Weyl's formula. With `D` the N-th power of the noncompact root product `(-l).rootProd Ne` and N = 4
(card n)² + 1, some continuous function `h` on K and multiplicities `m γ` of the K-types `ν γ`
satisfy: `h` is a class function equal to `D` times the normalised orbital integral on the torus;
its coefficient against the virtual character of γ is `∑ D_β s (-β + γ) m (-β + γ)`; `m γ = 1` at
the lowest K-type; and `m γ ≠ 0` only if `ν γ - l.lowestKType` lies in `l.rootCone`, the cone of
positive roots. -/
lemma New.Orbital.exists_classFun_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}
    (hs : IsStraightening l s ν) {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) :
    let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
    ∃ (h : C(maxCompactU ε, ℂ)) (m : (n → ℤ) → ℕ),
      (∀ (y : maxCompactU ε) (x : n → Circle), h (y * diagTorusK x * y⁻¹) = torusEval x D *
        (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))) ∧
      (∀ γ : n → ℤ, ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
          toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ))) ∧
      (∀ γ : n → ℤ, ν γ = l.lowestKType → m γ = 1) ∧
      ∀ γ : n → ℤ, m γ ≠ 0 → ν γ - l.lowestKType ∈ l.rootCone := by
  intro D
  let ψ : C(USign ε, C(maxCompactU ε, ℂ)) :=
    (mk fun p : USign ε × maxCompactU ε ↦ l.dsCoeffSmooth.val (p.1⁻¹ * p.2 * p.1)).curry
  have hψ (g : USign ε) (k : maxCompactU ε) : ψ g k = l.dsCoeff (g⁻¹ * k * g :) := rfl
  -- `D` is symmetric under the Weyl group, so it extends to a continuous class function d on K.
  obtain ⟨d, hd⟩ := hXY.exists_apply_conj_eq (D := D) hg.injective fun w hw x ↦ by
    simp [D, torusEval_rootProd_noncompact_comp hg.neg.injective hw]
  have integrable : Integrable fun g ↦ d * ψ g := integrable_mul_dsCoeff_conj l hg hd hψ
  -- The multiplicities are the formal degree times the integrals over g of ⟪χ, ψ g⟫, χ the
  -- character of `ν γ`.
  choose int_m m hm m_top m_cone using fun γ ↦ exists_kType_multiplicity (hs.isKDominant γ)
  refine ⟨l.formalDegree • ∫ g, d * ψ g, m, fun y x ↦ ?_,
    inner_virtualChar_formalDegree_smul_integral l hg.injective hXY hd hψ integrable int_m hm,
    m_top, m_cone⟩
  simp [integral_mul_dsCoeff_apply_conj l hd hψ integrable, mul_left_comm]

/-- The normalised orbital integral Θ(x) = deg ∫ ψ(g⁻¹ x g) dg, for ψ = `l.dsCoeff` and `l` with a
large gap, becomes a Laurent polynomial once its denominators are cleared; here `n` is nonempty, and
`HasLargeGap` with constant 10 (card n)⁵ means a gap of at least 500 (card n)³ + 10 (card n)⁵. Let
`D` be the N-th power of ∏ (x_a - x_b) over `ε a ≠ ε b`, `l a < l b`, with N = 4 (card n)² + 1 so
that the integral times `D` converges uniformly in x. Then `Vc D Θ`, with `Vc = l.rootProd Eq` the
Weyl denominator of K, is a Laurent polynomial `P` satisfying `New.Orbital.IsOrbitalLaurent`, namely
antisymmetry of `P` and conditions on the leading term and support of `P / D` stated via
Λ = `l.lowestKType` and δ = `l.lowerCount Eq`.

This is the first step to Harish-Chandra's formula for elliptic orbital integrals; the Laurent
polynomial `P` is computed in `Lib.DiscreteSeries.Character.FormalDegree`. -/
lemma New.Orbital.exists_laurent_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    ∃ P : ℂ[n → ℤ], IsOrbitalLaurent l ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)) P := by
  -- `D Θ` extends to a continuous class function `h` on K. Its coefficients against the characters
  -- of K are integers (Brauer's rule and `exists_kType_multiplicity`) and square-summable, so
  -- almost all vanish; by completeness `h` is a finite sum of characters, and Weyl's formula
  -- gives `P = Vc h`.
  let δ : n → ℤ := l.lowerCount Eq
  let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
  change ∃ P, IsOrbitalLaurent l D P
  have hl : l.Injective := hg.injective
  -- `X γ` is the virtual character of γ, `e i` is the character of the K-type i, and `L` maps
  -- continuous functions on K to L²(K).
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  let X : (n → ℤ) → C(maxCompactU ε, ℂ) := virtualChar ε s ν
  obtain ⟨Y, hXY⟩ := hs.exists_isWeylFamily hl
  let e (i : {μ : n → ℤ // IsKDominant ε (-l) μ}) : C(maxCompactU ε, ℂ) := X (i + δ)
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  obtain ⟨h, m, h_apply, coeff_eq, m_top, m_cone⟩ := exists_classFun_orbital_integral l hg hs hXY
  let t (γ : n → ℤ) : ℂ := s γ * m γ
  have coeff_h (γ : n → ℤ) : ⟪L (X γ), L h⟫_ℂ = D.coeff.sum fun β c ↦ c * t (-β + γ) := coeff_eq γ
  have h_class (y : maxCompactU ε) (x : n → Circle) :
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x) := by
    simpa using (h_apply y x).trans (h_apply 1 x).symm
  -- The coefficients of `h` against the `e i` are integers, as `D` has integer coefficients `Z`;
  -- so only finitely many are not zero.
  obtain ⟨Z, hZ : mapRingHom (n → ℤ) (castRingHom ℂ) Z = D⟩ := exists_int_rootProd_pow (-l) Ne _
  have orthonormal : Orthonormal ℂ (L ∘ e) := hs.orthonormal_virtualChar hl
  have finite : (Function.support fun i ↦ ⟪L (e i), L h⟫_ℂ).Finite :=
    finite_support_inner_of_int orthonormal fun i ↦
      ⟨∑ β ∈ D.coeff.support, Z.coeff β * (s (-β + (i + δ)) * m (-β + (i + δ))),
        by simp [e, coeff_h, ← hZ, t, Finsupp.sum]⟩
  -- By completeness `h = ∑ a_i e_i`.
  let a : {μ : n → ℤ // IsKDominant ε (-l) μ} →₀ ℂ :=
    Finsupp.ofSupportFinite (fun i ↦ ⟪L (e i), L h⟫_ℂ) finite
  have h_eq : h = Finsupp.linearCombination ℂ e a :=
    hXY.eq_linearCombination hl orthonormal (hs.virtualChar_mem_span hl) h_class fun _ ↦ rfl
  -- `P = ∑ a_i alternant ε (i + δ)`
  refine ⟨Finsupp.linearCombination ℂ (fun i ↦ alternant ε (i.val + δ)) a, ?_, fun x ↦ ?_, t, ?_,
    ?_, fun γ hγ ↦ ⟨ν γ + δ, ?_⟩⟩
  · -- alternants are antisymmetric
    simp +contextual [Finsupp.linearCombination_apply, IsWeylAntisymm, isWeylAntisymm_alternant _,
      mul_left_comm (a _), Finsupp.sum, mul_sum]
  · -- Weyl's formula for each character
    calc
      _ = torusEval x (l.rootProd Eq) * h (1 * diagTorusK x * 1⁻¹) := by
        rw [h_eq]
        exact hXY.torusEval_linearCombination_alternant _ a 1 x
      _ = _ := by rw [h_apply, map_mul, mul_assoc]
  · -- the coefficient of x^γ in `P` is ⟪L (X γ), L h⟫
    -- `coeff_h` must rewrite the sum before simp unfolds it
    simp [↓← coeff_h, h_eq, Finsupp.linearCombination_apply, e, X, L, hs.inner_virtualChar hl,
      Finsupp.sum, inner_sum, inner_smul_right]
  · -- the lowest K-type has multiplicity one
    simp [t, hs.apply_add_lowerCount hl hg.isKDominant_lowestKType, m_top]
  · -- the K-types that occur lie in the shifted cone
    have s_m_ne : s γ ≠ 0 ∧ m γ ≠ 0 := by simpa [t] using hγ
    simp [δ, hs.coeff_alternant hl (hν γ), m_cone, s_m_ne]

end OrbitalLaurent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.OpenOrbitIntegral
attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.formalDegree_pos _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

/-!
## The orbital integral as a Weyl character minus an off-orbit error

The level of an exponent `γ` for `o : n → ℤ` is `o ⬝ᵥ γ`.
-/

section OrbitalOpenOrbit

namespace New.Orbital

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.New.DiscreteSeries _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Filter _root_.AddMonoidAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam (n := n) ε} {h : ℕ}

omit [DecidableEq n] in
/-- For `l = 2λ` with a gap (see `HCParam.HasGap`), the weight
`-l.compactForm.lowestKType = -(λ - ρ)` is dominant for `U(n)` when the coordinates are listed with
`l` increasing: it is antitone along `l`, as `IsKDominant` asks with all signs `1`. -/
lemma isKDominant_neg_compactForm_lowestKType (hg : l.HasGap h) :
    IsKDominant 1 l (-l.compactForm.lowestKType) := by
  simpa [lowestKType_neg hg.signs_one] using hg.signs_one.neg.isKDominant_lowestKType

/-- The orbital integral as an integral over `G = U(diag ε)`: let `l = 2λ` have gap `h` (distinct
entries congruent to `card n - 1` mod 2, with `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`), and let `x`
lie on the torus with `A = J x` accretive (`J = diag ε`). If the integrand
`m_{-(λ-ρ)}(gᴴ J g) / m_{-(λ+ρ)}(gᴴ A g)` is integrable, then `σ ∫_G c_λ(g⁻¹ x g) dg` equals its
integral over `G`. Here `ρ` is the half sum of roots positive for `l`, `m_w = weightMinors w` is the
product of principal minors of weight `w`, `c_λ = l.dsCoeff` is `g ↦ Ξ(a, a⁻¹g)` with `a` the
block-diagonal part of `g` and `Ξ` the normalised integral `flenstedJensen`, and
`σ = m_{-(λ-ρ) - Λ}(J)` with `Λ = l.lowestKType = λ + ρ - 2ρ_c`. -/
lemma sign_mul_orbital_eq_integral_weightMinors_div (hg : l.HasGap h) (x : n → Circle)
    (hA : (signMatrix ε * diagTorus ε x).IsAccretive)
    (h_int : Integrable fun g : USign ε ↦
      weightMinors (-l.compactForm.lowestKType) ((g : Matrix n n ℂ)ᴴ * signMatrix ε * g) /
        weightMinors (-paramAddRho l) ((g : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * g)) :
    weightMinors (-l.compactForm.lowestKType - l.lowestKType) (signMatrix ε) *
        ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) =
      ∫ g : USign ε,
        weightMinors (-l.compactForm.lowestKType) ((g : Matrix n n ℂ)ᴴ * signMatrix ε * g) /
          weightMinors (-paramAddRho l)
            ((g : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * g) := by
  -- Expand `dsCoeff` as an integral over `K` and absorb `k` into `g` by invariance.
  let F (y : Matrix n n ℂ) : ℂ :=
    weightMinors (-l.compactForm.lowestKType) (yᴴ * signMatrix ε * y) /
      weightMinors (-paramAddRho l) (yᴴ * (signMatrix ε * diagTorus ε x) * y)
  let w (k : maxCompactU ε) : ℂ :=
    ofReal (‖weightMinors l.lowestKType k‖ ^ 2 / l.lowestKType.kTypeNormSq)
  have expand (g : USign ε) :
      weightMinors (-l.compactForm.lowestKType - l.lowestKType) (signMatrix ε) *
        l.dsCoeff (g⁻¹ * diagTorus ε x * g :) = ∫ k, w k * F (g * k : USign ε) ∂haarK ε := by
    have h_acc : ((signMatrix ε)⁻¹ * (g⁻¹ * diagTorus ε x * g :)).IsAccretive := by
      simpa [mul_assoc, U.inv_coe_eq_mul_conjTranspose_mul, IsHermitianInvolution.det_ne_zero] using
        hA.conjTranspose_mul_mul (k := g) (GeneralLinearGroup.det_ne_zero _)
    -- `dsCoeff` may be computed with any block diagonal `a` (here `J`) making `a⁻¹ * g` accretive
    rw [dsCoeff_eq_flenstedJensen hg (mem_blockDiagAlg_iff_commute.2 rfl) h_acc, flenstedJensen,
      ← integral_div, ← integral_const_mul]
    congr with k
    -- the numerator of `F (g * k)` is constant, as `(g * k)ᴴ J (g * k) = J`
    simp only [w, F, mem_U.1 (g * k).2]
    push_cast
    simp [U.inv_coe_eq_mul_conjTranspose_mul, mul_assoc, signMatrix, field, mul_conj', zpow_sub₀,
      prod_eq_zero_iff,
      GeneralLinearGroup.det_ne_zero]
  calc _ = ∫ g : USign ε, ∫ k, w k * F (g * k : USign ε) ∂haarK ε := by
        simp_rw [← integral_const_mul, expand]
    -- exchange the integrals; right translation by `k` preserves the measure of `G`
    _ = ∫ k, ∫ g : USign ε, w k * F g ∂volume ∂haarK ε :=
        integral_integral_skew_product (T := fun (k : maxCompactU ε) (g : USign ε) ↦ g * k)
          (f := fun z ↦ w z.1 * F z.2) (fun k ↦ map_mul_right_eq_self _ k.1)
          ((integrable_of_compactSpace (f := w)
            (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))).mul_prod h_int)
    -- `w` has integral one
    _ = ∫ g : USign ε, F g := by
        simp [-ofReal_pow, w, integral_complex_ofReal, (kTypeNormSq_pos _).ne',
          integral_const_mul, integral_mul_const, integral_div]

/-- Schur orthogonality for the coefficient `m_Λ = weightMinors Λ` on `U(n)`, where `l` has gap `h`
and `Λ = l.compactForm.lowestKType = λ - ρ` (`l.compactForm` is `l` with all signs `1`; this is not
the `Λ` of `dsCoeff`): for invertible `a` the integral of `m_Λ(u⁻¹ a) m_Λ(u)` is `N m_Λ(a)`, with
`N = ∫ |m_Λ(u)|² du` the number `Λ.kTypeNormSq`. -/
lemma integral_weightMinors_inv_mul_mul_weightMinors (hg : l.HasGap h) (a : Matrix n n ℂ)
    (ha : a.det ≠ 0) :
    ∫ u : maxCompactU (1 : n → ℤˣ),
        weightMinors l.compactForm.lowestKType ((u : Matrix n n ℂ)⁻¹ * a) *
          weightMinors l.compactForm.lowestKType (u : Matrix n n ℂ) ∂haarK 1 =
      l.compactForm.lowestKType.kTypeNormSq * weightMinors l.compactForm.lowestKType a := by
  have dom := isKDominant_neg_compactForm_lowestKType hg
  -- the function `g ↦ m_{-Λ}(a⁻¹ g)` is holomorphic of weight `-Λ`
  have h_hol : IsHolOfWeight 1 l (fun _ : Unit ↦ -l.compactForm.lowestKType)
      (fun g : Unit → USign 1 ↦ ∏ τ, weightMinors (-l.compactForm.lowestKType) (a⁻¹ * g τ)) 1 :=
    isHolOfWeight_weightMinors hg.injective a⁻¹ (fun _ ↦ dom) (by simpa)
  simpa [-ofReal_pow, weightMinors_unitary_inv, kTypeNormSq, weightMinors_neg, ha,
    GeneralLinearGroup.det_ne_zero, Matrix.mul_inv_rev] using
    h_hol.integral_mul_conj_weightMinors hg.injective dom h_hol.continuous

/-- Let `l = 2λ` have gap `h` (distinct entries congruent to `card n - 1` mod 2, with
`|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`), and let `x` be on the torus with `A = J x` accretive
(`J = diag ε`). Then the integral of `m_{-(λ-ρ)}(kᴴ J k) / m_{-(λ+ρ)}(kᴴ A k)` over `U(n)` (Haar
measure `haarK 1` of mass one) is `N · χ(x)`, where `χ` is the character of highest weight `λ - ρ`
and `N = ∫ |m_{λ-ρ}(k)|² dk` over `U(n)`. Here `m_w = weightMinors w` is the product over integers
`t` of the principal minor on `{i | t ≤ w i}`, each factor with `t ≤ 0` divided by the
determinant. -/
lemma kTypeNormSq_mul_kTypeChar_eq_integral (hg : l.HasGap h) (x : n → Circle)
    (hA : (signMatrix ε * diagTorus ε x).IsAccretive) :
    l.compactForm.lowestKType.kTypeNormSq * l.compactForm.lowestKType.kTypeChar (diagTorusK x) =
      ∫ k : maxCompactU (1 : n → ℤˣ),
        weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k) /
          weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * (signMatrix ε * diagTorus ε x) * k)
        ∂haarK 1 := by
  -- Write the minors in `kTypeChar` as Flensted-Jensen integrals `∫ Φ (y, k) dk / N`.
  let K : Subgroup (USign (1 : n → ℤˣ)) := maxCompactU 1
  set Λ : HCParam (1 : n → ℤˣ) := l.compactForm.lowestKType
  set A : Matrix n n ℂ := signMatrix ε * diagTorus ε x
  let Φ (z : K × K) : ℂ :=
    weightMinors Λ (z.1⁻¹ * (signMatrix ε)⁻¹ * z.1 * z.2) * starRingEnd ℂ (weightMinors Λ z.2) /
      weightMinors (-paramAddRho l) ((z.2 : Matrix n n ℂ)ᴴ * (z.1⁻¹ * A * z.1) * z.2)
  have Φ_int : Integrable Φ ((haarK 1).prod (haarK 1)) := integrable_of_compactSpace <| by
    fun_prop (disch := simp (disch := simp [*, GeneralLinearGroup.det_ne_zero]) [A,
      maxCompactU.coe_inv, GeneralLinearGroup.det_ne_zero, IsHermitianInvolution.det_ne_zero])
  have expand (y : K) :
      weightMinors Λ (y⁻¹ * diagTorusK x * y).1 = (∫ k, Φ (y, k) ∂haarK 1) / Λ.kTypeNormSq := by
    -- split `y⁻¹ x y = a * z` with `a = y⁻¹ J⁻¹ y` and `z = y⁻¹ A y` accretive
    let a : Matrix n n ℂ := y⁻¹ * (signMatrix ε)⁻¹ * y
    have split : a⁻¹ * ((y⁻¹ * diagTorusK x * y : K) : Matrix n n ℂ) = y⁻¹ * A * y := by
      simp [a, A, diagTorus, mul_assoc, Matrix.mul_inv_rev, IsHermitianInvolution.det_ne_zero]
    have h_acc : (a⁻¹ * ((y⁻¹ * diagTorusK x * y : K) : Matrix n n ℂ)).IsAccretive := by
      rw [split]
      simp [maxCompactU.coe_inv, hA, GeneralLinearGroup.det_ne_zero]
    rw [← dsCoeff_of_mem_maxCompactU hg.signs_one (Subtype.prop _),
      dsCoeff_eq_flenstedJensen hg.signs_one (by simp) h_acc, split, flenstedJensen]
  -- After the substitution `(y, k) = (v * u, u⁻¹)` the denominator no longer depends on `u`,
  -- and the integral over `u` is a Schur orthogonality relation.
  have inner (v : K) : ∫ u, Φ (v * u, u⁻¹) ∂haarK 1 = Λ.kTypeNormSq *
      (weightMinors (-Λ) ((v : Matrix n n ℂ)ᴴ * signMatrix ε * v) /
        weightMinors (-paramAddRho l) ((v : Matrix n n ℂ)ᴴ * A * v)) := by
    let a : Matrix n n ℂ := (v : Matrix n n ℂ)⁻¹ * (signMatrix ε)⁻¹ * v
    have h_Φ (u : K) : Φ (v * u, u⁻¹) = weightMinors Λ ((u : Matrix n n ℂ)⁻¹ * a) *
        weightMinors Λ u / weightMinors (-paramAddRho l) ((v : Matrix n n ℂ)ᴴ * A * v) := by
      simp [Φ, a, weightMinors_unitary_inv, mul_assoc, ↓← maxCompactU.coe_inv,
        GeneralLinearGroup.det_ne_zero, Matrix.mul_inv_rev]
    simp [h_Φ, Λ, integral_weightMinors_inv_mul_mul_weightMinors hg, integral_div, a, mul_assoc,
      weightMinors_neg, mul_div_assoc (ofReal _), GeneralLinearGroup.det_ne_zero,
      IsHermitianInvolution.det_ne_zero, Matrix.mul_inv_rev, ↓← maxCompactU.coe_inv]
  -- the substitution is a shear followed by a swap, so it preserves the product measure
  have swap :
      ∫ y, ∫ k, Φ (y, k) ∂haarK 1 ∂haarK 1 = ∫ v, ∫ u, Φ (v * u, u⁻¹) ∂haarK 1 ∂haarK 1 :=
    (integral_integral Φ_int).trans (((measurePreserving_mul_prod_inv (haarK 1) (haarK 1)).comp
      Measure.measurePreserving_swap).fubini Φ_int).2.symm
  simp only [HCParam.kTypeChar, ContinuousMap.coe_mk, expand, integral_div, swap, inner]
  -- cancel the squared norm `N` from `N * ((N * ∫ …) / N / N)`
  have hN : (Λ.kTypeNormSq : ℂ) ≠ 0 := by simp [(kTypeNormSq_pos _).ne']
  rw [integral_const_mul, mul_div_cancel_left₀ _ hN, mul_div_cancel₀ _ hN]

/-- For injective `l`, a weight `w` antitone along `l` (`IsKDominant 1 l w`), an invertible `b`
upper triangular for `l`, and invertible `y`, `M`: replacing `y` by `y b` multiplies
`m_w(yᴴ M y)` by `|∏ k, b k k ^ w k| ^ 2`, where `m_w = weightMinors w`. -/
lemma weightMinors_conjTranspose_mul_mul_borel (hl : l.Injective) {w : n → ℤ}
    (hw : IsKDominant 1 l w) (y : GL n ℂ) {b M : Matrix n n ℂ} (hb : IsBorelMatrix l b)
    (hM_det : M.det ≠ 0) :
    weightMinors w (((y : Matrix n n ℂ) * b)ᴴ * M * (y * b)) =
      ‖diagChar w b‖ ^ 2 * weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) := by
  have hb' : IsBorelMatrix (-l) bᴴ := by simp_all [IsBorelMatrix, BlockTriangular]
  have h_conj : diagChar w bᴴ * diagChar w b = ‖diagChar w b‖ ^ 2 := by
    simp [diagChar, ↓← conj_mul']
  calc _ = diagChar w bᴴ * (weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) * diagChar w b) := by
        simp [mul_assoc bᴴ, ← mul_assoc _ (y : Matrix n n ℂ), hb, hb', hM_det, hb.2,
          GeneralLinearGroup.det_ne_zero, hw.weightMinors_oppBorel_mul (ε := 1) hl,
          hw.weightMinors_mul_borel (ε := 1) hl]
    _ = _ := by linear_combination weightMinors w ((y : Matrix n n ℂ)ᴴ * M * y) * h_conj

/-- For injective `l` and invertible `b` upper triangular for `l`, the quotient of
`diagChar w b = ∏ k, b k k ^ w k` at the weights `-l.compactForm.lowestKType` and `-paramAddRho l`
(these are `-(λ - ρ)` and `-(λ + ρ)` for a parameter `l = 2λ`) is its value at
`twoRho l ⊤ = 2ρ`, the sum of the roots that are positive for `l`. -/
lemma diagChar_div_diagChar_eq_twoRho (hl : l.Injective) {b : Matrix n n ℂ}
    (hb : IsBorelMatrix l b) :
    diagChar (-l.compactForm.lowestKType) b / diagChar (-paramAddRho l) b =
      diagChar (twoRho l ⊤) b := by
  simp only [diagChar, ← prod_div_distrib, ← zpow_sub₀ (hb.diag_ne_zero hl _)]
  simp [HCParam.lowestKType, twoRho, paramAddRho]

attribute [local fun_prop] AnalyticAt.fun_zpow

/-- For every parameter `l` and natural number `h` there is `r > 0` such that every unitary matrix
`k` outside the open orbit `openOrbit ε l` has an entry `k i j` between opposite signs
(`ε i ≠ ε j`) with `r |weightMinors (-Λ) (kᴴ J k)| < |k i j| ^ (2 h)`. Here `J = signMatrix ε` and
`Λ = l.compactForm.lowestKType`, so that the minor is the numerator of the integrand of
`offOrbitIntegral`. -/
lemma exists_entry_large_outside_orbit (l : HCParam (n := n) ε) (h : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : USign (1 : n → ℤˣ), (k : Matrix n n ℂ) ∉ openOrbit ε l →
      ∃ i j : n, ε i ≠ ε j ∧
        r * ‖weightMinors (-l.compactForm.lowestKType) ((k : Matrix n n ℂ)ᴴ * signMatrix ε * k)‖ <
          ‖(k : Matrix n n ℂ) i j‖ ^ (2 * h) := by
  have compact : IsCompact {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε l}ᶜ :=
    ((isOpen_openOrbit ε l).preimage (by fun_prop)).isClosed_compl.isCompact
  -- the strict inequality holds for `(r, k')` near `(0, k)`, so by compactness for small `r > 0`
  refine (compact.eventually_forall_of_forall_eventually fun k hk ↦ ?_).exists_gt (a := 0)
  -- a unitary matrix with no nonzero entry between opposite signs lies in `G`, hence in `G B`
  obtain ⟨i, j, hij, hne⟩ : ∃ i j : n, ε i ≠ ε j ∧ (k : Matrix n n ℂ) i j ≠ 0 := by
    by_contra! h_block
    rw [← mem_blockDiagAlg, mem_blockDiagAlg_iff_commute] at h_block
    have h_unitary : (k : Matrix n n ℂ)ᴴ * k = 1 := by simpa [U] using k.prop
    exact hk ⟨⟨k, by simp [U, h_block.right_comm, h_unitary]⟩, 1,
      by simp [IsBorelMatrix, blockTriangular_one]⟩
  -- at `r = 0` the left side vanishes and the right side does not
  refine (ContinuousAt.eventually_lt ?_ (by fun_prop) (by simp [hne])).mono
    fun _ h_lt ↦ ⟨i, j, hij, h_lt⟩
  fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero, IsHermitianInvolution.det_ne_zero])

end New.Orbital

end OrbitalOpenOrbit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Character.FormalDegree
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FockDualPair.centredParam _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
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

/-- Rearrangement with a gain: if `o` strictly reverses the order of `b`, then permuting `b` by `w`
raises `o ⬝ᵥ b` by at least `|b i - b (w i)|`, for every `i`. -/
theorem dotProduct_add_gain_le_comp_perm (o b : n → ℤ) (ho : ∀ i j : n, b j < b i → o i < o j)
    (w : Perm n) (i : n) : o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ b ∘ w := by
  -- Moving `o i` by `± 1` keeps `o` antivarying with `b`, so the rearrangement inequality applies
  -- to the moved vector; the extra terms give `± (b i - b (w i))`.
  have rearr (c : ℤ) (hc : c = 1 ∨ c = -1) :
      (o + Pi.single i c) ⬝ᵥ b ≤ (o + Pi.single i c) ⬝ᵥ b ∘ w :=
    Antivary.sum_mul_le_sum_mul_comp_perm fun x y hxy ↦ by grind [ho y x hxy, Pi.add_apply]
  have up : o ⬝ᵥ b + b i ≤ o ⬝ᵥ b ∘ w + b (w i) := by simpa using rearr 1 (.inl rfl)
  have down : o ⬝ᵥ b + -b i ≤ o ⬝ᵥ b ∘ w + -b (w i) := by simpa using rearr (-1) (.inr rfl)
  grind

/-- Antisymmetrising the alternant over the Weyl group of `K` (the permutations that fix the signs
`ε`) gives the alternant over all permutations, as many times as that group has elements. -/
lemma sum_sign_mul_eval_alternant (ε : n → ℤˣ) (κ : n → ℤ) (x : n → Circle) :
    ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ) =
      #{σ : Perm n | ε ∘ σ = ε} * torusEval x (alternant 1 κ) := by
  -- Each `w` contributes `w.sign` times the determinant of `(x a ^ κ (w b))`, which is the
  -- determinant of `(x a ^ κ b)`.
  have det_eq (w : Perm n) :
      ∑ τ : Perm n, (w.sign : ℂ) * (τ.sign * ∏ a, (x (τ a) : ℂ) ^ κ (w a)) =
        torusEval x (alternant 1 κ) := by
    simpa [alternant, torusEval, det_apply', mul_sum] using
      (det_permute' w⁻¹ (of fun a b : n ↦ (x a : ℂ) ^ κ (w b))).symm.trans (det_transpose _).symm
  calc ∑ τ : Perm n, τ.sign * torusEval (x ∘ τ) (alternant ε κ)
      = ∑ w ∈ {w : Perm n | ε ∘ w = ε},
          ∑ τ : Perm n, (w.sign : ℂ) * (τ.sign * ∏ a, (x (τ a) : ℂ) ^ κ (w a)) := by
        rw [sum_comm]
        simp [alternant, torusEval, mul_sum, ← sum_filter, mul_left_comm]
    _ = _ := by simp [det_eq]

/-- Here the level of an exponent is its dot product with `o = (-l).compactForm.lowerCount Eq`, the
vector that counts the larger entries of `l`. `l.rootProd r` is the Laurent polynomial ∏ (x_a − x_b)
over the pairs with `r (ε a) (ε b)` and `l b < l a`, and `(-l).lowerCount r a` counts the `b` with
`r (ε a) (ε b)` and `l a < l b`; `compactForm` is `l` with all signs set to 1, so there the
condition is `r 1 1`. For `N = 4 n²` and an exponent `γ` of
`l.compactForm.rootProd r * l.rootProd Ne ^ N`, the level of `(-l).compactForm.lowerCount r + N •
(-l).lowerCount Ne` is less than that of `γ` plus `500 n³ + 10 n⁵`. -/
lemma lowerCount_dotProduct_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} (l : HCParam ε)
    (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * l.rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        ((-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ γ + (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
  set N : ℕ := 4 * card n ^ 2 with hN
  set o : n → ℤ := (-l).compactForm.lowerCount Eq
  -- The product is a polynomial, so its exponent `γ` is nonnegative.
  have h_mem : (Multiplicative.ofAdd (l.compactForm.lowerCount r + N • l.lowerCount Ne),
      l.compactForm.rootProd r * l.rootProd Ne ^ N) ∈ leadingMonomials l := by
    rw [ofAdd_add, ofAdd_nsmul, ← Prod.mk_mul_mk, ← Prod.pow_mk]
    exact mul_mem (rootProd_mem_leadingMonomials l.compactForm r l fun _ _ h_lt ↦ h_lt)
      (pow_mem (rootProd_mem_leadingMonomials l Ne l fun _ _ h_lt ↦ h_lt) N)
  have γ_nonneg : 0 ≤ γ := (((mem_leadingMonomials_iff l).1 h_mem).2 γ hγ).left
  have h_right : 0 ≤ o ⬝ᵥ γ := dotProduct_nonneg_of_nonneg (lowerCount_nonneg _ Eq) γ_nonneg
  -- On the left every count is at most `n`, so the level is at most `n³ (1 + N)`.
  set c : ℤ := (card n : ℤ)
  have c_pos : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have h_entry (a : n) :
      o a * ((-l).compactForm.lowerCount r a + N * (-l).lowerCount Ne a) ≤ c * (c + N * c) := by
    have compact_nonneg : 0 ≤ (-l).compactForm.lowerCount r a := lowerCount_nonneg _ r a
    have noncompact_nonneg : 0 ≤ (-l).lowerCount Ne a := lowerCount_nonneg _ Ne a
    gcongr <;> apply lowerCount_le_card
  calc o ⬝ᵥ ((-l).compactForm.lowerCount r + N • (-l).lowerCount Ne)
      ≤ ∑ _a : n, c * (c + N * c) := sum_le_sum fun a _ ↦ by simpa using h_entry a
    _ = c ^ 3 + 4 * c ^ 5 := by simp [c, hN]; ring
    _ < o ⬝ᵥ γ + (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
      push_cast
      linarith [pow_pos c_pos 3, pow_pos c_pos 5]

/-- Let `o` strictly reverse and `b` strictly keep the order of the injective parameter `l`. Let
`P = D ^ k · t` with `D = (-l).rootProd Ne`, where `t` is a formal series with `t a = 1` and each
exponent of `t` occurs in `alternant ε μ` for some `μ` with `μ - a` in the positive root cone of `l`
(`IsConeSeriesMultiple`). Let `δ = (-l).lowerCount Ne` be the exponent of the highest-level term of
`D` and suppose `a + k • δ = b`; then `P` has coefficient `1` at `b`, and for every exponent `γ` of
`P` some permutation `w` with `ε ∘ w = ε` gives `o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b`. -/
lemma coeff_top_of_isConeSeriesMultiple {ε : n → ℤˣ} {l : HCParam ε} {o a b : n → ℤ} {k : ℕ}
    {P : ℂ[n → ℤ]} (hl : l.Injective) (ho : ∀ i j : n, l j < l i → o i < o j)
    (hb : ∀ i j : n, l j < l i → b j < b i) (hP : IsConeSeriesMultiple l a ((-l).rootProd Ne ^ k) P)
    (hab : a + k • (-l).lowerCount Ne = b) :
    P.coeff b = 1 ∧ ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ b := by
  obtain ⟨t, coeff_P, t_a, ht⟩ := hP
  set D : ℂ[n → ℤ] := (-l).rootProd Ne
  set δ : n → ℤ := (-l).lowerCount Ne
  simp_rw [coeff_P]
  have h_mem : (Multiplicative.ofAdd (k • δ), D ^ k) ∈ leadingMonomials o :=
    pow_mem (rootProd_mem_leadingMonomials (-l) Ne o fun i j h_lt ↦ ho j i (by simpa using h_lt)) k
  obtain ⟨coeff_top, level_lt⟩ := (mem_leadingMonomials_iff o).1 h_mem
  -- A non-zero term has `(-β + γ) ∘ w ∈ a + l.rootCone`, and `β ∘ w` is again an exponent of
  -- `D ^ k`.
  have exists_perm_level_le (γ β : n → ℤ) (hc : (D ^ k).coeff β * t (-β + γ) ≠ 0) :
      ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w + (if β ∘ w = k • δ then 0 else 1) ≤ o ⬝ᵥ b := by
    obtain ⟨μ, μ_alt, μ_cone⟩ := ht (-β + γ) (right_ne_zero_of_mul hc)
    obtain ⟨w, hw, rfl⟩ : ∃ w : Perm n, ε = ε ∘ w ∧ μ = (-β + γ) ∘ w := by
      -- The alternant of `μ` has a term at `-β + γ`; invert its permutation.
      rw [alternant_apply] at μ_alt
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero μ_alt
      obtain ⟨v_fixes, v_eq⟩ : ε ∘ v = ε ∧ μ ∘ v = -β + γ := by simp_all
      exact ⟨v.symm, (v.eq_comp_symm _ _).2 v_fixes, (v.eq_comp_symm _ _).2 v_eq⟩
    have cone_le : o ⬝ᵥ γ ∘ w ≤ o ⬝ᵥ β ∘ w + o ⬝ᵥ a := by
      simpa [Pi.add_comp, Pi.neg_comp] using μ_cone o ho
    have invariant : (D ^ k).coeff (β ∘ w) = 1 * (D ^ k).coeff β := by
      refine (torusEval_comp_eq_mul_iff w).mp ?_ β
      simp [D, torusEval_rootProd_noncompact_comp (l := -l) (neg_injective.comp hl) hw.symm]
    have top_or_lt : β ∘ w = k • δ ∨ o ⬝ᵥ β ∘ w < o ⬝ᵥ k • δ :=
      (level_lt _ (by simpa [invariant] using left_ne_zero_of_mul hc)).2
    -- Add `cone_le` to the level bound for `β ∘ w`, which is strict unless `β ∘ w = k • δ`.
    exact ⟨w, hw.symm, by grind [dotProduct_add]⟩
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · -- At `γ = b` only `β = k • δ` contributes: `o ⬝ᵥ b ∘ w ≤ o ⬝ᵥ b` forces `w = 1`.
    have only_top (β : n → ℤ) (hβ : β ≠ k • δ) : (D ^ k).coeff β * t (-β + b) = 0 := by
      by_contra hc
      obtain ⟨w, -, le⟩ := exists_perm_level_le b β hc
      -- As `l` is injective, `b` has exactly the order of `l`.
      have lt_iff (i j : n) : b j < b i ↔ l j < l i := by
        have : l i < l j → b i < b j := hb j i
        grind [hl.eq_iff (a := i) (b := j)]
      have b_inj : b.Injective := fun i j h_eq ↦ hl (by grind [lt_iff i j, lt_iff j i])
      have o_anti (i j : n) (h_lt : b j < b i) : o i < o j := ho i j ((lt_iff i j).1 h_lt)
      obtain rfl : w = 1 := Perm.ext fun i ↦ b_inj <| by
        grind [dotProduct_add_gain_le_comp_perm o b o_anti w i, Perm.one_apply]
      rw [Perm.coe_one, Function.comp_id, Function.comp_id, ite_eq_right hβ] at le
      lia
    calc ((D ^ k).coeff.sum fun β d ↦ d * t (-β + b))
        = (D ^ k).coeff (k • δ) * t (-(k • δ) + b) :=
          sum_eq_single (k • δ) (fun β _ hβ ↦ only_top β hβ) (by simp +contextual)
      _ = 1 := by rw [coeff_top, one_mul, ← hab, add_comm a, neg_add_cancel_left, t_a]
  · obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hγ
    exact (exists_perm_level_le γ β hβ).imp fun w hw ↦ by grind

/-- The product of the compact roots that are positive for `l` times that of the noncompact ones is
the product of all positive roots, which is the Weyl denominator of the compact form. -/
lemma prod_compact_mul_prod_noncompact {ε : n → ℤˣ} (l : HCParam ε) :
    l.rootProd Eq * l.rootProd Ne = l.compactForm.rootProd Eq := by
  simp only [rootProd, prod_filter, ← prod_mul_distrib, Pi.one_apply]
  -- Each pair is either compact or noncompact.
  congr! 2 with a - b
  grind

/-- If `l` has a gap (so that its entries are distinct), then reversing the order of `l` multiplies
the product of the noncompact positive roots by `-1` to the power `#(oppositePairs ε)`, which is
their number. -/
lemma prod_noncompact_neg {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) :
    (-l).rootProd Ne = ((-1) ^ #(oppositePairs ε) : ℂ) • l.rootProd Ne := by
  refine eq_of_torusEval_eq fun x ↦ ?_
  have sign_eq : (∏ p ∈ oppositePairs ε, if (-l) p.2 < (-l) p.1 then (1 : ℂ) else -1) =
      (-1) ^ #(oppositePairs ε) * ∏ p ∈ oppositePairs ε, if l p.2 < l p.1 then (1 : ℂ) else -1 := by
    rw [← prod_neg]
    exact prod_congr rfl fun p hp ↦ by
      grind [oppositePairs, Pi.neg_apply, hgap.injective.eq_iff (a := p.1) (b := p.2)]
  rw [map_smul, smul_eq_mul, torusEval_rootProd_noncompact hgap.neg.injective,
    torusEval_rootProd_noncompact hgap.injective, sign_eq, mul_assoc]

omit [DecidableEq n] in
/-- The exponent `lowestKType + lowerCount Eq` in Weyl's formula for the lowest `K`-type, for any
signs `ε'` (`toHCParam ε' l` is `l` regarded for these signs), is
`paramAddRho l + (toHCParam 1 (-l)).lowerCount Eq`, a vector independent of the signs
(`paramAddRho l` is `λ + ρ`), minus the count of the negative noncompact roots. -/
lemma lowestKType_add_lowerCount_eq (ε' : n → ℤˣ) (l : n → ℤ) :
    (toHCParam ε' l).lowestKType + (toHCParam ε' l).lowerCount Eq =
      paramAddRho l + (toHCParam 1 (-l)).lowerCount Eq - (-toHCParam ε' l).lowerCount Ne := by
  funext a
  have split : #{b : n | l a < l b} =
      #{b : n | ε' a = ε' b ∧ l a < l b} + #{b : n | ε' a ≠ ε' b ∧ l a < l b} := by
    simpa only [filter_filter, and_comm] using
      (card_filter_add_card_filter_not (s := {b : n | l a < l b}) (fun b ↦ ε' a = ε' b)).symm
  simp only [Pi.add_apply, Pi.sub_apply, lowestKType, twoRho, lowerCount, Pi.one_apply, true_and,
    Pi.neg_apply, neg_lt_neg_iff, split]
  grind

/-- Let `o` strictly reverse the order of `κ`, let entries of `κ` at indices of different sign `ε`
be at least `h` apart, and let `m < o ⬝ᵥ κ + o ⬝ᵥ β + h` for every exponent `β` of `Q`. Then the
products of `Q` with the alternants of `κ` over all permutations and over those that fix the signs
`ε` have the same coefficients up to level `m`. -/
lemma coeff_mul_alternant_of_level_le {ε : n → ℤˣ} {o κ : n → ℤ} {h m : ℤ} {Q : ℂ[n → ℤ]}
    (ho : ∀ i j : n, κ j < κ i → o i < o j) (gap : ∀ i j : n, ε i ≠ ε j → h ≤ |κ i - κ j|)
    (level : ∀ β : n → ℤ, Q.coeff β ≠ 0 → m < o ⬝ᵥ κ + o ⬝ᵥ β + h) (γ : n → ℤ) (hγ : o ⬝ᵥ γ ≤ m) :
    (Q * alternant 1 κ).coeff γ = (Q * alternant ε κ).coeff γ := by
  -- A permutation `v` that moves a sign raises the level of `κ` by at least `h`, which `level`
  -- excludes.
  have fixes (β : n → ℤ) (hβ : Q.coeff β ≠ 0) (v : Perm n) (hv : κ ∘ v = -β + γ) :
      ε ∘ v = ε := by
    funext i
    by_contra ne
    have gain : o ⬝ᵥ κ + |κ i - κ (v i)| ≤ o ⬝ᵥ κ ∘ v :=
      dotProduct_add_gain_le_comp_perm o κ ho v i
    rw [hv, dotProduct_add, dotProduct_neg] at gain
    linarith [level β hβ, gap i (v i) (Ne.symm ne)]
  simp only [coeff_mul_apply_left, alternant_apply, Finsupp.sum]
  refine sum_congr rfl fun β hβ ↦ congrArg _ (sum_congr rfl fun v _ ↦ if_congr ?_ rfl rfl)
  simpa using fixes β (Finsupp.mem_support_iff.1 hβ) v

/-- Let `P` and `Q` be antisymmetric under the Weyl group of `K`, and let each of their exponents
have a Weyl conjugate of level at most `m`. If `P` and `c • Q` agree up to level `m`, they are
equal. -/
lemma eq_smul_of_coeff_eq_of_level_le {ε : n → ℤˣ} {o : n → ℤ} {m : ℤ} {c : ℂ} {P Q : ℂ[n → ℤ]}
    (P_anti : IsWeylAntisymm ε P.coeff) (Q_anti : IsWeylAntisymm ε Q.coeff)
    (P_low : ∀ γ : n → ℤ, P.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (Q_low : ∀ γ : n → ℤ, Q.coeff γ ≠ 0 → ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m)
    (h_low : ∀ γ : n → ℤ, o ⬝ᵥ γ ≤ m → P.coeff γ = c * Q.coeff γ) : P = c • Q := by
  ext γ
  by_contra ne
  obtain ⟨w, hw, low_w⟩ : ∃ w : Perm n, ε ∘ w = ε ∧ o ⬝ᵥ γ ∘ w ≤ m :=
    if P_γ : P.coeff γ = 0 then Q_low γ fun Q_γ ↦ ne (by simp [P_γ, Q_γ]) else P_low γ P_γ
  have conj_eq : w.sign * P.coeff γ = c * (w.sign * Q.coeff γ) := by
    rw [← P_anti w hw γ, ← Q_anti w hw γ, h_low _ low_w]
  exact ne (by simpa [mul_left_comm c] using conj_eq)

omit [DecidableEq n] in
/-- The number of entries of `l` above `l i` strictly reverses the order of `l`. -/
lemma lowerCount_neg_compactForm_lt {ε : n → ℤˣ} (l : HCParam ε) {i j : n} (h_lt : l j < l i) :
    (-l).compactForm.lowerCount Eq i < (-l).compactForm.lowerCount Eq j := by
  have h_ssubset : ({a : n | l i < l a} : Finset n) ⊂ ({a : n | l j < l a} : Finset n) :=
    (ssubset_iff_of_subset (by grind)).2 ⟨i, by simpa using h_lt, by simp⟩
  simpa [lowerCount] using card_lt_card h_ssubset

/-- The exponent `κ` of the numerator in Weyl's character formula for the compact form of `l`. It
is `paramAddRho l` plus the vector that counts, at `i`, the entries of `l` above `l i`. -/
def numeratorExponent {ε : n → ℤˣ} (l : HCParam ε) : n → ℤ :=
  paramAddRho l + (-l).compactForm.lowerCount Eq

omit [DecidableEq n] in
/-- The exponent of Weyl's numerator is `(l + n - 1) / 2`. -/
lemma two_mul_numeratorExponent {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h) (a : n) :
    l a + card n - 1 = 2 * numeratorExponent l a := by
  have count : (#{b : n | l b < l a} : ℤ) + #{b : n | l a < l b} + 1 = card n :=
    mod_cast card_lt_add_card_gt_add_one hgap.injective a
  have h_two := two_mul_paramAddRho hgap a
  simp [numeratorExponent, lowerCount, twoRho] at h_two ⊢
  lia

/-- Weyl's character formula for the compact form of `l`: the Weyl denominator times the character
of the lowest `K`-type is the full alternant of `numeratorExponent l`. -/
lemma torusEval_rootProd_mul_kTypeChar {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε} (hgap : l.HasGap h)
    (x : n → Circle) :
    torusEval x (l.compactForm.rootProd Eq) * l.compactForm.lowestKType.kTypeChar (diagTorusK x) =
      torusEval x (alternant 1 (numeratorExponent l)) := by
  -- The compact form has no noncompact roots.
  have exponent : l.compactForm.lowestKType + l.compactForm.lowerCount Eq = numeratorExponent l :=
    (lowestKType_add_lowerCount_eq 1 l).trans (by simp [numeratorExponent, lowerCount, funext_iff])
  simpa only [exponent] using
    (weyl_character_kTypeChar hgap.signs_one.injective hgap.signs_one.isKDominant_lowestKType).2 x

/-- The bound of `lowerCount_dotProduct_lt_of_coeff_ne_zero` for the product `(-l).rootProd Ne` of
the negative noncompact roots in place of `l.rootProd Ne`, with both sides shifted by the level of
`a`. -/
lemma level_add_lt_of_coeff_ne_zero [Nonempty n] {ε : n → ℤˣ} {h : ℕ} {l : HCParam ε}
    (hgap : l.HasGap h) (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (a : n → ℤ) {γ : n → ℤ}
    (hγ : (l.compactForm.rootProd r * (-l).rootProd Ne ^ (4 * card n ^ 2)).coeff γ ≠ 0) :
    (-l).compactForm.lowerCount Eq ⬝ᵥ
        (a + (-l).compactForm.lowerCount r + (4 * card n ^ 2) • (-l).lowerCount Ne) <
      (-l).compactForm.lowerCount Eq ⬝ᵥ a + (-l).compactForm.lowerCount Eq ⬝ᵥ γ +
        (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ) := by
  rw [add_assoc, dotProduct_add, add_assoc, add_lt_add_iff_left]
  exact lowerCount_dotProduct_lt_of_coeff_ne_zero l r
    (by simpa [prod_noncompact_neg hgap, smul_pow] using hγ)

/-- Let `l` have gap `500 n³ + 10 n⁵`, let `D = (-l).rootProd Ne`, `N = 4 n²` and
`κ = numeratorExponent l`, and let the level of `γ` be `(-l).compactForm.lowerCount Eq ⬝ᵥ γ`. At
exponents of level at most that of `κ + N • (-l).lowerCount Ne`, the products of `D ^ N` with the
alternants of `κ` over all permutations and over the Weyl group of `K` have equal coefficients. -/
lemma coeff_pow_mul_alternant_one_of_level_le [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε}
    (hgap : l.HasGap (500 * card n ^ 3 + 10 * card n ^ 5 : ℕ)) (γ : n → ℤ)
    (hγ : (-l).compactForm.lowerCount Eq ⬝ᵥ γ ≤ (-l).compactForm.lowerCount Eq ⬝ᵥ
      (numeratorExponent l + (4 * card n ^ 2) • (-l).lowerCount Ne)) :
    ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant 1 (numeratorExponent l)).coeff γ =
      ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)).coeff γ := by
  set h : ℕ := 500 * card n ^ 3 + 10 * card n ^ 5 with hh
  set κ : n → ℤ := numeratorExponent l
  have two_κ (a : n) : l a + card n - 1 = 2 * κ a := two_mul_numeratorExponent hgap a
  have gap_κ (i j : n) (ne : ε i ≠ ε j) : h ≤ |κ i - κ j| := by
    have double : |l i - l j| = 2 * |κ i - κ j| := by grind [two_κ i, two_κ j]
    linarith [hgap.gap i j ne]
  have level_anti (i j : n) (lt : κ j < κ i) :
      (-l).compactForm.lowerCount Eq i < (-l).compactForm.lowerCount Eq j :=
    lowerCount_neg_compactForm_lt l (by linarith [two_κ i, two_κ j])
  refine coeff_mul_alternant_of_level_le level_anti gap_κ (fun β hβ ↦ ?_) γ hγ
  -- The compact form has no noncompact roots, so the case `r = Ne` of
  -- `level_add_lt_of_coeff_ne_zero` bounds the exponents of `D ^ N`.
  simpa [rootProd, lowerCount.eq_unfold, hh] using
    level_add_lt_of_coeff_ne_zero hgap Ne κ (γ := β) (by simpa [rootProd] using hβ)

/-- For injective `l`, a power of the product of the negative noncompact roots times the alternant
of `κ` is antisymmetric under the permutations that fix the signs `ε`. -/
lemma isWeylAntisymm_pow_mul_alternant {ε : n → ℤˣ} {l : HCParam ε} (hl : l.Injective)
    (κ : n → ℤ) (N : ℕ) :
    IsWeylAntisymm ε ((-l).rootProd Ne ^ N * alternant ε κ).coeff := fun w hw ↦ by
  refine (torusEval_comp_eq_mul_iff w).1 fun x ↦ ?_
  have D_invariant : torusEval (x ∘ w) ((-l).rootProd Ne) = torusEval x ((-l).rootProd Ne) :=
    torusEval_rootProd_noncompact_comp (neg_injective.comp hl) hw x
  have alt_anti : torusEval (x ∘ w) (alternant ε κ) = w.sign * torusEval x (alternant ε κ) :=
    (torusEval_comp_eq_mul_iff w).2 (isWeylAntisymm_alternant w hw) x
  simp only [map_mul, map_pow, D_invariant, alt_anti, mul_left_comm]

end New.Orbital
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.CutTailBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.instFlatFromSpecStalk_solutions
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
# The Bessel function at a real place: decay and cut

The file concerns Bessel functions (`New.IsBesselFunction`) on the real unitary group
G₁ = `New.Shape.G₁`: bounded functions to ℂ^I that transform on the left by a character of the
unipotent group 𝖴 = `New.Shape.Form.besselU` and by `rep` under H = U(κ). Throughout, p is a unitary
frame that diagonalises the form, c_λ = `New.HCParam.dsCoeffInFrame` is the discrete series
coefficient of a parameter l = 2λ with large gap (`New.HCParam.HasLargeGap`), v is a unit vector of
ℂ^I, and e = deg·c_λ with deg = `New.HCParam.formalDegree`. F is reproduced by e if F * e = F for
the convolution `New.convolve`: (F * e)(y) = ∫ e(a⁻¹) F(ya) da. The measure of 𝖴∖G₁ is
`New.besselQuotMeasure`. G₁ consists of r × r matrices with r = `𝔰.r`, ‖g‖ is the operator norm, and
n = `𝔰.n` = ϱ + 1 with ϱ the number of hyperbolic planes of the form.
* `New.exists_isDecayMajorant_besselAverage`: the normalised average of c_λ over the Bessel subgroup
  decays in the length, below a bounded integrable weight (`New.IsDecayMajorant`).
* `New.besselCut`: the cut of a function at length b^(6n+2); it is close to the function in L²
  (`New.IsDecayMajorant.lintegral_sq_besselCut_sub_le`).
* `New.exists_isCutPair_besselAverage`: a multiple of the average is reproduced by e and forms a cut
  pair (`New.IsCutPair`) with its cut.

Notions from other files:
* `New.besselLength`: for y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S = 𝖴H
  (`New.Shape.Form.besselS`).
* `New.Shape.besselGraph`: the group 𝖴H as a graph, the pairs (g, k) in G₁ × U(κ) with k⁻¹g in 𝖴.
* `New.DiscreteSeries.besselAverage`: the function y ↦ ∫_S c_λ(x⁻¹ s y) π(s)⁻¹ v ds, where π is the
  character on 𝖴 and `rep` on H.
* `New.scaledBesselLength`: the larger of 1 and the length divided by b^(6n).

## Relation to the literature

A Bessel function at a real place, an average of a discrete series coefficient with a large period
integral, inherits the coefficient's decay. Normalised and multiplied by a scalar cut-off, it gives
a continuous approximant, close in L² and compactly supported modulo the unipotent group, with an
explicit tail bound. Related work: Muić, Fourier coefficients of automorphic forms and integrable
discrete series, 2015; Miličić, Asymptotic behavior of matrix coefficients of the discrete series,
1977; Wallach, Real Reductive Groups II, 1992.

See `New.Spanning.Bessel.FillingData` for related work.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Matrix.Norms.L2Operator _root_.Fintype _root_.CStarRing _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.DiscreteSeries

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε}
  {A L : ℕ}

/-- The frame is unitary, so passing to it by `frameEquiv` (g ↦ p⁻¹ g p) keeps the operator
norm. -/
lemma norm_frameEquiv (g : 𝔰.G₁) : ‖(DiscreteSeries.frameEquiv g).val.val‖ = ‖g.val.val‖ := by
  have hp : p.matrix.val ∈ unitary (Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) := p.mem_unitary
  simp [DiscreteSeries.frameEquiv, U.conj, inv_eq_left_inv (Unitary.star_mul_self_of_mem hp), hp,
    norm_mul_mem_unitary, norm_mem_unitary_mul]

/-- Let `s` be in the Bessel subgroup 𝖴H of `G₁` (the first component of a pair in `besselGraph`).
If `b ≥ 2` and the length `besselLength x` is at most `b ^ (5 n)`, with `n = ϱ + 1`, then the length
of `y` divided by `b ^ (6 n)` is at most `‖x⁻¹ s y‖ / 2`. -/
lemma besselLength_div_le_half_norm {b : ℝ} {x : 𝔰.G₁} (hb : 2 ≤ b)
    (hx : besselLength x ≤ b ^ (5 * 𝔰.n)) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselLength y / b ^ (6 * 𝔰.n) ≤ ‖(x⁻¹ * (s.val.fst * y)).val.val‖ / 2 := by
  have h_pow : b ^ (5 * 𝔰.n + 1) ≤ b ^ (6 * 𝔰.n) := pow_le_pow_right₀ (by linarith) (by lia)
  set g : 𝔰.G₁ := x⁻¹ * (s.val.fst * y)
  rw [div_le_div_iff₀ (by positivity) two_pos]
  calc _ = besselLength (s.val.fst * y) * 2 := by
        rw [besselLength_besselS_mul (besselGraph_fst_mem_besselS s)]
    _ ≤ ‖g.val.val‖ * b ^ (5 * 𝔰.n) * b := by
      grw [besselLength_le_norm_inv_mul_mul_besselLength x, hx, hb]
    _ ≤ ‖g.val.val‖ * b ^ (6 * 𝔰.n) := by grw [mul_assoc, ← pow_succ, h_pow]

/-- A Bessel function `Y` for `rep` is a bounded measurable function with `Y (n y) = ψ(n) Y y` for
`n` in `besselU` and `Y (h y) = rep h (Y y)` for `h` in `U(κ)`. If such `Y` is continuous, and `a`
is a continuous real function with `|a y| ≤ K` that is left invariant under the Bessel subgroup
`besselS`, then `a • Y` is a Bessel function for `rep`. -/
lemma IsBesselFunction.smul_of_invariant {Y : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hY : IsBesselFunction rep Y) (hY_cont : Continuous Y)
    {a : 𝔰.G₁ → ℝ} (ha_cont : Continuous a) {K : ℝ} (ha_le : ∀ y : 𝔰.G₁, |a y| ≤ K)
    (ha_inv : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, a (s * y) = a y) :
    IsBesselFunction rep fun y : 𝔰.G₁ ↦ a y • Y y := by
  obtain ⟨K', hK'⟩ := hY.bounded
  have h_bound (y : 𝔰.G₁) : ‖a y • Y y‖ ≤ K * K' := by
    grw [norm_smul, Real.norm_eq_abs, ha_le, hK']
    exact (abs_nonneg _).trans (ha_le y)
  refine ⟨.of_continuous ⟨K * K', h_bound⟩, fun s hs y ↦ ?_, fun h y ↦ ?_⟩
  · rw [ha_inv s (mem_partialUnitriangularGroup_of_mem_besselU hs), hY.map_unipotent_mul s hs,
    smul_comm]
  · simp [ha_inv (RealPlace.embedH h) (mem_partialUnitriangularGroup_of_mem_floorGroup
    (toBesselH_mem _)),
      hY.map_unitary_mul]

/-- A finite nonzero `q` can be scaled to any natural number by the square of a real number. -/
lemma exists_enorm_sq_mul_eq {q : ℝ≥0∞} (hq_ne : q ≠ 0) (hq_fin : q ≠ ⊤) (k : ℕ) :
    ∃ c : ℝ, ‖c‖ₑ ^ 2 * q = k := by
  have hq_pos : 0 < q.toReal := toReal_pos hq_ne hq_fin
  use √(k / q.toReal)
  rw [← ofReal_norm, ← ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), ofReal_div_of_pos hq_pos, ofReal_natCast, ofReal_toReal hq_fin,
    ENNReal.div_mul_cancel hq_ne hq_fin]

/-- The cutoff of radius `R > 0`: it is `1` up to `R / 2`, `0` from `R` on, and linear in
between. -/
noncomputable def besselCutoff (R t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t / R))

lemma besselCutoff_mem_Icc (R t : ℝ) : besselCutoff R t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma besselCutoff_eq_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R / 2) : besselCutoff R t = 1 := by
  have h_le : 2 * t / R ≤ 1 := (div_le_one hR).2 (by linarith)
  rw [besselCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma besselCutoff_eq_zero {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) : besselCutoff R t = 0 := by
  have h_ge : 2 ≤ 2 * t / R := (le_div_iff₀ hR).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The cut `F♭` of `F`: the product of `F y` with the cutoff of radius `b ^ (6 n + 2)` evaluated at
the length `besselLength y`, where `n = ϱ + 1`. -/
noncomputable def besselCut (b : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)) :
    C(𝔰.G₁, EuclideanSpace ℂ I) where
  toFun y := besselCutoff (b ^ (6 * 𝔰.n + 2)) (besselLength y) • F y
  continuous_toFun := by fun_prop [besselCutoff]

section Cut

variable {b : ℝ} {F : C(𝔰.G₁, EuclideanSpace ℂ I)}

section

omit [DecidableEq I]

lemma besselCut_apply (y : 𝔰.G₁) :
    besselCut b F y = besselCutoff (b ^ (6 * 𝔰.n + 2)) (besselLength y) • F y := rfl

/-- `besselCut b F y` is `F y` multiplied by a number in `[0, 1]`, so its norm is at most
`‖F y‖`. -/
lemma enorm_besselCut_le (y : 𝔰.G₁) : ‖besselCut b F y‖ₑ ≤ ‖F y‖ₑ := by
  obtain ⟨h_nonneg, h_le⟩ := besselCutoff_mem_Icc (b ^ (6 * 𝔰.n + 2)) (besselLength y)
  rw [besselCut_apply, enorm_le_iff_norm_le, norm_smul, Real.norm_of_nonneg h_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) h_le

/-- `besselCut b F y` is `F y` multiplied by a number in `[0, 1]` (a cutoff evaluated at
`besselLength y`), so it differs from `F y` by at most `‖F y‖`. -/
lemma enorm_besselCut_sub_le (y : 𝔰.G₁) : ‖besselCut b F y - F y‖ₑ ≤ ‖F y‖ₑ := by
  obtain ⟨h_nonneg, h_le⟩ := besselCutoff_mem_Icc (b ^ (6 * 𝔰.n + 2)) (besselLength y)
  nth_rw 1 [← one_smul ℝ (F y)]
  rw [besselCut_apply, ← sub_smul, enorm_le_iff_norm_le, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Where the cut of `F` is nonzero, the length is at most `b ^ (6 n + 2)` (`InCut`). -/
lemma inCut_of_besselCut_ne_zero (hb : 0 < b) {y : 𝔰.G₁} (hy : besselCut b F y ≠ 0) :
    InCut y b := by
  contrapose! hy with h_large
  rw [besselCut_apply, besselCutoff_eq_zero (by positivity) h_large.le, zero_smul]

/-- Where the cut of `F` differs from `F`, the length exceeds `b ^ (6 n + 2) / 2`. -/
lemma lt_besselLength_of_besselCut_ne (hb : 0 < b) {y : 𝔰.G₁} (hy : besselCut b F y ≠ F y) :
    b ^ (6 * 𝔰.n + 2) / 2 < besselLength y := by
  contrapose! hy with h_small
  rw [besselCut_apply, besselCutoff_eq_one (by positivity) h_small, one_smul]

end

/-- The cut of a continuous Bessel function is a Bessel function, as the length is left invariant
under `besselS`. -/
lemma IsBesselFunction.besselCut (hF : IsBesselFunction rep F) :
    IsBesselFunction rep (besselCut b F) := by
  exact hF.smul_of_invariant F.continuous (by fun_prop [besselCutoff]) (K := 1)
    (fun y ↦ by simp [besselCutoff, abs_le]) fun s hs y ↦ by rw [besselLength_besselS_mul hs]

omit [DecidableEq I] in
/-- Let `F♭ = besselCut b F` be the product of `F : G₁ → ℂ^I` with a cutoff of the length
`besselLength` that is `1` up to `b ^ (6 n + 2) / 2`, where `n = ϱ + 1`, and let `r` be the size of
the matrices of `G₁`. Let `w ≤ a` be a decay majorant (`IsDecayMajorant`) of the pair `F`, `F♭`
(formed by `FullOrCut.select`): `‖F y‖` and `‖F♭ y‖`, each multiplied by
`max 1 (besselLength y / b ^ (6 n)) ^ (3 r ^ 3 f)`, are at most `w y`, and `a ∫ w` is at most
`b ^ (400 r ^ 2) * card I`. If `b ≥ 2`, `r ≥ 100` and `f ≠ 0`, then `‖F♭ - F‖₂ ^ 2` is at most
`b ^ (-2 r ^ 3 f) * card I`. The integrals are over 𝖴∖G₁. -/
lemma IsDecayMajorant.lintegral_sq_besselCut_sub_le {f : ℕ} [NeZero f] {w : 𝔰.G₁ → ℝ≥0∞}
    {a : ℝ≥0∞} (hw : IsDecayMajorant b f (FullOrCut.select F (besselCut b F)) w a)
    (hb : 2 ≤ b) (hr : 100 ≤ 𝔰.r) :
    ∫⁻ y : 𝔰.G₁, ‖besselCut b F y - F y‖ₑ ^ 2 ∂besselQuotMeasure ≤
      .ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I := by
  -- Where the cut acts the scaled length is at least `b`, so `b ^ (3 r ^ 3 f) ‖F♭ - F‖ ≤ w ≤ a`.
  -- Multiply the two bounds and integrate.
  have h_point (y : 𝔰.G₁) :
      .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * ‖besselCut b F y - F y‖ₑ ^ 2 ≤ a * w y := by
    obtain h_eq | h_ne := eq_or_ne (besselCut b F y) (F y)
    · simp [h_eq]
    have h_gain : .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) * ‖besselCut b F y - F y‖ₑ ≤ w y := by
      grw [enorm_besselCut_sub_le,
        le_scaledBesselLength hb (lt_besselLength_of_besselCut_ne (by positivity) h_ne)]
      exact hw.pow_mul_enorm_le .full y
    rw [← mul_pow, sq]
    exact mul_le_mul' (h_gain.trans (hw.le_bound y)) h_gain
  -- Exponents: `400 r ^ 2 + 2 r ^ 3 f ≤ 6 r ^ 3 f`, as `100 r ^ 2 ≤ r ^ 3 ≤ r ^ 3 f`.
  have h_exponent : 100 * 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 * f := by
    grw [hr, ← pow_succ']
    exact Nat.le_mul_of_pos_right _ (NeZero.pos f)
  have h_power : b ^ (400 * 𝔰.r ^ 2) ≤ (b ^ (3 * 𝔰.r ^ 3 * f) * b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 := by
    simp only [inv_pow, fieldLe, ← pow_mul, ← pow_add] -- clears the negative power
    exact pow_le_pow_right₀ (by linarith) (by linarith)
  rw [← ENNReal.mul_le_mul_iff_right (a := .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2) (by positivity)
    (pow_ne_top ofReal_ne_top)]
  calc .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * ∫⁻ y, ‖besselCut b F y - F y‖ₑ ^ 2 ∂besselQuotMeasure
      ≤ ∫⁻ y, a * w y ∂besselQuotMeasure :=
        (lintegral_const_mul_le ..).trans (lintegral_mono h_point)
    _ ≤ .ofReal (b ^ (400 * 𝔰.r ^ 2)) * card I :=
        (lintegral_const_mul _ hw.measurable).trans_le hw.bound_mul_lintegral_le
    _ ≤ .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2 * (.ofReal (b⁻¹ ^ (𝔰.r ^ 3 * f)) ^ 2 * card I) := by
        grw [h_power, ofReal_pow (by positivity), ofReal_mul (by positivity), mul_pow, mul_assoc]

end Cut

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Climbing
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Residue lifts, lattice charts and common flag vectors: which filling terms contribute

This file sorts the terms of the second moment of the filling theorem and shows which of them
contribute. Common vectors of two flags are moved up the flags by elementary linear algebra.

## Main definitions and results

* `New.Filling.mem_congruenceGL_iff_isIntMatrix_scaleAt`: for an integral idele `p` that is a unit
  at one of each pair of conjugate places, a unitary `k` is integral with row `o` congruent to that
  of `1` modulo `p` iff `k - 1` stays integral after dividing row `o` by `p` and column `o` by `p̄`.
* `New.Filling.inclHFin_mem_latticeStabilizer_iff`: `S.inclHFin k` is integral iff `k` is integral
  and its row `k₀` is congruent to that of `1` modulo `S.piN`.
* `New.Filling.MeetsAt`, `New.Filling.fixer`, `New.Filling.IsOpenElement`,
  `New.Filling.InScalarCoset`: the meeting places, and the subsets of the finite group.
* `New.Filling.amplitudeSum_eq_zero_of_not_charsAgree`: a stable set of terms none of which agrees
  contributes `0`.
* `New.Filling.mul_star_eq_and_pairOccursAt_of_le`,
  `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt`: when the characters agree, the leading
  coefficients of a common vector of two flags have equal norms and recur at all higher indices over
  `E`; modulo a place above `M` where the flags meet, some pair not both zero occurs at the top
  index.
* `New.Filling.CharsAgree.exists_hasCellRank`: a term with agreeing characters and discriminant `0`
  has a cell rank.

Notions from other files:
* `S : New.Filling E 𝔰`: the filling data over the CM field `E`; `S.chosenPlaces i` is a set of
  places of `E` of norm the prime `S.levelPrime i` (`i = 0, 1`). The places above `M` are these and
  their conjugates, indexed by pairs `(w, false)` and `(w, true)`.
* `S.latticeStabilizer`, `S.reduction`, `S.ResidueGL`: the integral elements of the finite adelic
  unitary group, and their reduction to the product of the general linear groups over the residue
  fields `ResField w` at the chosen places.
* `New.frameImage γ`: the columns of `γ` at the indices of the frame `f = (e₁, …, e_ϱ, z)`; so
  `frameImage 1` is the frame itself.
* `S.CharsAgree γ`, for rational `γ`: the character `S.unipotentChar` takes equal values on rational
  `u`, `u'` in `besselU` with `u γ = γ u'`. `S.Agrees s` is the analogue for `s` in `S.ResidueGL`.
* `besselH`, `besselU`, `besselS`: the unitary group of `X₀`, the unipotent group of the frame, and
  the Bessel subgroup that they generate.
* `Ô E`, `𝔸f E`: the integral finite adeles and the finite adeles of `E`.

## Relation to the literature

Take a rational element under which the unipotent character of the Poincaré series agrees with its
conjugate. For such an element, a vector shared by the standard frame and its image forces a
norm-one pair to occur. Take an integral adelic element k whose reduction modulo M agrees, and two
integral vectors orthogonal, in the standard form, to all vectors of f and kf but the last of each
(f is the frame). If the determinant δ of their products with these two last vectors is a finite
idele, the norm of the product of the primes over M where the span of f meets that of kf is at most
the index of δÔ in Ô (`New.Filling.meetNorm_le_genIndex_det`). This sorts the terms of the unfolded
second moment. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace
formulae toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values
of degree four L-functions for GSp(4), Mem. AMS 782, 2003.
-/

noncomputable section

/-! ## Residues, meeting places, fixed vectors and open elements -/

/-!
## The group U(X₀) in the lattice basis: integrality, reduction, class sums

The unitary group `New.Gf E 𝔰.κ` of the standard form on `X₀`, with basis indexed by `𝔰.κ`, over
the finite adeles embeds, by `New.Filling.inclHFin`, in the larger unitary group of the filling data
`S` (`New.Filling`). The larger group is written in the basis of a lattice that involves the idele
`S.piN` of norm `S.N` at the index `𝔰.k₀`.

`New.IsIntMatrix` says that a matrix has entries in a subring; `scaleAt p k₀` is the diagonal
matrix with `p` at `k₀` and `1` elsewhere; `congruenceGL M e` is the group of integral invertible
matrices whose rows `e i` are congruent to those of `1` modulo `M`.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The matrix `l` with row `o` multiplied by `a` is integral iff that row times `a` and the other
rows of `l` are integral. -/
lemma isIntMatrix_scaleAt_mul_iff {κ m R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {O : Subring R} {a : R} {o : κ} {l : Matrix κ m R} :
    IsIntMatrix O (scaleAt a o * l) ↔ (∀ j : m, a * l o j ∈ O) ∧ ∀ i ≠ o, ∀ j : m, l i j ∈ O := by
  simp only [IsIntMatrix, diagonal_mul]
  grind

/-- Let `S.piN` be the integral idele of the filling data `S`, and let `l` be a matrix over the
finite adeles with rows indexed by `𝔰.κ`; a matrix is integral (`IsIntMatrix (Ô E)`) if its entries
are integral finite adeles. The columns of `middleInclusionMatrix 𝔰 S.piN` are the orthonormal basis
vectors of `X₀` in the lattice basis of `X₀ ⊕ ⟨z⟩`. Its product with `l` is integral iff `l` is
integral and every entry of row `k₀` of `l` is `S.piN` times an integral adele. -/
lemma isIntMatrix_middleInclusionMatrix_mul_iff {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)} :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) l ∧ ∀ j : m, l 𝔰.k₀ j ∈ Ô E ∙ S.piN.val := by
  -- The product has the rows of `l` outside `k₀`, row `k₀` times `star piN`, and row `k₀` times
  -- `-piN⁻¹`. As `piN` and `star piN` are integral, the last row decides for row `k₀`.
  have h_rows : IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) (scaleAt (star S.piN.val) 𝔰.k₀ * l) ∧
        ∀ j : m, S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := by
    simp [middleInclusionMatrix, IsIntMatrix, Matrix.mul_apply]
  rw [h_rows, isIntMatrix_scaleAt_mul_iff]
  constructor
  · rintro ⟨⟨-, h_other⟩, h_div⟩
    have h_row (j : m) : l 𝔰.k₀ j ∈ Ô E := by
      simpa using mul_mem S.piN_mem (h_div j)
    have h_int : IsIntMatrix (Ô E) l := by
      intro i j
      obtain rfl | hi := eq_or_ne i 𝔰.k₀
      · exact h_row j
      · exact h_other i hi j
    exact ⟨h_int, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  · rintro ⟨h_int, h_span⟩
    have h_star (j : m) : star S.piN.val * l 𝔰.k₀ j ∈ Ô E :=
      mul_mem (star_mem_Ô S.piN_mem) (h_int 𝔰.k₀ j)
    have h_div (j : m) : S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := mem_span_unit_iff.1 (h_span j)
    exact ⟨⟨h_star, fun i _ j ↦ h_int i j⟩, h_div⟩

/-- If `l` stays integral after dividing its row `k₀` by `S.piN`, then the product of
`middleInclusionMatrix 𝔰 S.piN` with `l` is integral. -/
lemma isIntMatrix_middleInclusionMatrix_mul_of_scaleAt {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)}
    (hl : IsIntMatrix (Ô E) (scaleAt S.piN⁻¹.val 𝔰.k₀ * l)) :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) := by
  obtain ⟨h_div, h_other⟩ := isIntMatrix_scaleAt_mul_iff.1 hl
  refine S.isIntMatrix_middleInclusionMatrix_mul_iff.2
    ⟨fun i j ↦ ?_, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  obtain rfl | hi := eq_or_ne i 𝔰.k₀
  · simpa using mul_mem S.piN_mem (h_div j)
  · exact h_other i hi j

/-- The blocks follow `𝔰.BesselIndex = Fin ϱ ⊕ (𝔰.κ ⊕ Unit) ⊕ Fin ϱ`. The image of `k` in the large
unitary group, in the lattice basis, differs from `1` only in the block with rows `𝔰.κ ⊕ Unit` and
columns `𝔰.κ`. There the difference is `middleInclusionMatrix * ((k - 1) * D)` with `D` the diagonal
matrix `scaleAt (star piN⁻¹) k₀`. -/
lemma inclHFin_sub_one_eq {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    (S.inclHFin k).val.val - 1 = fromBlocks 0 0 0 (fromBlocks (fromCols
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) 0)
      0 0 0) := by
  -- `S.inclHFin k` is the conjugate, by the lattice basis `B`, of `k` acting on the block `𝔰.κ`.
  let B : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 S.piN
  have h_block : (toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromBlocks (k.val.val - 1) 0 0 0) 0 0 0) := by
    simp [toBesselH, ← Matrix.ext_iff, Matrix.one_apply]
  have h_conj : (S.inclHFin k).val.val - 1 =
      B⁻¹.val * ((toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1) * B.val := by
    simp [inclHFin, toLatticeBasis, B, mul_sub, sub_mul]
  rw [h_conj, h_block]
  simp [B, besselLatticeBasis, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.mul_assoc]

/-- A property that holds for `0` holds for all entries of `S.inclHFin k - 1` iff it holds for all
entries of `middleInclusionMatrix * ((k - 1) * D)`, with `D` the diagonal matrix
`scaleAt (star piN⁻¹) k₀`. -/
lemma forall_inclHFin_sub_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} (P : 𝔸f E → Prop) (hP : P 0) :
    (∀ a b : 𝔰.BesselIndex, P (((S.inclHFin k).val.val - 1) a b)) ↔
      ∀ (a : 𝔰.κ ⊕ Unit) (b : 𝔰.κ),
        P ((middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀) :
          Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) a b) := by
  rw [inclHFin_sub_one_eq]
  simp [hP]

/-- Let the idele `p` be a unit at `w` or at the conjugate of `w`, for each place `w` (`v` is the
valuation). If the finite adelic unitary matrix `k` is integral with row `o` congruent to that of
`1` modulo `p`, then `k - 1` stays integral after dividing row `o` by `p` and column `o` by
`p̄`. -/
lemma isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ)
    (hp : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ}
    (hk : k.val ∈ congruenceGL (Ô E ∙ p.val) fun () ↦ o) :
    IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  -- Row `o` of `M = k - 1` is divisible by `p`. The same holds for `k⁻¹ = kᴴ`, so column `o` of
  -- `M` is divisible by `star p`. All entries of `M` are integral.
  set M : Matrix κ κ (𝔸f E) := k.val.val - 1 with hM
  obtain ⟨-, hk_inv_row⟩ := inv_mem hk
  obtain ⟨hk_int, hk_row⟩ := hk
  have h_int : IsIntMatrix (Ô E) M := hk_int.isIntMatrix.sub .one
  have h_row (j : κ) : p⁻¹.val * M o j ∈ Ô E := mem_span_unit_iff.1 (hk_row () j)
  have h_col (i : κ) : M i o * star p⁻¹.val ∈ Ô E := by
    have h_inv : p⁻¹.val * Mᴴ o i ∈ Ô E := by
      rw [hM, conjTranspose_sub, conjTranspose_one, ← U.inv_val_eq_conjTranspose]
      exact mem_span_unit_iff.1 (hk_inv_row () i)
    simpa [star_mul] using star_mem_Ô h_inv
  -- The entry `(o, o)` is divided twice, but at each place one of the two divisors is a unit.
  have h_corner : p⁻¹.val * (M o o * star p⁻¹.val) ∈ Ô E := mem_Ô.2 fun w ↦ by
    obtain h_unit | h_unit := hp w
    · simpa [idele_inv_apply_and_ne_zero, h_unit] using mem_Ô.1 (h_col o) w
    · simpa [idele_inv_apply_and_ne_zero, h_unit] using mem_Ô.1 (h_row o) w
  refine isIntMatrix_scaleAt_mul_iff.2 ⟨fun j ↦ ?_, fun i _ j ↦ ?_⟩
  · by_cases hj : j = o <;> simp [hj, h_corner, h_row]
  · by_cases hj : j = o <;> simp [hj, h_col, h_int i j]

/-- The diagonal matrix with `a ∈ O` at `o` and `1` elsewhere has entries in the subring `O`. -/
lemma isIntMatrix_scaleAt {A κ : Type*} [CommRing A] [DecidableEq κ] {O : Subring A} {a : A}
    (ha : a ∈ O) (o : κ) : IsIntMatrix O (scaleAt a o) := by
  simp [ha, IsIntMatrix, diagonal, ite_mem]

/-- Let `p` be an integral idele such that at each place `p` or its conjugate is a unit. Let `L` be
the lattice of integral vectors whose coordinate `o` is divisible by `p`; its dual `L^∨` consists of
the vectors that are integral except for a denominator `p̄` in that coordinate. A finite adelic
unitary matrix `k` is integral with row `o` congruent to that of `1` modulo `p` if and only if
`k - 1` maps `L^∨` into `L`. -/
lemma mem_congruenceGL_iff_isIntMatrix_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ) (hp_int : p.val ∈ Ô E)
    (hp_unit : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ} :
    k.val ∈ congruenceGL (Ô E ∙ p.val) (fun _ : Unit ↦ o) ↔
      IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  refine ⟨isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt p o hp_unit, fun hM ↦ ?_⟩
  -- Undo the divisions by multiplying with integral diagonal matrices.
  have h_row : IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * (k.val.val - 1)) := by
    simpa +contextual [Matrix.mul_assoc, ← star_mul] using
      hM.mul (isIntMatrix_scaleAt (star_mem_Ô hp_int) o)
  have h_sub : IsIntMatrix (Ô E) (k.val.val - 1) := by
    simpa +contextual [← Matrix.mul_assoc] using (isIntMatrix_scaleAt hp_int o).mul h_row
  refine ⟨mem_stdLevel.2 ?_, fun _ j ↦ mem_span_unit_iff.2 ?_⟩
  · simpa [IsIntMatrix] using h_sub.add .one
  · simpa using h_row o j

/-- An element `x` of the large unitary group lies in the stabilizer of the lattice iff `x - 1` is
integral: an isometry of a unimodular form with `x - 1` integral has an integral inverse. -/
lemma mem_latticeStabilizer_iff_isIntMatrix_sub_one {x : S.GFin} :
    x ∈ S.latticeStabilizer ↔ IsIntMatrix (Ô E) (x.val.val - 1) := by
  refine ⟨fun hx ↦ hx.isIntMatrix.sub .one, fun hx ↦ ?_⟩
  rw [latticeStabilizer, ← unitaryLevel_one]
  exact S.isUnimodular_latticeMiddle.splitGram.mem_unitaryLevel (one_mem _) (by simpa using hx)

/-- Let `k` be a unitary matrix for the identity form on `𝔰.κ` over the finite adeles `𝔸f E`. Its
image `S.inclHFin k` in the finite adelic unitary group of V, written in the lattice basis, lies in
`S.latticeStabilizer` exactly when `k` lies in `congruenceGL`. That means `k` is integral and its
row at `𝔰.k₀` is congruent to that of `1` modulo the integral idele `S.piN`. -/
lemma inclHFin_mem_latticeStabilizer_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    S.inclHFin k ∈ S.latticeStabilizer ↔
      k.val ∈ congruenceGL (Ô E ∙ S.piN.val) fun _ : Unit ↦ 𝔰.k₀ := by
  -- Both sides say that `(k - 1) * D⁻¹` stays integral after dividing its row `k₀` by `piN`, `D`
  -- being the diagonal matrix `scaleAt (star piN) k₀`.
  have h_mid : IsIntMatrix (Ô E) ((S.inclHFin k).val.val - 1) ↔ IsIntMatrix (Ô E)
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) :=
    S.forall_inclHFin_sub_one_iff (fun x ↦ x ∈ Ô E) (zero_mem _)
  have h_unit (w : FinPlace E) : v (S.piN.val w) = 1 ∨ v (S.piN.val (star w)) = 1 :=
    (S.N_split w).imp_right And.right
  rw [mem_latticeStabilizer_iff_isIntMatrix_sub_one, h_mid,
    mem_congruenceGL_iff_isIntMatrix_scaleAt S.piN 𝔰.k₀ S.piN_mem h_unit]
  refine ⟨fun hM ↦ ?_, S.isIntMatrix_middleInclusionMatrix_mul_of_scaleAt⟩
  obtain ⟨h_int, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 hM
  exact isIntMatrix_scaleAt_mul_iff.2
    ⟨fun j ↦ mem_span_unit_iff.1 (h_row j), fun i _ j ↦ h_int i j⟩

/-- Let `k` be a unitary matrix for the standard form on `X₀`, with basis indexed by `𝔰.κ`, over the
finite adeles. The embedding `S.inclHFin` sends it to the finite adelic unitary group of the whole
space, written in the lattice basis of `S`; `S.latticeStabilizer` consists of the elements whose
matrix in this basis is invertible over `Ô E`. Let `S.inclHFin k` lie in it, so that `k` is
integral. For `i : Fin 2`, indexing the level primes p₀, p₁ of `S`, and a place `w` in
`S.chosenPlaces i`, of norm p_i, the reduction `S.reduction` of `S.inclHFin k` modulo `w` is `1`
exactly when that of `k` is; `stdLevel.reduceAt w` is the entrywise reduction modulo `w` of integral
unitary matrices. -/
lemma reduction_inclHFin_eq_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))}
    (h_mem : S.inclHFin k ∈ S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 := by
  -- Each side says that all entries of the matrix minus `1` have valuation `< 1` at `w`.
  have h_left : S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      ∀ a b : 𝔰.BesselIndex, v (((S.inclHFin k).val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  have h_right : stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 ↔
      ∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  rw [h_left, h_right, S.forall_inclHFin_sub_one_iff (fun x ↦ v (x w) < 1) (by simp)]
  -- As `w` has norm `levelPrime i ≠ N`, `piN` and its conjugate are units at `w` and do not
  -- change valuations; the extra row of `middleInclusionMatrix` repeats the condition on row `k₀`.
  have h_unit {u : FinPlace E} (hu : u.q = S.levelPrime i) : v (S.piN.val u) = 1 :=
    (S.N_split u).resolve_right fun h_N ↦ (S.levelPrime_prime_and_ne i).2 (hu.symm.trans h_N.1)
  have h_row : (∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1) →
      ∀ b : 𝔰.κ, v ((k.val.val - 1) 𝔰.k₀ b w) < 1 := fun h_all ↦ h_all 𝔰.k₀
  simpa [S.chosenPlaces_q i, h_unit, idele_inv_apply_and_ne_zero, apply_ite, ite_apply,
    middleInclusionMatrix, diagonal, Matrix.mul_apply] using h_row

end New.Filling

/-! ## Terms that do not agree contribute `0` -/

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `PairOccursAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

/-! ## The cell rank of a term whose characters agree -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.ReducedGroups
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The finite groups `Ū`, `H̄` and `R̄`

The reductions `Ū`, `H̄`, `R̄` of the groups `besselU`, `besselH`, `besselS` at the chosen places
are products over these places (`mem_reducedImage_iff_forall_place`). The factor of `Ū` at `w`
consists of the block unitriangular matrices over `𝔽_w` (`mem_reducedImage_besselU`), and that of
`H̄` is `GL_k(𝔽_w)` with `k = |𝔰.κ|` (`reducedImageBesselHEquiv`). Counting free entries gives the
order of `Ū` (`card_reducedImage_besselU`). Each element of `R̄` is a product of elements of `Ū` and
`H̄` (`mem_reducedImage_besselS`); these two meet in the identity, and `R̄` normalises `Ū`. For
admissible `S`, the order of `H̄` is the index of the level `S.sourceLevel` in the points of the
unitary group of `X₀` that preserve the lattice (`relIndex_sourceLevel`).

Notions from other files:
* `unitriangular lev R`: the invertible matrices over `R` that agree with `1` at the entries
  `(i, j)` with `lev j ≤ lev i`; `BesselIndex.level` is the level function of the Bessel basis.
* `S : Filling E 𝔰`: the data of the filling theorem, among them the sets `S.chosenPlaces i`.
* `S.latticeStabilizer`: the elements of the finite adelic unitary group `S.GFin` that are
  invertible over the integral adeles `Ô E`; `S.reduction` reduces them modulo the chosen places.
* `S.reducedImage B`: the image of `B ⊓ S.latticeStabilizer` under `S.reduction`.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset

namespace New

section Unitriangular

variable {n α R : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] [CommRing R] (lev : n → α)

/-- The free entries of a block unitriangular matrix: the pairs `(i, j)` with `lev i < lev j`. -/
abbrev FreeEntry (lev : n → α) : Type _ := {p : n × n // lev p.1 < lev p.2}

/-- The level function `BesselIndex.level` has the block sizes `1, …, 1, m, 1, …, 1`, with `ϱ` ones
on each side and `m` the cardinality of `μ`. It has `(2ϱ choose 2) + 2ϱ m` free entries. -/
lemma card_freeEntry_level (ϱ : ℕ) (μ : Type) [Fintype μ] :
    Nat.card (FreeEntry (BesselIndex.level (ϱ := ϱ) (μ := μ))) =
      (2 * ϱ).choose 2 + 2 * ϱ * Fintype.card μ := by
  -- The row `i` has its free entries at the indices of higher level. Count them for `i` in each
  -- of the three blocks of indices, of level `< ϱ`, `= ϱ` and `> ϱ`.
  let row (i : SplitIndex ϱ μ) : ℕ :=
    ∑ j : SplitIndex ϱ μ, if BesselIndex.level i < BesselIndex.level j then 1 else 0
  have h_lt_high (b : Fin ϱ) {c : ℕ} (hc : c ≤ ϱ) : c < 2 * ϱ - b := by omega
  have h_low (a : Fin ϱ) :
      row (.inl a) = ∑ b : Fin ϱ, (if a < b then 1 else 0) + (Fintype.card μ + ϱ) := by
    simp [row, BesselIndex.level, h_lt_high, -sum_boole]
  have h_mid (x : μ) : row (.inr (.inl x)) = ϱ := by
    simp [row, BesselIndex.level, fun b : Fin ϱ ↦ b.isLt.le.not_gt, h_lt_high, -sum_boole]
  have h_high (a : Fin ϱ) : row (.inr (.inr a)) = ∑ b : Fin ϱ, if b < a then 1 else 0 := by
    have h_high_iff (b : Fin ϱ) : 2 * ϱ - a < 2 * ϱ - b ↔ b < a := by omega
    simp [row, BesselIndex.level, h_lt_high, lt_asymm, h_high_iff, -sum_boole]
  have h_pairs_lt : ∑ a : Fin ϱ, ∑ b : Fin ϱ, (if a < b then 1 else 0) = ϱ.choose 2 := by
    rw [← Fintype.sum_prod_type', ← card_filter, Fintype.card_product_filter_lt, Fintype.card_fin]
  have h_pairs_gt : ∑ a : Fin ϱ, ∑ b : Fin ϱ, (if b < a then 1 else 0) = ϱ.choose 2 :=
    sum_comm.trans h_pairs_lt
  have h_choose : (2 * ϱ).choose 2 = ϱ.choose 2 + ϱ * ϱ + ϱ.choose 2 := by
    simp [two_mul, Nat.add_choose_eq, Finset.Nat.antidiagonal_succ, add_assoc]
  calc _ = ∑ i : SplitIndex ϱ μ, row i := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    _ = ϱ.choose 2 + ϱ * (Fintype.card μ + ϱ) + Fintype.card μ * ϱ + ϱ.choose 2 := by
        simp [h_low, h_mid, h_high, sum_add_distrib, h_pairs_lt, h_pairs_gt, add_assoc, -sum_boole]
    _ = (2 * ϱ).choose 2 + 2 * ϱ * Fintype.card μ := by linarith [h_choose]

end Unitriangular

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- If the image `S.inclHFin k` of an element `k` of the unitary group of `X₀` preserves the
lattice, then its reduction lies in `H̄ = S.reducedImage besselH`. -/
lemma reduction_inclHFin_mem_reducedImage_besselH {k : Gf E 𝔰.κ}
    (hk : S.inclHFin k ∈ S.latticeStabilizer) :
    S.reduction ⟨S.inclHFin k, hk⟩ ∈ S.reducedImage besselH :=
  ⟨⟨S.inclHFin k, hk⟩, inclHFin_mem_besselH k, rfl⟩

/-- An element of the stabiliser of the lattice lies in the principal congruence subgroup
`S.principalLevel` if and only if it reduces to `1` at all chosen places. -/
lemma coe_mem_principalLevel_iff_reduction_eq_one {k : S.latticeStabilizer} :
    (k : S.GFin) ∈ S.principalLevel ↔ S.reduction k = 1 :=
  Subgroup.mem_map_iff_mem S.latticeStabilizer.subtype_injective

/-- The finite adelic points `k` of the unitary group of `X₀` with `S.inclHFin k` in
`S.principalLevel` (the principal congruence subgroup) have index `|H̄|` among those with
`S.inclHFin k` in `S.latticeStabilizer`. -/
theorem relIndex_comap_principalLevel :
    (S.principalLevel.comap S.inclHFin).relIndex (S.latticeStabilizer.comap S.inclHFin) =
      Nat.card (S.reducedImage besselH) := by
  -- The subgroup is the kernel of the reduction, whose image is `H̄`.
  let reduce : S.latticeStabilizer.comap S.inclHFin →* S.ResidueGL :=
    S.reduction.comp (S.inclHFin.subgroupComap S.latticeStabilizer)
  have h_ker :
      (S.principalLevel.comap S.inclHFin).subgroupOf (S.latticeStabilizer.comap S.inclHFin) =
        reduce.ker :=
    Subgroup.ext fun k ↦
      S.coe_mem_principalLevel_iff_reduction_eq_one (k := ⟨S.inclHFin k, k.2⟩)
  have h_range : reduce.range = S.reducedImage besselH := by
    refine le_antisymm ?_ ?_
    · rintro s ⟨k, rfl⟩
      exact S.reduction_inclHFin_mem_reducedImage_besselH k.2
    · rintro s ⟨⟨x, hx⟩, hx_mem, rfl⟩
      obtain ⟨k, rfl⟩ : x ∈ S.inclHFin.range := range_inclHFin.ge hx_mem
      exact ⟨⟨k, hx⟩, rfl⟩
  rw [Subgroup.relIndex, h_ker, Subgroup.index_ker, h_range]

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftLawsModuloN
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The last basis vector modulo `N`. -/
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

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


