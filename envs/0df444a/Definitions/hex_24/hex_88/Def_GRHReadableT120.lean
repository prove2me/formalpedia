-- Prove2me | Definitions.hex_24.hex_88.Def_GRHReadableT120
-- name    : GRHReadableT120
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:37:22.676974+00:00
-- url     : https://prove2.me/theorems/2488c9e6-e97a-5bef-a2fd-83001a544e84
-- title:
--   Definitions bundle GRHReadableT120 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 34 declarations of that development: 12 definitions, 1 instance and 21 theorems. The definitions and types are `GRHReadable.New.Variety.ThetaNull.FamilyParameter`, `GRHReadable.New.Variety.ThetaNull.FamilyParameter.levelCoords`, `GRHReadable.New.Variety.ThetaNull.FamilyParameter.torus`, `GRHReadable.New.Variety.ThetaNull.IsGoodOver`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure.HasThetaFibres`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure.IsGenericParameter`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure.complexPoint`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure.coordBundle`, `GRHReadable.New.Variety.ThetaNull.ThetaClosure.toIntegers`, `GRHReadable.New.Variety.ThetaNull.levelPoint`, `GRHReadable.New.Variety.projSpace.lineProductMap`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.PointClass.LinearIndependence`, `Lib.Cohomology.PointClass.ProjectiveNonvanishing`, `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.Cohomology.WoodsHole`, `Lib.Shimura.Eigenspace`, `Lib.Shimura.ThetaModuli.UniversalFamily`, `Lib.Shimura.Transfer.Lefschetz`.
--
--   **Imports.** It imports the bundles `GRHReadableT092`, `GRHReadableT102` and `GRHReadableT103` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT141` and `GRHReadableT142`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_64.hex_d1.Def_GRHReadableT102
import Definitions.hex_ee.hex_c0.Def_GRHReadableT103

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Projective space as a functor, and injective pull-back along Noether normalisation

Projective space `ℙ^d` over a field `k` is defined as a functor on `k`-algebras. It is the test
variety on which the Hodge–Tate map is shown not to kill the class of a point.

## Main definitions and results

* `New.Variety.projSpace`: `A ↦` unimodular vectors in `A ^ (d + 1)` modulo units of `A`.
* `New.Variety.projSpace.stdChart`, `New.Variety.projSpace.hasAtlas`: the `d + 1` standard charts
  form an atlas.
* `New.Variety.projSpace.lineProductMap`: a map `ℙ^d × ℙ¹ → ℙ^(d+1)`, used for induction on the
  dimension; `New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero` and
  `New.Variety.projSpace.exists_eq_map_affinePoint_of_mul_eq_zero` describe the points where all
  its coordinates but the first vanish.
* `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`: pull-back along the
  projection to `ℙ^d` of a subfunctor of `Y × ℙ^d` that contains the graph of a Noether
  normalisation is injective on cohomology of `p`-adic tests.

Notions from other files:
* `New.Variety.unimodular`: the subfunctor of affine `d`-space of vectors whose entries generate
  the unit ideal.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates, for the line
  bundle `L`, of the point `x` of `Y`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values at `g` of the linear forms
  `Λ 0, …, Λ d` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.IsTest`: a test ring: reduced, absolutely integrally closed, and any `a`, `b`
  admit an idempotent `e` with `a ∣ e * b` and `b ∣ (1 - e) * a`.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-! ## Projective space as a functor, standard charts and a product map -/

section ProjectiveSpace

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.Fin _root_.GRHReadable.Ideal _root_.Ideal _root_.IsLocalRing _root_.MvPolynomial _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.Set _root_.Set

variable (k : Type) [Field k] (d : ℕ)

/-! ### Points of projective space -/

namespace New.Variety.projSpace

variable {k d} {A : CommAlg k} {v w : Fin (d + 1) → A} (i : Fin (d + 1))

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

variable (k d)

/-- In characteristic `0`, the map `ℙ^d × ℙ¹ → ℙ^(d+1)` that sends `([v], [w 0 : w 1])` to the
point with coordinates `w 0 * ∑ i, v i` and `(w 1 - i * w 0) * v i` for `i = 0, …, d`. -/
def lineProductMap [CharZero k] : projSpace k d ⊗ projSpace k 1 ⟶ projSpace k d.succ where
  app A := ↾fun x ↦ x.1.liftOn₂ x.2
    (fun ⟨⟨v⟩, hv⟩ ⟨⟨w⟩, hw⟩ ↦
      mk (cons (w 0 * ∑ i : Fin (d + 1), v i) fun i ↦ (w 1 - i * w 0) * v i)
        (span_range_cons_mul_eq_top k d hv hw))
    -- Scaling `w`, or `v`, by a unit scales every coordinate by that unit.
    (by
      rintro ⟨⟨v⟩⟩ ⟨⟨w⟩⟩ ⟨w'⟩ ⟨c, rfl⟩
      refine mk_eq_mk_iff_cross_mul.mpr ?_
      simp [forall_fin_succ, Units.smul_def]
      grind)
    (by
      rintro ⟨⟨v⟩⟩ ⟨⟨v'⟩⟩ ⟨w⟩ ⟨c, rfl⟩
      refine mk_eq_mk_iff_cross_mul.mpr ?_
      simp [forall_fin_succ, ← Finset.mul_sum, Units.smul_def]
      grind)
  naturality A B f := by
    ext ⟨⟨v⟩, ⟨w⟩⟩
    exact mk_eq_mk_iff_cross_mul.mpr (by simp [forall_fin_succ])

end New.Variety.projSpace

end ProjectiveSpace

/-!
## Injectivity of pull-back along a Noether normalisation

The proof of `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective` is a transfer
argument (`New.Variety.exists_transfer_map`) over the Galois hull
`New.Variety.CutsOutLocus.IsNoetherNormalization.exists_galois_closure`; its two density conditions
are checked near each maximal ideal of a test ring.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveNonvanishing
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.PerfectLine end GRHReadable.New.Variety.PerfectLine
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.thickeningOver end GRHReadable.New.Variety.thickeningOver
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map does not kill point classes of the projective line and space

Let `k` be a field with an embedding in `ℚ̄_p`, and let `λ_h = New.Variety.hodgeTateMap h` be the
Hodge–Tate map of weight `h`, from Hodge cohomology to `p`-adic cohomology. We compute `λ₁` of the
symbol `[dT / T]` of the pair `(𝔸¹, 𝔸¹ ∖ 0)` through the extension `0 → T → Bˣ → Tˣ → 0`.

## Main definitions and results

* `New.Variety.thickeningOver.oneSubMu`, `New.Variety.thickeningOver.shortExact_oneSubMu`: the short
  exact sequence `0 → T → Bˣ → Tˣ → 0` whose first map is `t ↦ 1 - μ t`.
* `New.Variety.hodgeTateMap_symbolClass`: the image of `[dT / T]` comes from the product of the
  boundary class of the pair with the class of this extension.
* `New.Variety.projSpace.exists_hodgeTateMap_pointClass_line`: `λ₁` of the class of `[1 : 0]` in
  `ℙ¹` comes from a degree-two class `η` on `p`-adic tests such that `x ↦ x × η` is injective on
  functors with flat values.
* `New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`: the class of a point of `ℙ^d` has a
  nonzero image under the Hodge–Tate map of weight `d`.

Notions from other files:
* `New.Variety.PadicTest`: a `p`-adic test, a non-empty family of cells (`New.Variety.IsCell`) with
  a ring map from `O_C` to their product; `R` denotes its ring.
* `New.Variety.thickeningOver`: the functor sending a `p`-adic test with ring `R` to the `k`-algebra
  `B = W(R♭)[1/p] / (ker θ)²`. `New.Variety.genericOver` sends it to `T = R[1/p]`, and
  `New.Variety.thickeningOver.proj : B → T` is the projection; its kernel is `μ T`, `μ = [ε] - 1`.
* `New.Variety.hodgeTateMap`: `λ_h` sends a Hodge class to a class on Hodge–Tate pairs (a `p`-adic
  test with a finite free module `M` over `T`). It restricts along `B ×_T (T ⊕ M) → T ⊕ M`, applies
  the `h`-th power of the contraction class, and projects `⋀M` to degree zero.
  `New.Variety.restrictToPairs` maps cohomology on `p`-adic tests to the same target.
* `New.Variety.symbolClass`: the class `[dT / T]` in the Hodge cohomology of the pair
  `(𝔸^d, 𝔸^d ∖ 0)`.
* `New.Variety.pointClass`: the class of a `k`-point `z` in Hodge cohomology of degree `d`, the
  image of a chosen class with support `z` and multiplicity `1` at `z`. Projective space
  `New.Variety.projSpace k d` sends `A` to the unimodular vectors in `A ^ (d + 1)` modulo units.

## Relation to the literature

Known; see `Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

/-!
## The Hodge–Tate map of the symbol [dT/T]

For a `p`-adic test with ring `R`, `T = R[1/p]` is `New.Variety.genericOver`, with additive group
`New.Variety.genericCoeff`.
-/

/-!
## The point class of the projective line

`New.Variety.hodgeTateMap h` is the Hodge–Tate map `λ_h` on Hodge cohomology.
`New.Variety.pointClass d z` is the class of a `k`-point `z`, and `New.Variety.cup` is the external
product of classes.
-/

section LinePointClass

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.MvPolynomial _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PerfectLine _root_.GRHReadable.New.Variety.thickeningOver _root_.CommAlgCat _root_.WittVector _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Variety.freeAb _root_.NNRat

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]

/-- On the chart `0` of the projective line (the points `[1 : x]`), the coordinate `X` cuts out the
point `affinePoint 0 0 = [1 : 0]`: a map `α` from the chart's ring to a `k`-algebra `C` kills `X`
exactly when it sends the chart's point to `[1 : 0]` (`New.Variety.CutsOutLocus`). -/
lemma projSpace.cutsOutLocus_stdChart_zero_X :
    CutsOutLocus (projSpace k 1) (ComesFromPoints {affinePoint 0 0}) (stdChart k 1 0).point X := by
  -- The image of the chart's point under `α` is `[1 : α X]`, which is `[1 : 0]` iff `α X = 0`.
  intro C α
  simp [ComesFromPoints]
  -- Both sides of the equation are points `[v]`; compare them by cross products.
  change _ ↔ projSpace.mk _ _ = projSpace.mk _ _
  rw [mk_eq_mk_iff_cross_mul]
  simp +contextual [Set.range_unique]

/-- The points of the chart `1` of the projective line (the points `[x : 1]`) avoid
`affinePoint 0 0 = [1 : 0]`: for every map `ψ` from the chart's ring to `A`, the image of the
chart's point is zero in `ℤ[ℙ¹] / ℤ[ℙ¹ ∖ [1 : 0]]` (`New.Variety.relFreeAb` of
`New.Variety.offPoints`). -/
lemma projSpace.relFreeAb_mk_stdChart_one_eq_zero (A : CommAlg k)
    (ψ : (stdChart k 1 1).coordRing ⟶ A) :
    relFreeAb.mk (offPoints {affinePoint 0 0})
      ((projSpace k 1).map ψ (stdChart k 1 1).point) = 0 := by
  -- At a field `K`, a point of the chart `1` has a unit as its coordinate `1`, and `[1 : 0]` has
  -- `0` there.
  refine relFreeAb.mk_eq_zero ((offPoints _).map ψ ?_)
  rintro K φ hK ⟨z, rfl, h_eq⟩
  have : Nontrivial K := hK.nontrivial
  simpa using (mk_mem_stdChart_iff ..).mp ⟨_, h_eq⟩

/-- There is a degree-two class `ξT` in the cohomology on `p`-adic tests with coefficients
`genericCoeff` (a test with ring R ↦ R[1/p]) of ℤ[ℙ¹]/ℤ[`offPoints {affinePoint 0 0}`] composed with
`genericOver`. It satisfies two conditions. First, `hodgeTateMap 1` of the class of the point
`affinePoint 0 0 = [1 : 0]` of `ℙ¹` is `restrictToPairs` of the image of `ξT` in the cohomology of
ℤ[ℙ¹]. Second, the pull-back of `ξT` to the chart `stdChart k 1 0` equals the pull-back, along the
identification of that chart with the pair `(𝔸¹, 𝔸¹ ∖ 0)`, of the product of the boundary class of
`0 → ℤ[𝔸¹ ∖ 0] → ℤ[𝔸¹] → ℤ[𝔸¹]/ℤ[𝔸¹ ∖ 0] → 0` with the pull-back along `Gm.ofCoord` of the
degree-one class of the extension of units `thickeningOver.shortExact_oneSubMu`. -/
lemma projSpace.exists_relative_point_class :
    ∃ ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2,
      hodgeTateMap 1 (pointClass 1 (affinePoint (k := k) (d := 1) 0 0)) =
        restrictToPairs
          (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
            2 ξT) ∧
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2
          (relFreeAb.shortExact (unimodular (k := k) (d := 1))
            |>.2
            |>.map_of_exact (restrictAlong genericOver)
            |>.extClass.comp
              (H.map genericCoeff (genericOver.whiskerLeft Gm.ofCoord) 1
                shortExact_oneSubMu.2.extClass)
              rfl) := by
  -- The class of the point comes from a relative class `ξ` that equals `[dX / X]` on the chart.
  obtain ⟨ξ, ⟨h_cut, h_chart, hξ_local⟩, hξ_point⟩ :
      ∃ ξ : HodgeH (relFreeAb (offPoints {affinePoint 0 0})) 1,
        IsLocalSymbol ξ (stdChart k 1 0).point (ComesFromPoints {affinePoint 0 0}) X 1 ∧
        IsPointSum {affinePoint 0 0} 1 ξ :=
    (stdChart k 1 0).exists_isLocalSymbol cutsOutLocus_stdChart_zero_X
      ((mk_mem_stdChart_iff _).mpr isUnit_one)
  obtain ⟨ξT, hξ⟩ : ∃ ξT, hodgeTateMap 1 ξ = restrictToPairs (n := 1 + 1) ξT :=
    (pairRestrictBijective_relFreeAb_of_isOpenSubfunctor
      isOpenSubfunctor_offPoints).exists_hodgeTateMap_eq 1 ξ
  refine ⟨ξT, ?_, ?_⟩
  · -- `ξ` has multiplicity `1` at the point, so it maps to the point class.
    have h_point : HodgeH.map (relFreeAb.π _) ξ = pointClass 1 (affinePoint 0 0) :=
      hξ_point.map_eq_smul_pointClass.trans (one_smul k _)
    rw [← h_point, hodgeTateMap_map, hξ, restrictToPairs_map]
  · -- `restrictToPairs` is injective on the chart. By `hξ` and `hodgeTateMap_symbolClass`, it sends
    -- the two sides of the goal to `λ₁` of the two sides of `hξ_local`.
    apply (pairRestrictBijective_relFreeAb_of_isOpenSubfunctor
      (hV := .comap _ (EtaleChart.isOpenSubfunctor _))
      (isOpenSubfunctor_offPoints.preimage _)).injective_restrictToPairs
    apply_fun hodgeTateMap 1 at hξ_local
    rw [one_smul, hodgeTateMap_map, hodgeTateMap_map, hξ, hodgeTateMap_symbolClass] at hξ_local
    rw [restrictToPairs_map]
    exact hξ_local.trans (restrictToPairs_map _ _).symm

/-- Let `s` be a section of the map of pairs induced by the coordinate of the chart `0` of `ℙ¹`
(`h_section`), and let `ξT` restrict on the chart `0` to the pull-back of
`New.Variety.unitsExtClass` along that coordinate (`h_compare`). If `j'` lifts `j` followed by `s`
and the inclusion of the chart (`hj'`), then the pull-back of `unitsExtClass` along `j` is the
pull-back along `j'` of the image of `ξT` in `ℤ[ℙ¹]`. -/
lemma projSpace.map_unitsExtClass_eq_map_of_comp_eq {B : AbFunctor PadicTest}
    {s : relFreeAb (unimodular (k := k) (d := 1)) ⟶
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point))}
    (h_section : s ≫ relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le =
      𝟙 (relFreeAb (unimodular (d := 1))))
    {ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2}
    (h_compare :
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2 unitsExtClass)
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    {j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1)}
    (hj' : j' ≫ genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})) =
      j ≫ genericOver.whiskerLeft (s ≫ relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) :
    H.map genericCoeff j 2 unitsExtClass =
      H.map genericCoeff j' 2
        (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
          2 ξT) := by
  -- `r` is the inclusion of the chart; `s` is a section of the coordinate map, so `ξT` pulls back
  -- to `unitsExtClass` along `s ≫ r`.
  let r : relFreeAb _ ⟶ relFreeAb (offPoints {affinePoint 0 0}) :=
    relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl
  have h_local : H.map genericCoeff (genericOver.whiskerLeft (s ≫ r)) 2 ξT = unitsExtClass :=
    calc
      _ = H.map genericCoeff
          (genericOver.whiskerLeft
            (s ≫ relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2 unitsExtClass := by
        rw [whiskerLeft_comp, H.map_comp, h_compare]
        exact (H.map_comp ..).symm
      _ = unitsExtClass := by rw [h_section, whiskerLeft_id', H.map_id]
  calc
    _ = H.map genericCoeff (j ≫ genericOver.whiskerLeft (s ≫ r)) 2 ξT := by
      rw [H.map_comp, h_local]
    _ = H.map genericCoeff
          (j' ≫ genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0}))) 2 ξT := by
      rw [hj']
    _ = _ := H.map_comp ..

/-- The map `j` of a Toda cancellation lifts through the projective line. Let `A` be a natural map
from the perfect disc to the affine line over `B` whose values at `u` and `u⁻¹` multiply to `1` on
the torus (`hA_inv`), and let its image `a` in `R[1/p]` be invariant under the twists of the two
discs (`hA_twist`). Let `(j, y, ω)` cancel `New.Variety.unitsExtClass` in the sense of
`New.Variety.IsTodaCancellation`, for the gluing of the two discs and the map induced by `a`. Let
`ξT` be a class on tests relative to the complement of `[1 : 0]` whose restriction to the chart `0`
is the pull-back of `unitsExtClass` along the coordinate (`h_compare`). Then the pull-back of
`unitsExtClass` along `j` is the pull-back along some `j'` of the image of `ξT` in `ℤ[ℙ¹]`. -/
lemma projSpace.exists_map_eq_map_of_isTodaCancellation
    (A : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ thickeningOver ⋙ affineSpace k 1)
    (hA_inv : ∀ (c : PadicTest) (t : monoidAlg ℚ ⟶ tilt c),
      (A c ⟨discToTorus coeHom ≫ t⟩).down 0 * (A c ⟨discToTorus (-coeHom) ≫ t⟩).down 0 = 1)
    (hA_twist :
      ∀ (c : PadicTest) (i : ULift.{1} Bool) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c),
        (A ≫ whiskerRight proj (affineSpace k 1)) c ⟨discTwist epsPow i ≫ t.down⟩ =
          (A ≫ whiskerRight proj (affineSpace k 1)) c t)
    {B K Z₀ : AbFunctor PadicTest} {ε : Z₀ ⟶ genericCoeff} {y : Z₀ ⟶ K} {ω : TotalH B K}
    {j : B ⟶ genericOver ⋙ relFreeAb (unimodular (k := k) (d := 1))}
    (h_toda : IsTodaCancellation gluing (oneSub (discTwist epsPow))
      ((projFirst ≫ freeAb.map (A ≫ whiskerRight proj (affineSpace k 1))) ≫
        genericOver.whiskerLeft (relFreeAb.π unimodular))
      unitsExtClass ε j y ω)
    (ξT : H (genericOver ⋙ relFreeAb (offPoints {affinePoint 0 0})) genericCoeff 2)
    (h_compare :
      H.map genericCoeff
          (genericOver.whiskerLeft (relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl)) 2 ξT =
        H.map genericCoeff
          (genericOver.whiskerLeft
            (relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le))
          2 unitsExtClass) :
    ∃ j' : B ⟶ genericOver ⋙ freeAb.obj (projSpace k 1),
      H.map genericCoeff j 2 unitsExtClass =
        H.map genericCoeff j' 2
          (H.map genericCoeff (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})))
            2 ξT) := by
  let a : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ genericOver ⋙ affineSpace k 1 := A ≫ whiskerRight proj _
  -- `hA_twist` stated for the let `a`, the form in which `simp` meets it below.
  have ha_twist (c : PadicTest) (i : ULift.{1} Bool) (t) :
      a c ⟨discTwist epsPow i ≫ t.down⟩ = a c t :=
    hA_twist c i t
  -- `φ` maps the disc `true` to the chart `0` and the disc `false` to the chart `1`.
  let T : affineSpace k 1 ⟶ reprBy (stdChart k 1 0).coordRing :=
    ⟨fun _ ↦ ↾fun v ↦ ⟨ofHom (aeval v.1)⟩,
      fun _ _ _ ↦ by ext; congrm ⟨ofHom $((comp_aeval ..).symm)⟩⟩
  let φ : twoDiscs ⟶ genericOver ⋙ projSpace k 1 :=
    sigma.desc fun i ↦ a ≫ whiskerLeft _ (T ≫ pointMap (stdChart k 1 (cond i.down 0 1)).point)
  -- A unit `v` gives a point `[1 : v]` other than `[1 : 0]`; `r` is the inclusion of the chart `0`.
  let s :
      relFreeAb unimodular ⟶
        relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point)) :=
    relFreeAb.map T fun _ v hv ↦ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.ge _
      (.trans (congrArg _ (congrArg _ (funext (aeval_X _)))) hv)
  let r :
      relFreeAb ((offPoints {affinePoint 0 0}).preimage (pointMap (stdChart k 1 0).point)) ⟶
        relFreeAb (offPoints {affinePoint 0 0}) :=
    relFreeAb.map (pointMap (stdChart k 1 0).point) le_rfl
  -- The map `x ↦ [φ x] - [∞]` on the discs, `∞` the image of the origin of the disc `false`, lifts
  -- `j` to `j'` with values in `freeAb (projSpace k 1)`.
  obtain ⟨j', hj'⟩ :
      ∃ j',
        j' ≫ genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0})) =
          j ≫ genericOver.whiskerLeft (s ≫ r) := by
    refine h_toda.exists_lift (freeAb.map φ - origin ⟨false⟩ _ ≫ freeAb.map φ) _ _
      (hom_ext ?_) (hom_ext fun c t ↦ ?_) (hom_ext ?_)
    · -- The two charts are glued along `u ↦ u⁻¹`.
      rintro c ⟨⟨_ | _⟩, t⟩
      · simp
      simp [sub_eq_zero]
      refine congrArg FreeAbelianGroup.of (mk_eq_mk_iff_cross_mul.2 ?_)
      simp
      -- The coordinates are `aeval` of `X` only after unfolding `T`, hence `erw`.
      erw [aeval_X, aeval_X, mul_comm, ← map_mul (proj c).1, hA_inv]
      simp
    · -- `φ` is invariant under the twist, by `ha_twist`.
      simp [sub_eq_zero]
      simp [freeAb, φ, sigma.desc, ha_twist]
    · -- Modulo the complement of the point, `∞` and the whole disc `false` vanish.
      rintro c ⟨⟨_ | _⟩, t⟩
      · simp [sub_eq_zero]
        exact (relFreeAb_mk_stdChart_one_eq_zero ..).trans
          (relFreeAb_mk_stdChart_one_eq_zero ..).symm
      · simp
        exact sub_eq_self.2 (relFreeAb_mk_stdChart_one_eq_zero ..)
  -- `T` is a section of the coordinate map.
  have h_section : s ≫ relFreeAb.map _ cutsOutLocus_stdChart_zero_X.preimage_fieldLocus_not.le = 𝟙
    _ :=
    relFreeAb.hom_ext fun _ _ ↦ congrArg (relFreeAb.mk unimodular ⟨·⟩) (funext (aeval_X _))
  exact ⟨j', map_unitsExtClass_eq_map_of_comp_eq h_section h_compare hj'⟩

/-- Let `k` be a field of characteristic `0` with an embedding in `ℚ̄_p`. There is a degree-two
cohomology class `η` of the functor `S ↦ ℤ[ℙ¹(S[1/p])]` on `p`-adic tests `S` (with ring `R`,
written `S[1/p] = R[1/p]`), with coefficients `S ↦ R[1/p]` (`genericCoeff`), such that the following
hold. (a) The Hodge–Tate map `hodgeTateMap 1` sends the class of the point `[1 : 0]` to
`restrictToPairs η`. (b) For every functor `N` from `p`-adic tests to abelian groups with flat
values and every `x` in the degree-`n` cohomology of `N` with coefficients `R[1/p]`, the cup product
of `x` and `η` (paired by multiplication in `R[1/p]`) vanishes only if `x = 0`. -/
lemma projSpace.exists_hodgeTateMap_pointClass_line :
    ∃ η : H (genericOver ⋙ freeAb.obj (projSpace k 1)) genericCoeff 2,
    -- (a)
    hodgeTateMap 1 (pointClass 1 (affinePoint (k := k) (d := 1) 0 0)) = restrictToPairs η ∧
    -- (b)
    ∀ {N : AbFunctor PadicTest} {n : ℕ} [HasFlatValues N] (x : H N genericCoeff n),
      cup (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing x η (add_comm 2 n) = 0 →
        x = 0 := by
  -- `hodgeTateMap 1` of the point comes from `unitsExtClass`; `exists_isTodaCancellation`, for two
  -- perfect discs mapping to the charts of `ℙ¹`, gives a map `j` along which `unitsExtClass` comes
  -- from `η`, and `x × η = 0` then forces `x = 0`.
  obtain ⟨ξT, h_point, h_compare⟩ := exists_relative_point_class (k := k)
  let η : H (genericOver ⋙ freeAb.obj (projSpace k 1)) genericCoeff 2 :=
    H.map _ (genericOver.whiskerLeft (relFreeAb.π (offPoints {affinePoint 0 0}))) 2 ξT
  refine ⟨η, h_point, fun {N n} _ x hx ↦ ?_⟩
  -- `A` sends `u` to `[u]`; its image `a` in `R[1/p]` is invariant under the twist `charTwist`.
  obtain ⟨A, hA, hA_inv, hA_twist⟩ := exists_teichmuller_coordinate (k := k)
  let a : tilt ⋙ reprBy (monoidAlg ℚ≥0) ⟶ genericOver ⋙ affineSpace k 1 := A ≫ whiskerRight proj _
  have ha_twist (c : PadicTest) (i : ULift.{1} Bool) (t : (tilt ⋙ reprBy (monoidAlg ℚ≥0)).obj c) :
      a c ⟨discTwist epsPow i ≫ t.down⟩ = a c t := by
    obtain ⟨_ | _⟩ := i
    exacts [hA_twist c false t, hA_twist c true t]
  -- On the torus `[u]` is a unit, so a point of `unimodular` over `thickeningOver`; `W` kills the
  -- extra point of `pointOrTorus`.
  let W :
      freeAb (tiltPointsSum pointOrTorus) ⟶
        thickeningOver ⋙ freeAb (unimodular (k := k) (d := 1)).toFunctor :=
    projFirst ≫ desc
        (fun c t ↦
          .of ⟨A c ⟨discToTorus _ ≫ t.1⟩, span_eq_top_of_isUnit 0 (.of_mul_eq_one _ (hA_inv ..))⟩)
      fun _ _ f _ ↦ .symm congr(.of $(Subtype.ext (A.naturality_apply ..).symm))
  -- `one` sends every point to the unit of `genericAlg`.
  let one {X : PadicTest ⥤ Type 1} : freeAb X ⟶ genericCoeff :=
    desc (fun c _ ↦ ⟨(1 : genericAlg c)⟩) fun _ _ _ _ ↦
      congrArg _ (map_one (genericAlg.map _).1).symm
  -- `exists_isTodaCancellation` for the gluing, with `δ`, `δ'` one minus the twist and `origin`
  -- that of the disc `true`; `h_toda` says that `j^* (unitsExtClass m) = 0` kills the pull-back of
  -- `m` along `one`.
  obtain ⟨B, K, j, y, ω, h_toda⟩ := by
    refine exists_isTodaCancellation (oneSub_comp_gluing epsPow) (origin ⟨true⟩)
      (hom_ext (by simp -dsimp [discTwist_comp_evalZero]))
      ((relFreeAb.shortExact unimodular).2.map_of_exact (restrictAlong _)) shortExact_oneSubMu.2
        (f := projFirst ≫ freeAb.map a)
      (α := -W ≫ whiskerLeft _ Gm.ofCoord) (κ := projFirst ≫ one) (n := whiskerLeft _ Gm.ofCoord)
      (α₁ := -W ≫ whiskerRight proj _) (freeAb.hom_ext ?_) (freeAb.hom_ext ?_) (freeAb.hom_ext ?_)
        (freeAb.hom_ext ?_)
    · -- Both sides send a point `u` of the torus to `-[a u]`.
      rintro c ⟨⟨_ | _⟩, t⟩
      · simp [W]
      · simp [W]
        rfl
    · -- `a` is invariant under the twist.
      rintro c ⟨⟨_ | _⟩, t⟩
      · simp
      · simp [sub_eq_zero, -Bool.cond_eq_ite]
        exact congrArg FreeAbelianGroup.of (ha_twist _ ⟨true⟩ _).symm
    · -- With `μ = mulMu c 1`, which has square zero:
      -- `(1 - μ) * [ε * u] = (1 - μ) * (1 + μ) * [u] = [u]`.
      rintro c ⟨⟨_ | _⟩, t⟩
      · simp [W]
      simp [W]
      refine sub_eq_of_eq_add (Gm.ext.2 (.symm ?_))
      change (1 - mulMu c _) * _ = _
      -- The values of `W` and `one` on generators are `desc_of` only up to unfolding, hence `erw`.
      erw [desc_of, desc_of, desc_of, IsUnit.unit_spec]
      simp [hA, pointOrTorusTwist, charTwist, pointOrTorus, teichmullerLift_epsTilt, AddEquiv.ulift,
        -AddMonoidAlgebra.coe_algebraMap, -Bool.cond_eq_ite]
    · -- `Gm.ofCoord` commutes with `proj`.
      rintro c ⟨⟨_ | _⟩, t⟩ <;> simp [W]
  obtain ⟨j', h_pull⟩ :=
    exists_map_eq_map_of_isTodaCancellation A hA_inv ha_twist h_toda ξT h_compare
  -- The point goes to `1`, a unit for the multiplication of `R[1/p]`.
  have h_unit :
      tensorPoint (origin ⟨true⟩ ≫ projFirst ≫ one) genericCoeff ≫
          (genericAlg ⋙ forget₂ (CommAlg ℂ_[p]) (AlgCat ℂ_[p])).mulPairing =
        𝟙 genericCoeff := by
    ext _ ⟨⟩
    exact congrArg _ ((mul_one_add ..).trans (by simp))
  exact eq_zero_of_cup_eq_zero_of_isTodaCancellation h_toda h_unit h_pull x hx

end New.Variety

end LinePointClass

/-! ## Point classes of projective space -/

section ProjectivePointClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Finset _root_.Finset _root_.CategoryTheory.CartesianMonoidalCategory _root_.CommAlgCat _root_.Fin _root_.GRHReadable.Polynomial _root_.Polynomial

set_option backward.isDefEq.respectTransparency false

/-- All `k`-points of projective space have the same class: a global function takes the same value
at all of them. -/
lemma New.Variety.projSpace.pointClass_eq_pointClass_affinePoint {k : Type} [Field k] [CharZero k]
    {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    pointClass d z = pointClass d (affinePoint 0 0 : (projSpace k d).obj (of k k)) := by
  obtain ⟨⟨u⟩, hu⟩ := z
  refine pointClass_eq_of_functions_eq fun g ↦ ?_
  -- `val x` is the value of `g` at a point `x`; it commutes with algebra maps.
  let val {A : CommAlg k} (x : (projSpace k d).obj A) : A := (g.app A x).down 0
  have val_map {A B : CommAlg k} (ψ : A ⟶ B) (x : (projSpace k d).obj A) (y : (projSpace k d).obj B)
      (hy : y = (projSpace k d).map ψ x) : val y = ψ (val x) := by
    subst hy
    exact congrArg (fun a ↦ a.down 0) (g.naturality_apply ψ x)
  by_cases h : ∃ j, u (succ j) ≠ 0
  swap
  · -- If all coordinates but the first vanish, the point is `affinePoint 0 0`.
    simp only [not_exists, not_not] at h
    refine val_map (𝟙 _) _ _ (mk_eq_mk_iff_cross_mul.mpr ?_)
    simp [forall_fin_succ, h]
  -- The line through the two points is covered by the `k[X]`-points `x = [X : u₁ : ⋯]` and
  -- `x' = [1 : u₁ X : ⋯]`, which agree over `k[X, X⁻¹]` after `X ↦ X⁻¹`.
  obtain ⟨j, hj⟩ := h
  have h_unit : IsUnit ((cons X (C ∘ u ∘ succ) : Fin (d + 1) → k[X]) j.succ) := by simpa using hj
  let x : (projSpace k d).obj (of k k[X]) :=
    mk (cons X (C ∘ u ∘ succ)) (span_eq_top_of_isUnit j.succ h_unit)
  let x' : (projSpace k d).obj (of k k[X]) := affinePoint 0 (monomial 1 ∘ u ∘ succ)
  have glue : toLaurent (val x) = LaurentPolynomial.invert (toLaurent (val x')) := by
    refine (val_map (ofHom toLaurentAlg) x _ (mk_eq_mk_iff_cross_mul.mpr ?_)).symm.trans
      (val_map (ofHom (LaurentPolynomial.invert.toAlgHom.comp toLaurentAlg)) x' _ rfl)
    simp [forall_fin_succ]
    grind
  -- `P(T) = Q(T⁻¹)` forces `P` and `Q` to be one constant.
  obtain ⟨c, val_x, val_x'⟩ : ∃ c : k, val x = C c ∧ val x' = C c :=
    eq_C_of_toLaurent_eq _ _ glue
  -- The first point is `x` at `X = u 0`, the second is `x'` at `X = 0`.
  have hx_eval : mk u hu = (projSpace k d).map (ofHom (aeval (u 0))) x :=
    mk_eq_mk_iff_cross_mul.mpr (by simp [forall_fin_succ])
  have hx'_eval : affinePoint 0 0 = (projSpace k d).map (ofHom (aeval (0 : k))) x' :=
    mk_eq_mk_iff_cross_mul.mpr (by simp [forall_fin_succ])
  calc
    val (mk u hu) = aeval (u 0) (val x) := val_map (ofHom (aeval (u 0))) x _ hx_eval
    _ = aeval 0 (val x') := by simp [val_x, val_x']
    _ = val (affinePoint 0 0) := (val_map (ofHom (aeval 0)) x' _ hx'_eval).symm

/-- In characteristic zero, let `z` be a `k`-point of `ℙ^d` and
`lineProductMap k d : ℙ^d × ℙ¹ → ℙ^(d+1)` the map sending `([v], [w 0 : w 1])` to the point with
coordinates `w 0 * ∑ i, v i` and `(w 1 - i * w 0) * v i`. Then the pull-back along this map of the
Hodge class of the point `affinePoint 0 0 = [1 : 0 : … : 0]` of `ℙ^(d+1)` is a positive multiple `n`
of the image in the Hodge cohomology of `ℤ[ℙ^d × ℙ¹]` of the cup product (exterior-algebra
multiplication) of the classes of `z` and of `[1 : 0]` in `ℙ¹`. -/
lemma New.Variety.projSpace.exists_map_pointClass_eq_nsmul_map_cup {k : Type} [Field k] [CharZero k]
    {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    ∃ n ≠ (0 : ℕ),
      HodgeH.map (freeAb.map (lineProductMap k d)) (pointClass (d + 1) (affinePoint 0 0)) =
        n •
          HodgeH.map (freeAb.prod (projSpace k d) (projSpace k 1))
            (cup (exteriorAlg (k := k)).mulPairing (pointClass d z) (pointClass 1 (affinePoint 0 0))
              (add_comm 1 d)) := by
  classical
  let W : CommAlg k ⥤ Type 1 := MonoidalCategory.tensorObj (projSpace k d) (projSpace k 1)
  let y (j : Fin (d + 1)) : W.obj (of k k) := (affinePoint j 0, affinePoint 0 ![j])
  -- Over a local ring, a point of the fibre is one of the `y j`.
  have fibre {B : CommAlg k} {v : (projSpace k d).obj B} {u : (projSpace k 1).obj B}
      (e :
        (lineProductMap k d).app B (v, u) = (projSpace k d.succ).map structureMap (affinePoint 0 0))
      [IsLocalRing B] : ∃ j : Fin (d + 1), (v, u) = W.map structureMap (y j) := by
    induction v, u using Quot.induction_on₂
    refine exists_eq_map_affinePoint_of_mul_eq_zero _ _ fun i ↦ ?_
    simpa using mk_eq_mk_iff_cross_mul.mp e i.succ 0
  have coin :
      IsCoincidenceSet (constMap (affinePoint 0 0)) (lineProductMap k d) (univ.image y) := by
    refine ⟨fun (v, u) e ↦ ?_, forall_mem_image.mpr fun j _ ↦ ?_, fun B field (v, u) e ↦ ?_⟩
    · obtain ⟨j, hj⟩ := fibre e
      rw [hj, map_map_structureMap]
    · exact mk_eq_mk_iff_cross_mul.mpr (by simp [forall_fin_succ, Pi.single_apply])
    · let : Field B := field.toField
      exact exists_mem_image.mpr ((fibre e).imp fun j hj ↦ ⟨mem_univ j, hj⟩)
  refine ⟨#(univ.image y), by simp [Finset.ext_iff], ?_⟩
  -- The class pulls back to the sum of the classes of the points of the reduced fibre.
  rw [map_pointClass_eq_sum_of_isCoincidenceSet _ _ coin]
  -- The class of a point `(v, w)` is the product of the classes, which do not depend on the points.
  refine sum_eq_card_nsmul fun ⟨v, w⟩ _ ↦ ?_
  rw [← IsPointSum.cup_pointClass, pointClass_eq_pointClass_affinePoint v,
    pointClass_eq_pointClass_affinePoint w, pointClass_eq_pointClass_affinePoint z]

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- Let `k` be a field of characteristic zero with an embedding in `ℚ̄_p`, and let `z` be a
`k`-point of projective `d`-space. The Hodge–Tate map `hodgeTateMap d` does not kill the class
`pointClass d z` of `z` in the degree-`d` Hodge cohomology of projective `d`-space. -/
lemma New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {d : ℕ} (z : (projSpace k d).obj (of k k)) :
    hodgeTateMap d (pointClass d z) ≠ 0 := by
  -- Induct on `d`, pulling the class of `affinePoint 0 0` back along `lineProductMap k d`; `η`
  -- lifts `hodgeTateMap 1` of the class of `[1 : 0]` (`hη`), and `x × η = 0` forces `x = 0`.
  obtain ⟨η, hη, η_reg⟩ := exists_hodgeTateMap_pointClass_line (k := k)
  -- The pull-back of the class of `affinePoint 0 0` is killed by `hodgeTateMap (d + 1)` exactly if
  -- the class of `z` is killed by `hodgeTateMap d`.
  have key_iff {d} (z : (projSpace k d).obj (of k k)) :
      hodgeTateMap (d + 1)
          (.map (freeAb.map (lineProductMap k d)) (pointClass (d + 1) (affinePoint 0 0))) = 0 ↔
        hodgeTateMap d (pointClass d z) = 0 := by
    obtain ⟨ξ, hξ⟩ : ∃ ξ, hodgeTateMap d (pointClass d z) = restrictToPairs (n := d + d) ξ :=
      IsChartCovered.pairRestrictBijective.exists_hodgeTateMap_eq d (pointClass d z)
    obtain ⟨n, n_ne, hn⟩ := exists_map_pointClass_eq_nsmul_map_cup z
    -- Only the term `h = d` of the product formula survives; its coefficient is `± n * (d + 1)`.
    trans PairH.map (freeAb.prod (projSpace k d) (projSpace k 1))
      (HodgeTatePair.cross (restrictToPairs η) (restrictToPairs ξ)) = 0
    · rw [hn, map_nsmul, hodgeTateMap_map, hodgeTateMap_cup, sum_eq_single d _ (by simp)]
      · simp [n_ne, hξ, hη, ← Nat.cast_smul_eq_nsmul k, Nat.cast_add_one_ne_zero]
      · intro h _ h_ne
        simp [hodgeTateMap_pointClass_eq_zero_of_ne z h_ne]
    rw [hξ]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    -- The product comes from the product `x` of `ξ` and `η` on tests, and `η` is regular.
    let x :=
      cup (PadicTest.genericAlg ⋙ forget₂ _ (AlgCat ℂ_[p])).mulPairing ξ η (add_comm 2 (d + d))
    have restrictToPairs_x :
        restrictToPairs
            (N := (abTensor.obj (freeAb.obj (projSpace k d))).obj (freeAb.obj (projSpace k 1))) x =
        HodgeTatePair.cross (restrictToPairs η) (restrictToPairs ξ) := by
      let c := Comparison.restrict HodgeTatePair.toTest genericCoeff
      let F := HodgeTatePair.toTest ⋙ genericCoeff
      let μ : (abTensor.obj F).obj F ⟶ F := HodgeTatePair.toTest.whiskerLeft
        (PadicTest.genericAlg ⋙ forget₂ _ (AlgCat ℂ_[p])).mulPairing
      -- `abTensor_hom_ext` is given explicitly: `simp` is slow here.
      have pull_x := c.pull_cup (μ' := μ) (η := HodgeTatePair.toGeneric)
        (abTensor_hom_ext fun _ _ _ ↦ rfl) ξ η (add_comm 2 (d + d))
      exact (congrArg Abelian.Ext.toTotalH pull_x).trans (TotalH.cup_of μ ..).symm
    have x_zero : x = 0 := by
      refine IsChartCovered.pairRestrictBijective.injective_restrictToPairs.comp
        (IsCohomEquiv.of_isIso ..).1
        ((restrictToPairs_map (freeAb.prod (projSpace k d) (projSpace k 1)) x).trans ?_)
      simpa [restrictToPairs_x] using h
    rw [η_reg (N := _ ⋙ freeAb.obj (projSpace k d)) ξ x_zero, map_zero]
  induction d with
  | succ d ih =>
    rw [pointClass_eq_pointClass_affinePoint z]
    intro h_zero
    have h_pullback_zero :
        hodgeTateMap (d + 1)
          (.map (freeAb.map (lineProductMap k d)) (pointClass (d + 1) (affinePoint 0 0))) = 0 := by
      rw [hodgeTateMap_map, h_zero, map_zero]
    exact ih (affinePoint 0 0) ((key_iff _).1 h_pullback_zero)
  | zero =>
    -- Here `lineProductMap k 0` has a section `σ`, so `key_iff` would give `η = 0`.
    intro h
    let σ : projSpace k 1 ⟶ MonoidalCategory.tensorObj (projSpace k 0) (projSpace k 1) :=
      lift (constMap (affinePoint 0 0)) (𝟙 _)
    have σ_mul : σ ≫ lineProductMap k 0 = 𝟙 _ := by
      ext _ ⟨⟩
      exact mk_eq_mk_iff_cross_mul.2 (by simp)
    have η_zero : η = 0 := by
      have h_pullback := congrArg (PairH.map (freeAb.map σ)) ((key_iff z).2 h)
      -- Since `σ` is a section, the left side is `hodgeTateMap 1` of the class of `[1 : 0]`, the
      -- restriction of `η`.
      erw [← hodgeTateMap_map, ← HodgeH.map_comp, ← freeAb.map_comp, σ_mul, freeAb.map_id, H.map_id,
        hη, map_zero,
        map_eq_zero_iff _ IsChartCovered.pairRestrictBijective.injective_restrictToPairs]
        at h_pullback
      exact h_pullback
    -- Then every class on tests vanishes, so the coefficients `genericCoeff` are zero; but `1 ≠ 0`
    -- at the test `T`.
    have id_zero : 𝟙 genericCoeff = 0 := by simpa [cup, η_zero] using η_reg (.mk₀ (𝟙 genericCoeff))
    let T : PadicTest := ⟨Unit, _, Pi.constRingHom ..⟩
    have h_one_eq_zero : algebraMap T.ProdRing T.GenericRing 1 = 0 :=
      congr(($(id_zero).1 T ⟨algebraMap T.ProdRing T.GenericRing 1⟩).1)
    simpa using T.eq_zero_of_algebraMap_genericRing 1 h_one_eq_zero

end ProjectivePointClass

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.LinearIndependence
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.CommAlg end GRHReadable.New.Variety.CommAlg
namespace GRHReadable.New.Variety.CutsOutLocus end GRHReadable.New.Variety.CutsOutLocus
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.New.Variety.IsCoordsWithUnit end GRHReadable.New.Variety.IsCoordsWithUnit
namespace GRHReadable.New.Variety.projSpace end GRHReadable.New.Variety.projSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge–Tate map keeps classes of points on a projective variety linearly independent

Let `k` be an algebraically closed field with a map to `Q̄_p`, and let `Y` be a projectively
embedded scheme whose points over `k`-algebras (`New.Variety.algPointsOf`; `PointsIn Y A` is the set
of points of `Y` with values in a `k`-algebra `A`, and `structureMap` is the map `k ⟶ A`) are
covered by charts with `d` étale coordinates (`New.Variety.HasAtlas`). The Hodge–Tate map
`New.Variety.hodgeTateMap d` sends the distinct classes of `k`-points of `Y` to linearly independent
elements.

* `New.Variety.linearIndepOn_hodgeTateMap_pointClass`: the main result.
* `New.Variety.exists_map_separating_class`: for a `k`-point `z₀` and finitely many other points, a
  map `j` to `Y` whose pull-back kills the classes that differ from that of `z₀` and keeps the
  Hodge–Tate image of the class of `z₀` non-zero.

The map `j` is an open part of the graph of a linear projection of the component of `z₀` to
projective space, chosen by Noether normalisation (`New.Variety.exists_generic_chart`,
`New.Variety.exists_etale_projection`). Over a suitable `k`-point `Q` of projective space the
projection is étale and its fibre consists of points with the class of `z₀`. Pull-back along the
projection is injective and the Hodge–Tate image of the class of `Q` is non-zero, so the Hodge–Tate
image of the class of `z₀` is non-zero too.

Notions from other files:
* `New.Variety.pointClass d z`: the class of the `k`-point `z` in the Hodge cohomology of degree
  `d`.
* `New.Variety.IsCoordsWithUnit L x v`: `v` is a vector of homogeneous coordinates of the point `x`
  for the embedding `L`, and some entry of `v` is a unit.
* `New.Variety.CutsOutLocus.IsHomogeneousSolution k g v`: every homogeneous polynomial over `k` that
  vanishes at `g` vanishes at `v`, that is, `v` lies on the cone cut out at `g`.
* `New.Variety.CutsOutLocus.IsNoetherNormalization Λ g`: the values `evalForms Λ g` of the linear
  forms `Λ j` satisfy no non-zero homogeneous relation, and the cone of `g` is integral over them.
* `New.Variety.EtaleChart d X`: a `k`-algebra `c.coordRing` with `d` étale coordinates and a point
  `c.point` of `X` with values in `c.coordRing`, whose images `c.locus` (the points
  `X.map φ c.point`) make its spectrum an open subfunctor of `X`.

## Relation to the literature

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
This file proves only that the Hodge–Tate images of the distinct point classes are linearly
independent, without duality or a trace map. Non-vanishing on projective space is imported
(`New.Variety.projSpace.hodgeTateMap_pointClass_ne_zero`) and carried to a smooth projective variety
by transfer along a finite linear projection. Source: Faltings, p-adic Hodge theory, JAMS 1 (1988)
(compatibility with traces and cycle classes); for transfer, Suslin–Voevodsky, Singular homology of
abstract algebraic varieties, Invent. Math. 123 (1996), §§4–6.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CommAlgCat _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.CutsOutLocus _root_.GRHReadable.New.Variety.IsCoordsWithUnit _root_.GRHReadable.New.Variety.projSpace _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.RingHom _root_.Fin _root_.GRHReadable.New.Variety.CommAlg _root_.IsLocalization _root_.IsLocalization.Away _root_.Field _root_.Submodule _root_.Algebra _root_.CategoryTheory.Algebra _root_.Field.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.EtaleChart _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

/-- Let `O` be separated and covered by charts of dimension `n`, with a map `proj` to projective
space `ℙⁿ` such that pull-back along `proj` is injective on the `genericCoeff` classes of degree
`n + n` (`h_inj`). If the fibre of `proj` over a `k`-point `Q` is a finite reduced set `t` of points
whose classes all equal `c`, then the Hodge–Tate map does not kill `c`. -/
lemma New.Variety.hodgeTateMap_ne_zero_of_isCoincidenceSet {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] {n : ℕ} {O : CommAlg k ⥤ Type 1} [IsSeparatedFunctor O]
    [IsChartCovered n O] (proj : O ⟶ projSpace k n)
    (h_inj : Function.Injective
      (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map proj)) (n + n)))
    (Q : (projSpace k n).obj (of k k)) (t : Finset (O.obj (of k k)))
    (ht : IsCoincidenceSet (constMap Q) proj t) (c : HodgeH (freeAb.obj O) n)
    (h_class : ∀ y ∈ t, pointClass n y = c) :
    hodgeTateMap n c ≠ 0 := by
  intro h_zero
  -- The Hodge–Tate image of the class of `Q` is `restrictToPairs η`. Its pull-back along `proj` is
  -- the sum over `t` of `hodgeTateMap n c`, which is zero; so `η = 0`, against the non-vanishing
  -- on `ℙⁿ`.
  obtain ⟨η, hη⟩ := IsChartCovered.pairRestrictBijective.exists_hodgeTateMap_eq n (pointClass n Q)
  have h_sum : hodgeTateMap n (∑ y ∈ t, pointClass n y) = 0 := by
    simp [sum_congr rfl h_class, h_zero]
  have hη₀ : η = 0 := by
    refine h_inj (IsChartCovered.pairRestrictBijective.injective_restrictToPairs ?_)
    rw [restrictToPairs_map, ← hη, ← hodgeTateMap_map, map_pointClass_eq_sum Q proj t ht, h_sum,
      map_zero, map_zero]
  exact hodgeTateMap_pointClass_ne_zero Q (by rw [hη, hη₀, map_zero])

/-- Let `k` be algebraically closed of characteristic zero with an embedding in Q̄_p, and let `Y` be
a scheme over Spec `R`, embedded in projective space by `L` and having an atlas of étale charts of
dimension `d`. Let `pointClass d z` denote the class of a `k`-point `z` of `Y` in degree-`d` Hodge
cohomology. Then for a `k`-point `z₀` and a finite set `T` of `k`-points, there are a functor `W`
from `k`-algebras to sets and a map `j : W ⟶ Y` with two properties: pull-back along `j` kills the
class of every point of `T` whose class differs from that of `z₀`, and the Hodge–Tate map
`hodgeTateMap d` does not kill the pull-back of the class of `z₀`. -/
lemma New.Variety.exists_map_separating_class {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k]
    [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k] {Y : Over (AlgebraicGeometry.Spec R)}
    {d : ℕ} [HasAtlas d (algPointsOf k R Y)] {ι : Type} [Finite ι] (L : LineBundle Y.left ι)
    [Fact (L.IsProjEmbedding Y.hom)] (z₀ : PointsIn Y (of k k)) {T : Set (PointsIn Y (of k k))}
    (hT : T.Finite) :
    ∃ (W : CommAlg k ⥤ Type 1) (j : W ⟶ algPointsOf k R Y),
      hodgeTateMap d (HodgeH.map (freeAb.map j) (pointClass d z₀)) ≠ 0 ∧
      ∀ z ∈ T,
        pointClass d z ≠ pointClass d z₀ → HodgeH.map (freeAb.map j) (pointClass d z) = 0 := by
  -- Project the component of `z₀` by a Noether normalisation `Λ`. Over a point `Q` the class of
  -- `Q` pulls back to points with the class of `z₀`; pull-back along the projection is injective.
  obtain ⟨c, F, _, _, κ, w₀, n, Λ, v₀, ⟨hκ, hw₀, hw₀₁, hΛ, hz₀, hv₀⟩⟩ :=
    exists_generic_chart (d := d) L z₀
  obtain ⟨rfl, U, w, q, hw, hw_hom, hw₁, hU, h_fibre⟩ := exists_etale_projection c hκ hw₀ hw₀₁ hΛ
  have hg : IsCoordsWithUnit L (PointsIn.map κ c.point) (κ ∘ w₀) := hw₀.comp κ
  let Q : (projSpace k n).obj (of k k) := projSpace.affinePoint 0 q
  -- `Γ` is the graph of the projection; its first projection `π` is injective.
  let Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k n) :=
    ⟨fun _ x ↦ ∃ v h, IsCoordsWithUnit L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h,
      fun φ _ ⟨v, _, hv, e⟩ ↦ ⟨φ ∘ v, evalForms_map Λ φ.hom' _ ▸ ⟨_, hv.comp φ, congrArg _ e⟩⟩⟩
  let π : Γ.toFunctor ⟶ algPointsOf k R Y := Γ.ι ≫ fst (algPointsOf k R Y) (projSpace k n)
  have h_mono : Mono π := mono_of_app_injective <| by
    rintro A ⟨⟨⟩, v, _, hv, ⟨⟩⟩ ⟨⟨⟩, v', _, hv', ⟨⟩⟩ ⟨⟩
    obtain ⟨u, rfl⟩ : ∃ u : Aˣ, u • v = v' := hv.exists_unit_smul_eq hv'
    congrm ⟨(_, $(mk_eq_mk_iff_exists_unit.mpr ⟨u, (evalForms_smul _).symm⟩)), _⟩
  -- `O` is `Γ` without the points of `T` of another class and the points over `Q` outside `U`.
  let O : Subfunctor Γ.toFunctor :=
    (offPoints (T \ pointClass n ⁻¹' {pointClass n z₀})).preimage π ⊓
      fieldLocus fun K x ↦ (constMap Q).app K x = x.val.2 → x.val.1 ∈ U.locus.obj K
  let j : O.toFunctor ⟶ algPointsOf k R Y := O.ι ≫ π
  have hj (A : CommAlg k) : Function.Injective (j.app A) := injective_of_mono _
  have hΓ : IsChartCovered n Γ.toFunctor := isChartCovered_graph_projection fun _ _ ↦ .rfl
  -- `O` is open in `Γ`, as `T` is finite, projective space is separated and `U` is open.
  have h_open : IsOpenSubfunctor (Subfunctor.range O.ι) := by
    rw [O.range_ι]
    have h_finite : _root_.Finite ↑(T \ pointClass n ⁻¹' {pointClass n z₀}) := hT.sdiff
    exact .inf (isOpenSubfunctor_offPoints.preimage _)
      (isOpenSubfunctor_fieldLocus_eq_imp_mem (constMap Q)
        (Γ.ι ≫ SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k n))
        (U.isOpenSubfunctor.preimage π))
  have hO : IsChartCovered n O.toFunctor := IsChartCovered.comap O.ι h_open
  -- `U` is also a chart `C` of `O`, and it contains all points of `O` over `Q`.
  let C : EtaleChart n O.toFunctor :=
    U.comap j ⟨⟨(_, _), _, span_eq_top_of_isUnit 0 (by simp [hw₁]), hw, rfl⟩,
      mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hw hw_hom T,
      fun _ φ _ _ ↦ ⟨⟨φ⟩, rfl⟩⟩ rfl
  have h_over {A : CommAlg k} {y : O.toFunctor.obj A}
      (hy : y.val.val.2 = (projSpace k n).map structureMap Q) : y ∈ C.locus.obj A :=
    (U.range_pointMap_eq_preimage_locus j rfl).ge _ <|
      U.isOpenSubfunctor.fieldLocus_le _ fun K φ hK ↦
      y.prop.2 K φ hK (show (projSpace k n).map structureMap Q = (projSpace k n).map φ y.val.val.2
        by rw [hy, map_map_structureMap])
  -- The fibre over `Q` is finite and reduced: a tangent vector in it fixes the coordinates of `U`.
  let proj : O.toFunctor ⟶ projSpace k n :=
    O.ι ≫ Γ.ι ≫ SemiCartesianMonoidalCategory.snd (algPointsOf k R Y) (projSpace k n)
  obtain ⟨t, ht⟩ :
      ∃ t : Finset (O.toFunctor.obj (of k k)), IsCoincidenceSet (constMap Q) proj t := by
    refine exists_isCoincidenceSet _ _ (fun y hy ↦ ?_) ![C] fun _ _ _ hy ↦ ⟨0, h_over hy⟩
    obtain ⟨⟨ψ : U.coordRing ⟶ _⟩, ⟨⟩⟩ : y ∈ C.locus.obj (of k (DualNumber k)) := h_over hy
    have hψ : (ψ ≫ SqZeroExt.fst) ≫ structureMap = ψ := by
      refine U.lift_unique (π := SqZeroExt.fst) fst_surjective_and_kerIdeal_sq_eq_bot (by rfl)
        fun i ↦ ?_
      have h_coord := mk_eq_mk_iff_cross_mul (v := ψ ∘ _).mp hy i.succ 0
      simp [hw₁, hU] at h_coord ⊢
      erw [h_coord]
      rfl
    erw [← Functor.map_comp_apply, hψ]
    rfl
  have h_sep : IsSeparatedFunctor O.toFunctor := isSeparatedFunctor_of_injective j hj
  -- Pull-back along `proj` is injective, by the Noether normalisation `Λ`.
  have h_inj :
      Function.Injective
        (H.map genericCoeff (genericOver.whiskerLeft (freeAb.map proj)) (n + n)) :=
    hΛ.pullback_injective hg (O := O) fun hv hx ↦
      ⟨⟨_, _, hx, rfl⟩, mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hx hv _, fun K φ hK e ↦ by
        obtain ⟨u, hu⟩ := mk_eq_mk_iff_exists_unit.mp e.symm
        exact h_fibre K hK _ _ (hv.smul _ _) (by simpa using! hu) (hx.map_unit_smul φ u)⟩
  refine ⟨O.toFunctor, j, ?_, fun z hz h_ne ↦ ?_⟩
  · -- A point `y` of `t` lies in `U`, so `j y` has the class of `z₀`. The fibre of `j` over
    -- `j y` is `{y}`, so the class of `y` is the pull-back of the class of `z₀`.
    refine hodgeTateMap_ne_zero_of_isCoincidenceSet proj h_inj Q t ht _ fun y hy ↦ ?_
    obtain ⟨-, h_t_mem, -⟩ := ht
    obtain ⟨ζ, hζ⟩ : y ∈ C.locus.obj (of k k) := h_over (h_t_mem y hy)
    -- `ζ` sends the point of `U` to `j y`, so `j y` avoids the points of another class.
    have h_point : (algPointsOf k R Y).map ζ.down U.point =
        (algPointsOf k R Y).map structureMap (j.app (of k k) y) := by
      simp [← hζ]
      rfl
    have h_eq : pointClass n (j.app (of k k) y) = pointClass n z₀ := by
      by_contra h_ne
      exact mem_offPoints_of_isHomogeneousSolution hg hz₀ hv₀ hw hw_hom {j.app _ y} _ ζ.down
        (toIsField k) ⟨_, ⟨rfl, h_ne⟩, h_point⟩
    rw [← h_eq, map_pointClass_app_of_injective j hj y]
  · -- No point of `O` lies over `z`, as `O` avoids the points of `T` of another class.
    refine map_pointClass_eq_zero_of_injective j hj z fun K hK y hy ↦ ?_
    obtain ⟨h_off, -⟩ := y.prop
    exact (mem_offPoints_iff hK).mp h_off ⟨z, ⟨hz, h_ne⟩, hy⟩

/-- Let `k` be an algebraically closed field with a map to `Q̄_p` and `Y` a projectively embedded
scheme over `R` whose points in `k`-algebras have an atlas of dimension `d`. Then the Hodge–Tate
map of weight `d` sends the distinct classes of `k`-points to linearly independent elements. -/
lemma New.Variety.linearIndepOn_hodgeTateMap_pointClass {p : ℕ} {k : Type} [Field k]
    [EmbeddedInQpBar p k] [IsAlgClosed k] {R : CommRingCat} [Algebra R.carrier k]
    {Y : Over (AlgebraicGeometry.Spec R)} {d : ℕ} [hX : HasAtlas d (algPointsOf k R Y)]
    (hE : HasProjEmbedding Y.hom) :
    LinearIndepOn k (hodgeTateMap d) (Set.range (pointClass (X := algPointsOf k R Y) d)) := by
  obtain @⟨ι, L, h_finite, hL⟩ := hE
  have h_fact : Fact (L.IsProjEmbedding Y.hom) := ⟨hL⟩
  -- Suppose that the image of the class of `z` is a combination of the images of other classes.
  simp_rw [linearIndepOn_iff_notMem_span, ← Set.image_compl_preimage, Set.image_image,
    mem_span_image_iff_exists_fun]
  rintro _ ⟨z, rfl⟩ ⟨t, ht, n, h_sum⟩
  -- Pull the relation `h_sum` back along `j`: its left side dies, its right side does not.
  obtain ⟨W, j, h_ne, h_kill⟩ := exists_map_separating_class (d := d) L z t.finite_toSet
  have h_zero (i : t) : HodgeH.map (freeAb.map j) (pointClass d i.val) = 0 :=
    h_kill i i.prop (ht i.prop)
  have h_pull : PairH.map (freeAb.map j) (hodgeTateMap d (pointClass d z)) = 0 := by
    simp [← h_sum, ← hodgeTateMap_map, h_zero]
  exact h_ne ((hodgeTateMap_map ..).trans h_pull)
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.WoodsHole
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Woods Hole (half of Atiyah–Bott): maps killed under λ_h on Hodge classes are h-null

The main theorem, `New.Variety.ellAdicCohom.woods_hole`: if a combination `∑ b_i u_i` of maps
`W → Y` kills all Hodge classes of `Y` under the Hodge–Tate map `λ_h` (`New.Variety.hodgeTateMap`),
then for every `c : W → Y` the local terms of weight `h` at the coincidences of `c` and the `u_i`
add up to zero (`New.Variety.IsNullFamily`). The proof pulls back the diagonal class of
`New.Variety.exists_diagonal_local_terms`, writes it as a sum of cross products
(`New.Variety.kunneth`) and takes the coefficient of `t ^ h` in the scaling parameter `t`: a linear
form does this (`Polynomial.exists_dual_eval_mul_eq_coeff_mul`), the pull-back of a cross product is
`New.Variety.map_scaledGraph_baseChange_cross`, and
`New.Variety.sum_mul_hodgeTateMap_scaledGraph_eq_zero` is the vanishing of the weighted sum.
`New.Variety.HodgeH` is Hodge cohomology, `New.Variety.algPoints` the functor of points, and
`New.Variety.HasAtlas` a finite cover by charts with `d` étale coordinates.

## Overview of this theory

Throughout, `ℓ` is a fixed prime. Cohomology of a functor `X` to sets, with coefficients in a
functor `F` to abelian groups, is `Extⁿ(ℤ[X], F)`. Here `ℤ[X]` is the free abelian group functor on
`X`, and the Ext is taken in functors on test objects: rings, or pairs of a ring and a module.

On absolutely integrally closed rings `A` (every monic polynomial of positive degree has a root),
locally constant functions on `Spec A` give `𝔽_ℓ`-cohomology. Their Witt vectors give
`ℤ_ℓ`-cohomology. `New.Variety.ellAdicCohom` is `X ↦ ℚ_ℓ ⊗ Hⁿ(X ×_R Ω, ℤ_ℓ)`, for `X` over a ring
`R` and an `R`-algebra `Ω`. Test objects may also be pairs `(B, M)` of a `k`-algebra `B` and a
`B`-module `M`. On these, `New.Variety.HodgeH` of a functor `N` in degree `q` is `Ext^q` from
`(B, M) ↦ N(B ⊕ M)` to `(B, M) ↦ ⋀_B M`.

* `New.Variety.IsProperOver.proper_base_change`: let `A` be an absolutely integrally closed local
  domain that is a valuation ring, with `ℓ` a unit in `A`. Let `Y` be proper over `Spec A`. Then
  restriction from `Y` to its closed fibre is bijective on `𝔽_ℓ`-cohomology in every degree.
* `New.Variety.isTestCohomEquiv_baseChangeTransition`: let `A` be a valuation ring of an algebraic
  closure `ℚ̄` of `ℚ`, with a prime `p` in its maximal ideal and `ℓ` a unit. Let `A` be an algebra
  over a ring `R`, and let `Y` over `R` be built from charts étale over tori
  (`New.Variety.IsCharted`). Then pull-back `Hⁿ(Y_A, 𝔽_ℓ) → Hⁿ(Y_ℚ̄, 𝔽_ℓ)` is bijective for all `n`.
* `New.Variety.ellAdicCohom.woods_hole`: let `R ⊆ E → k ⊆ ℚ̄_p`, with `E` a field of characteristic
  0 and `k` algebraically closed. Let `Y` be proper and `W` projective over `R`. Let `Y` over `E`
  and `W` over `k` have atlases of dimension `d`. Let `uᵢ : W ⟶ Y` be maps, and let `bᵢ ∈ k` be
  almost all zero. Let `λ_h` be the Hodge–Tate map `New.Variety.hodgeTateMap h`. Assume that
  `h > d`, or that `∑ bᵢ λ_h(uᵢ^* x) = 0`, read over `k`, for all `x` of degree at most `d` in
  `HodgeH` of `Y` over `E`. Then `New.Variety.IsNullFamily` holds: for `c : W ⟶ Y`, if each
  coincidence `c y = uᵢ y`, `y ∈ W(k)`, has a tangent polynomial `P` with `P(1) ≠ 0`, the terms
  `bᵢ · (coefficient of degree h of P) / P(1)` add up to zero.

These replace proper base change (SGA 4, XII) and smooth base change (SGA 4), here with coefficients
`𝔽_ℓ` over such rings. They also replace half of the holomorphic Lefschetz (Woods Hole) formula of
Atiyah and Bott, for `h`-forms and correspondences. No comparison with étale or coherent cohomology
is stated.

Structure of the development. `Etale`: descent, Mayer–Vietoris, limits, `ℓ`-adic coefficients.
`ProperBaseChange`: cover `X` by points with values in valuation rings, and reduce to the valuation
rings of a single field. `LerayHirsch`, `TorsionTheories`, `ProjectiveLine`: `1` and the first Chern
class of `O(1)` form a basis of the cohomology of `ℙ¹`. With duality from `Lib.PadicComparison`,
`SmoothBaseChange` follows. `Hodge`: point classes, the Künneth formula, local terms of the
diagonal. `PointClass`: the Hodge–Tate map of `Lib.PadicComparison` keeps distinct point classes
independent, by reduction to `ℙᵈ` and `ℙ¹`.

## This file

Notions from other files:
* `New.Variety.HodgeH.baseChange`: Base change: for an E-algebra k, the additive map from the Hodge
  cohomology over E of N to that over k of N restricted to k-algebras.

## Relation to the literature

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. No trace is computed here. The statement is that if a combination of pull-backs
kills the Hodge classes of degree at most the dimension d under the Hodge–Tate map λ_h, then the z^h
coefficients of the local terms det(1−zA)/det(1−A) at simple coincidences add up to zero. Source:
M. F. Atiyah, R. Bott, A Lefschetz fixed point formula for elliptic complexes II, Ann. of Math. 88
(1968) 451-491; G. Kondyrev, A. Prikhodko, Holomorphic Atiyah-Bott formula for correspondences,
Arnold Math. J. (2022); SGA5 III 6.12.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.CategoryTheory.CartesianMonoidalCategory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- The vanishing half of the Woods Hole argument. Let `u i : W ⟶ Y` be maps over `R` and `b i ∈ k`
almost all zero. Assume that `Y` over `E` (`algPointsOf E R Y`, the functor of `E`-algebra points of
`Y`) has an atlas of dimension `d`, and that `h > d` or the sum of the `b i • λ_h ((u i)^* x)` is
zero for the Hodge classes `x` of `Y` of degree at most `d`, where `λ_h` is the Hodge–Tate map
`hodgeTateMap`. Let `c : W ⟶ Y`, and let `φ` be a linear form on `PairH` of `W`, the target of
`λ_d`: total cohomology on pairs `(S, M)` of `Z[W](B_{S,M})` with coefficients `S[1/p]`. Let `L` be
a linear form on `k → k` that reads off the coefficient of `t ^ h` on polynomial functions. Then for
every class `z` of `Y × Y`, the sum over `i` of `b i` times `L` of `t ↦ φ (λ_d (Φ t i z))` is zero.
Here `Φ t i z` is `z` pulled back along `(u i ∘ s_t, c)` (`New.Variety.scaledGraph`), with
`s_t : (a, m) ↦ (a, t m)` on the square-zero extension `B ⊕ M` of a `k`-algebra `B`. -/
lemma New.Variety.sum_mul_hodgeTateMap_scaledGraph_eq_zero {p : ℕ} {A : Type*} {E k : Type}
    {d h : ℕ} {I : Type} [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k]
    [IsAlgClosed k] [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0)
    (c : W ⟶ Y) (φ : Module.Dual k (PairH (freeAb (algPointsOf k (CommRingCat.of R) W))))
    (L : Module.Dual k (k → k))
    (hL : ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a)
    (z : HodgeH (freeAb.obj
      (algPointsOf E (CommRingCat.of R) Y ⊗ algPointsOf E (CommRingCat.of R) Y)) d) :
    ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d
      (H.map hodgeCoeff (freeAb.map (scaledGraph t ((algPoints k (CommRingCat.of R)).map (u i))
        ((algPoints k (CommRingCat.of R)).map c))) d (HodgeH.baseChange z)))) = 0 := by
  let XY : CommAlg E ⥤ Type 1 := algPointsOf E (CommRingCat.of R) Y
  let XW : CommAlg k ⥤ Type 1 := algPointsOf k (CommRingCat.of R) W
  let D (f : W ⟶ Y) : XW ⟶ restrictAlg E k ⋙ XY := (algPoints k (CommRingCat.of R)).map f
  -- `Φ t i` is base change to `k` followed by pull-back along `(u i ∘ s_t, c)`.
  let Φ (t : k) (i : b.support) : HodgeH (freeAb.obj (XY ⊗ XY)) d →+ HodgeH (freeAb XW) d :=
    (H.map hodgeCoeff (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  -- restate the goal with `Φ`, and `φ`, `z` in terms of `XW`, `XY`
  revert φ z
  intro (φ : Module.Dual k (PairH (freeAb XW))) (z : HodgeH (freeAb.obj (XY ⊗ XY)) d)
  show ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d (Φ t i z))) = 0
  -- the diagonal of `W`, followed by the map to the tensor square
  let diag := freeAb.map (lift (𝟙 _) (𝟙 _)) ≫ freeAb.prod XW XW
  -- `z` is a finite sum of cross products (`kunneth`); on each, `L` keeps the part of weight `h`.
  induction kunneth z using AddSubmonoid.closure_induction_left with
  | zero => simp [← Pi.zero_def]
  | add_left g hg z _ ih =>
    obtain ⟨q, q', e, x, y, rfl⟩ := hg
    -- on a cross product `x × y` the pull-back is `s_t (u i)^* x × c^* y` restricted to the
    -- diagonal (`map_scaledGraph_baseChange_cross`), and `hodgeTateMap_cup` expands its `λ_d`
    have h_lam (t : k) (i : b.support) :
        hodgeTateMap d
            (Φ t i (HodgeH.map (freeAb.prod XY XY) (cup exteriorAlg.mulPairing x y e :))) =
          PairH.map diag (∑ j ∈ range (d + 1),
            (d.choose j • (-1 : k) ^ ((q + j) * (d - j)) • HodgeTatePair.cross
              (hodgeTateMap (d - j) (.map (freeAbMap (D c)) y.baseChange)))
              (hodgeTateMap j (.scale t (.map (freeAbMap (D (u i))) x.baseChange)))) := by
      -- `refine` sees through `Φ`, which `rw` does not
      refine (congrArg (hodgeTateMap d)
        (map_scaledGraph_baseChange_cross (D (u i)) (D c) t e x y)).trans ?_
      rw [hodgeTateMap_map, hodgeTateMap_cup]
    -- the sum of `h_null`, read through the pull-backs along `D (u i)`
    have h_wt (hd : h ≤ d) :
        ∑ i : b.support, b i • hodgeTateMap h (.map (freeAbMap (D (u i))) x.baseChange) = 0 := by
      -- `using!`: `h_null` pulls back along `algPoints E` then restricts, `D` along `algPoints k`;
      -- the two agree only by unfolding
      simpa using! (sum_attach b.support _).trans (h_null hd q (by omega) x)
    -- By `hodgeTateMap_scale` the term of weight `j` carries `t ^ j`, so `L` keeps the term of
    -- weight `h` of the sum over `i` (none if `h > d`): the image under `M` of the sum in `h_wt`,
    -- with `M = φ ∘ diag ∘ (cross with λ_{d - h} (c^* y))` scaled as in `hodgeTateMap_cup`
    let M : PairH (freeAb XW) →ₗ[k] k := φ ∘ₗ PairH.map diag ∘ₗ
      (d.choose h • (-1 : k) ^ ((q + h) * (d - h)) • HodgeTatePair.cross
        (hodgeTateMap (d - h) (HodgeH.map (freeAbMap (D c)) y.baseChange)))
    -- `using!`: the two sides agree only up to unfolding in implicit arguments
    simpa [M, h_lam, ih, hL, hodgeTateMap_scale, ← Pi.add_def, ← sum_fn, mul_add, sum_add_distrib,
      -univ_eq_attach, -LinearMap.smul_apply, -LinearMap.coe_smul, ← eval_X_pow (R := k),
      -eval_pow] using! fun hd ↦ congrArg M (h_wt hd)

/-- Half of the Atiyah–Bott formula. Let `Y` be proper and `W` projective over `R`, a subalgebra of
`E`; let `R → E → k → ℚ̄_p` with `E`, `k` fields of characteristic 0 and `k` algebraically closed
(`EmbeddedInQpBar p k`); let `Y` over `E` and `W` over `k` have atlases of dimension `d`
(`New.Variety.HasAtlas`: finitely many charts with `d` étale coordinates). Let `u i : W ⟶ Y` be maps
and `b i ∈ k` almost all zero. Assume that `h > d`, or that `∑ b i • λ_h ((u i)^* x) = 0` for every
Hodge class `x` of `Y` over `E` of degree `q ≤ d`, read over `k`, with `λ_h` the Hodge–Tate map
`New.Variety.hodgeTateMap h`. Then `∑ b i [u i]` is `h`-null: for every `c : W ⟶ Y`, the local terms
of weight `h` at the coincidences of `c` and the `u i` add up to zero (`New.Variety.IsNullFamily`).
-/
lemma New.Variety.ellAdicCohom.woods_hole {p : ℕ} {A : Type*} {E k : Type} {d h : ℕ} {I : Type}
    [CommRing A] [Field E] [CharZero E] [Algebra A E] [Field k] [IsAlgClosed k]
    [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E}
    {W Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] {u : I → (W ⟶ Y)} {b : I →₀ k}
    (hY_atlas : HasAtlas d (algPointsOf E (CommRingCat.of R) Y))
    (hW_atlas : HasAtlas d (algPointsOf k (CommRingCat.of R) W))
    (h_proj : HasProjEmbedding W.hom)
    (h_null : h ≤ d → ∀ q : ℕ, q ≤ d →
      ∀ x : HodgeH (freeAb.obj ((algPoints E (CommRingCat.of R)).obj Y)) q,
        (b.linearCombination k fun i : I ↦
          hodgeTateMap h (x.map (freeAb.map
            ((algPoints E (CommRingCat.of R)).map (u i)))).baseChange) = 0) :
    IsNullFamily u b d h := by
  -- Pull the diagonal class `δ` back along `(u i ∘ s_t, c)`, apply a linear form
  -- `φ ∘ hodgeTateMap d` that is `1` on point classes, take the coefficient of `t ^ h` and sum with
  -- weights `b i`. By `exists_diagonal_local_terms` this is the sum of the local terms; `kunneth`
  -- and `h_null` make it zero.
  let XY : CommAlg E ⥤ Type 1 := algPointsOf E (CommRingCat.of R) Y
  let XW : CommAlg k ⥤ Type 1 := algPointsOf k (CommRingCat.of R) W
  let D (f : W ⟶ Y) : XW ⟶ restrictAlg E k ⋙ XY := (algPoints k (CommRingCat.of R)).map f
  -- `IsNullFamily`: given `c`, the set `S` of pairs `(i, y)` with `c y = u i y` at a `k`-point
  -- `y`, and tangent polynomials `P` with `P(1) ≠ 0` at them (`hP`), the local terms add up to zero
  intro (c : W ⟶ Y) S (P : (Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) → k[X])
    (hP : ∀ y ∈ S, IsTangentPoly d (D c) (D (u y.fst)) y.snd (P y) ∧ (P y).eval 1 ≠ 0)
  -- `δ` is the class of the diagonal; `hδ` computes its pull-backs (`exists_diagonal_local_terms`)
  obtain ⟨δ, hδ⟩ := exists_diagonal_local_terms hY_atlas
  obtain ⟨φ, hφ⟩ :
      ∃ φ : Module.Dual k (PairH (freeAb XW)), ∀ z ∈ Set.range (pointClass d),
        φ (hodgeTateMap d z) = 1 :=
    Module.exists_dual_forall_apply_eq_one (linearIndepOn_hodgeTateMap_pointClass h_proj)
  -- a linear form on functions `k → k` that gives the coefficient of `t ^ h` on polynomial ones
  obtain ⟨L, hL⟩ : ∃ L : Module.Dual k (k → k),
      ∀ (Q : k[X]) (a : k), L (fun t : k ↦ Q.eval t * a) = Q.coeff h * a :=
    Polynomial.exists_dual_eval_mul_eq_coeff_mul k h
  -- `Φ t i` is base change to `k` followed by pull-back along `(u i ∘ s_t, c)`.
  let Φ (t : k) (i : b.support) : HodgeH (freeAb.obj (XY ⊗ XY)) d →+ HodgeH (freeAb XW) d :=
    (H.map hodgeCoeff (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  -- A coincidence `y` has Jacobian ratio `P y t / P y 1` and is reduced, so the coincidences of `c`
  -- and `u i` form a finite set `s i` of `k`-points.
  have h_ratio (y : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) (hy : y ∈ S) (t : k) :
      HasJacobianRatio (D (u y.fst)) (D c) d t ((P y).eval t / (P y).eval 1) y.snd :=
    IsTangentPoly.hasJacobianRatio_eval_div (c := D c) (hP y hy).left hW_atlas.isChartCovered
      (hP y hy).right t
  have h_const (y : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) (hy : y ∈ S)
      (x : XW.obj (CommAlgCat.of k (DualNumber k))) (hx : XW.map SqZeroExt.fst x = y.snd) :
      ConstIfCoincident (D (u y.fst)) (D c) x :=
    IsTangentPoly.constIfCoincident (c := D c) (hP y hy).left hW_atlas.isChartCovered
      (hP y hy).right hx
  have h_coin (i : b.support) :
      ∃ s : Finset (XW.obj (CommAlgCat.of k k)), IsCoincidenceSet (D (u i)) (D c) s := by
    obtain ⟨r, chart, h_cover⟩ := hW_atlas.exists_finite_charts
    -- a `k[ε]`-valued coincidence reduces to a `k`-valued one, a point of `S`
    have h_mem_red (x : XW.obj (CommAlgCat.of k (DualNumber k)))
        (e : (D c).app _ x = (D (u i)).app _ x) :
        (⟨i, XW.map SqZeroExt.fst x⟩ : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) ∈ S := by
      congrm _ ≫ $e.1
    exact exists_isCoincidenceSet _ _ (hX := isSeparatedFunctor_algPointsOf)
      (fun x e ↦ h_const ⟨i, XW.map SqZeroExt.fst x⟩ (h_mem_red x e) x rfl e) chart
      fun K hK x _ ↦ h_cover K hK x
  choose s hs using h_coin
  have h_mem (i : b.support) (w : XW.obj (CommAlgCat.of k k)) (hw : w ∈ s i) :
      (⟨i, w⟩ : Σ _ : b.support, PointsIn W (CommAlgCat.of k k)) ∈ S := by
    obtain ⟨-, hs_coin, -⟩ := hs i
    exact congrArg ULift.down (hs_coin w hw)
  have hS : S = univ.sigma s := by
    refine Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ h_mem _ _ (by simpa using hw)⟩
    -- a coincidence at a `k`-point comes from a point of `s`
    obtain ⟨-, -, hs_all⟩ := hs w.fst
    simpa using hs_all _ (Field.toIsField k) _ (ULift.down_inj.1 hw)
  have h_fix (i : b.support) (t : k) :
      Φ t i δ = ∑ w ∈ s i, ((P ⟨i, w⟩).eval t / (P ⟨i, w⟩).eval 1) • pointClass d w :=
    (hδ (D (u i)) (D c) (s i) t (fun w ↦ (P ⟨i, w⟩).eval t / (P ⟨i, w⟩).eval 1) (hs i)
      fun w hw ↦ h_ratio ⟨i, w⟩ (h_mem i w hw) t).right
  -- The weighted sum of the pull-backs of the diagonal class `δ` vanishes.
  have h_zero : ∑ i : b.support, b i * L (fun t : k ↦ φ (hodgeTateMap d (Φ t i δ))) = 0 :=
    sum_mul_hodgeTateMap_scaledGraph_eq_zero hY_atlas h_null c φ L hL δ
  rw [hS]
  refine ⟨finite_toSet _, .trans ?_ h_zero⟩
  -- By `h_fix`, `hφ` and `hL` the `i`-th term for `δ` is the sum of the local terms over `s i`.
  rw [finsum_mem_coe_finset, sum_sigma]
  simp [h_fix, hL, hφ, ← sum_fn, mul_sum, division_def, mul_assoc]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.Lefschetz
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# h-null Hecke elements and the Lefschetz formula as a sum over marked pairs

Translates the geometric vanishing of local terms on a tower of Kuga–Sato varieties into a vanishing
of a sum over marked pairs, which involves only the Hecke function.

* `New.Variety.IsNullHecke`: h-nullity of a Hecke element, a condition on regular elements.
* `New.Variety.OccursInWeight`: a system of eigenvalues θ occurs in weight h.
* `New.Variety.Model.isNullHecke_of_isNullFamily`: h-null on deep levels of the tower implies
  h-null.

Idea: coincidences of two maps to the base are grouped by their marked pair; each fibre has (number
of lattice solutions) · (order of the deck group) points, and the number of solutions cancels the
denominator of the local term.

Notions from other files:
* `New.Variety.GUPlus`: the monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.
* `New.Variety.heckeAlgebra`: the Hecke algebra, the subalgebra of elements ∑ a_g [g] of k[G]
  supported on `GUPlus E n` whose function ∑ a_g 1_{g·levelGU n 𝔑} is left `levelGU n 𝔑`-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.IsNeat`: the level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Variety.ModuliPoint _root_.QuotientAddGroup

variable {E : Type}
  [Field E]
  [CMBase E]
  {d₀ : ℕ}
  {n : Type}
  [Fintype n]
  [DecidableEq n]
  {𝔑 : 𝓞 E}
  {ν : ℕ}
  {R : Subalgebra (𝓞 E) E}

lemma realVecAction_eq_toLin' (B : Matrix n n E) :
    realVecAction B = Matrix.toLin' (B.map cmEmbedding) :=
  rfl

/-- Let the rational matrix `z` be integral in the frame `x`, and let `β` be an integer of `E`. Then
`B = 1 - 2 β z` maps the lattice `frameLattice x` into itself, `det B ≠ 0`, and the index of the
lattice in its preimage under `B` is the product of the `σ (det B)` over the complex embeddings
`σ`. -/
lemma relIndex_comap_one_sub_two_smul {x : GL n (𝔸f E)} {z B : Matrix n n E}
    (hz : ∀ i k : n, (x⁻¹.val * z.map (algebraMap E (𝔸f E)) * x.val :) i k ∈ Ô E) (β : 𝓞 E)
    (hB : B = 1 - ((2 * β : 𝓞 E) : E) • z) :
    frameLattice x ≤ (frameLattice x).comap (realVecAction B).toAddMonoidHom ∧
    B.det ≠ 0 ∧
    (frameLattice x).relIndex ((frameLattice x).comap (realVecAction B).toAddMonoidHom) =
      ∏ σ : E →+* ℂ, σ B.det := by
  -- On the lattice `Λ`, `B` acts as `1 - 2 A` with `A` integral, so its real determinant is an odd
  -- integer; its complex determinant is `∏ v, Φ v (det B)`, and the index is the norm of that.
  let Λ : Submodule ℤ (RealVectors E n) := classLattice x ⊥ (.refl ℝ (RealVectors E n))
  let c : Module.Basis (Fin (Module.finrank ℤ ↥Λ)) ℤ ↥Λ := Module.finBasis ℤ Λ
  let F : (n → InfinitePlace E → ℂ) →ₗ[ℂ] n → InfinitePlace E → ℂ :=
    (realVecAction B).restrictScalars ℂ
  -- `β z` is integral in the frame `x`, so it acts on the lattice by a `ℤ`-linear map `A`.
  have hβz (i k : n) :
      (x⁻¹.val * ((β : E) • z).map (algebraMap E (𝔸f E)) * x.val :) i k ∈ Ô E := by
    -- `-algebraMap_smul` keeps `β` a scalar of `E`, where `map_smul'` pulls it out of the map.
    simpa [-algebraMap_smul, map_smul'] using mul_mem (coe_mem_Ô β) (hz i k)
  let A : Λ →ₗ[ℤ] Λ :=
    ((realVecAction ((β : E) • z)).restrictScalars ℤ).restrict fun _ ↦
      realVecAction_mem_frameLattice hβz
  let G : Λ →ₗ[ℤ] Λ := 1 + -2 • A
  have hFG (y : Λ) : F y.val = G y := by
    simp +zetaDelta [hB, mul_smul, map_ofNat, Matrix.map_sub, map_smul', sub_mulVec, smul_mulVec]
    -- What is left is `y - 2 • (β z y) = y + -(2 * (β z y))`.
    rw [sub_eq_add_neg, two_smul, two_mul]
  have h_maps (y : RealVectors E n) (hy : y ∈ Λ) : F y ∈ Λ := by
    simpa only [hFG ⟨y, hy⟩] using (G ⟨y, hy⟩).prop
  -- The real determinant of `F` is the integer `det (1 - 2 A)`, which is odd.
  have h_real : (F.restrictScalars ℝ).det = (G.toMatrix c c).det := by
    simp [det_apply', hFG, ← det_toMatrix (c.ofZLatticeBasis ℝ), toMatrix_apply]
  have h_ne : (F.restrictScalars ℝ).det ≠ 0 := by
    rw [h_real, Int.cast_ne_zero, map_add, toMatrix_one, map_smul, det_one_add_smul]
    omega
  -- The complex determinant is the product of the `Φ v (det B)` over the infinite places.
  have h_det : F.det = ∏ v : InfinitePlace E, Φ v B.det := by
    rw [det_restrictScalars, realVecAction_eq_toLin', det_toLin', ← RingHom.mapMatrix_apply,
      ← cmEmbedding.map_det]
    -- The norm on `InfinitePlace E → ℂ` is the determinant of multiplication in each coordinate.
    change LinearMap.det (LinearMap.pi fun v ↦ mul ℂ ℂ (Φ v B.det) ∘ₗ LinearMap.proj v) = _
    rw [det_pi]
    simp
  refine ⟨h_maps, fun h0 ↦ h_ne ?_, ?_⟩
  · simp [det_restrictScalars, h_det, h0]
  · -- The index is `det F * conj (det F)`; the embeddings pair off as `Φ v` and its conjugate.
    refine (relIndex_comap_eq_det_mul_conj_det h_maps (equivOfDetNeZero _ h_ne).injective).trans ?_
    simp [h_det, prod_embeddings_eq_prod_pairs, prod_mul_distrib]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Eigenspace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ellAdicCohom end GRHReadable.New.Variety.ellAdicCohom
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

/-!
## The Galois representation attached to a Hecke eigensystem of a model

The result `New.Variety.Model.exists_galois_rep` builds a Galois representation from a system `θ` of
Hecke eigenvalues. In the proof, this representation is the largest quotient
(`New.Variety.IsEigenQuotient`) of the `ℓ`-adic cohomology of the base of a `New.Variety.Model` on
which the Hecke operators act by `θ`. The Hecke polynomial comes from the congruence relation of the
model. The jumps come from the Lefschetz formula and the Hodge–Tate map.
-/

section GaloisRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.IsLocalization _root_.Submodule _root_.GRHReadable.New.Variety.ellAdicCohom _root_.LinearMap _root_.Module.Flat _root_.Filter _root_.ModuleCat.Algebra _root_.Int _root_.Finset.Int

open scoped _root_.NumberField

/-- If `R` is the localization of `𝓞 E` at a set `M` of denominators prime to `w`, then `R` is
integral at every place `A` of `Ω` above `w`. -/
lemma New.Variety.algebraMap_mem_of_isLocalization {E : Type} [Field E] [NumberField E]
    [Algebra E Ω] {R : Subalgebra (𝓞 E) E} {M : Submonoid (𝓞 E)} [IsLocalization M R]
    {w : FinPlace E} (hM : M ≤ w.asIdeal.primeCompl) {A : ClosurePlace} (hA : IsPlaceOver A w)
    (x : R) :
    algebraMap (CommRingCat.of R) Ω x ∈ A := by
  -- `x * m = c` with `c` in `𝓞 E` and a denominator `m ∈ M`, which is a unit at `A`
  obtain ⟨⟨c, m⟩, hx : x * algebraMap (𝓞 E) R m = algebraMap (𝓞 E) R c⟩ := surj M x
  have hm_unit : 1 ≤ A.valuation (algebraMap R Ω (algebraMap (𝓞 E) R m)) :=
    not_lt.mp fun hm_lt ↦ hM m.prop ((hA m).mp hm_lt)
  have h_le : A.valuation (algebraMap R Ω (x * algebraMap (𝓞 E) R m)) ≤ 1 := by
    rw [A.valuation_le_one_iff, hx]
    exact Cohomology.algebraMap_ringOfIntegers_mem A c
  refine A.mem_of_valuation_le_one _ (le_of_mul_le_of_one_le_left ?_ hm_unit)
  rwa [← map_mul, ← map_mul]

end GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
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

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.NumberField _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.CategoryTheory.Over _root_.GRHReadable.New.ProjSpace _root_.FaithfulSMul _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.And

noncomputable section

namespace New.Variety.ThetaNull

/-- The datum `D` is good at every closed point of `Spec R`: for each maximal ideal `m` of the
`𝓞 E`-subalgebra `R` of `E`, the datum `D` is good at the contraction of `m` to `𝓞 E`. -/
def IsGoodOver {E : Type} [Field E] [CMBase E] (D : PEL E) (R : Subalgebra (𝓞 E) E) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → D.IsGoodAt (m.comap (algebraMap (𝓞 E) R))

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : Subalgebra (𝓞 E) E}

/-- A parameter is an analytic family together with a point of the space containing its domain. -/
abbrev FamilyParameter (D : PEL E) : Type := AnalyticFamily D × BallBase D.Index

/-- The theta torus of the family `a.1` at the point `a.2`. -/
abbrev FamilyParameter.torus (a : FamilyParameter D) :
    ThetaTorus D a.1.frame (a.1.reflection a.2) (BallFibre E D.Index) :=
  a.1.torus a.2

/-- The theta coordinates of the level point `ω` of the theta torus at the parameter `a`. -/
abbrev FamilyParameter.levelCoords (a : FamilyParameter D) (ω : D.levelTorsion)
    (j : D.dualTorsion) : ℂ :=
  a.torus.thetaCoord j (a.torus.torsionLift ω)

/-- For a parameter `a` and a level point `ω`, some complex point `t` of projective space over `R`
lies over the complex point `specOver R ℂ` of `Spec R` and has the theta coordinates of `ω` at `a`
as homogeneous coordinates for the hyperplane bundle. -/
lemma exists_isHomogeneousCoords_levelCoords (R : Subalgebra (𝓞 E) E) (ω : D.levelTorsion)
    (a : FamilyParameter D) :
    ∃ t : Spec (.of ℂ) ⟶ ProjSpace D.dualTorsion ⨯ Spec (.of R), t ≫ prod.snd = (specOver R ℂ).hom ∧
      ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords t (a.levelCoords ω) := by
  obtain ⟨j, hj⟩ : ∃ j : D.dualTorsion, a.levelCoords ω j ≠ 0 :=
    Function.ne_iff.mp (a.torus.thetaCoord_vector_ne_zero _)
  exact exists_isHomogeneousCoords (specOver R ℂ).hom hj.isUnit

/-- The complex point of projective space over `R` whose homogeneous coordinates are the theta
coordinates of the level point `ω` at the parameter `a`. -/
def levelPoint (R : Subalgebra (𝓞 E) E) (ω : D.levelTorsion) (a : FamilyParameter D) :
    specOver R ℂ ⟶ Over.mk (prod.snd : ProjSpace D.dualTorsion ⨯ Spec (.of R) ⟶ Spec (.of R)) :=
  homMk (exists_isHomogeneousCoords_levelCoords R ω a).choose
    (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.1

/-- The theta coordinates of the level point `ω` at `a` are homogeneous coordinates of
`levelPoint R ω a`. -/
lemma isHomogeneousCoords_levelPoint (ω : D.levelTorsion) (a : FamilyParameter D) :
    ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords (levelPoint R ω a).left
      (a.levelCoords ω) :=
  (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.2

/-- The reduced closure, in a product of projective spaces over `R` indexed by the level torsion,
of the theta coordinates of the level points at the parameters `y b`. -/
abbrev ThetaClosure [Fintype D.levelTorsion] (R : Subalgebra (𝓞 E) E) {B : Type}
    (y : B → FamilyParameter D) : Type 1 :=
  ReducedClosure fun (ω : D.levelTorsion) (b : B) ↦ levelPoint R ω (y b)

namespace ThetaClosure

section AnyParameters

variable [Fintype D.levelTorsion] {B : Type} {y : B → FamilyParameter D} (C : ThetaClosure R y)

/-- The hyperplane bundle of the factor `ω`, pulled back to the closure. -/
abbrev coordBundle (ω : D.levelTorsion) : LineBundle C.scheme.left D.dualTorsion :=
  ((hyperplaneBundle D.dualTorsion).pull prod.fst).pull (C.proj ω).left

/-- The complex point of the closure at the parameter `y b`. -/
abbrev complexPoint (b : B) : Spec (.of ℂ) ⟶ C.scheme.left := (C.point b).left

/-- The structure map of the closure to `Spec (𝓞 E)`. -/
abbrev toIntegers : C.scheme.left ⟶ Spec (.of (𝓞 E)) := C.scheme.hom ≫ specMap (algebraMap (𝓞 E) R)

lemma isLinearSystem_coordBundle (ω : D.levelTorsion) : (C.coordBundle ω).IsLinearSystem :=
  (isLinearSystem_hyperplaneBundle.pull _).pull _

/-- The morphism `C.scheme.hom` has a projective embedding, obtained via `C.incl` into a product of
projective spaces. -/
instance hasProjEmbedding : HasProjEmbedding C.scheme.hom :=
  HasProjEmbedding.of_isClosedImmersion_pi C.incl (h := fun _ ↦ ⟨isProjEmbedding_projSpace⟩)

/-- The product of the bundles `C.coordBundle ω` over all `ω` embeds the closure in projective
space over `R`. -/
lemma isProjEmbedding_pi_coordBundle : (pi C.coordBundle).IsProjEmbedding C.scheme.hom :=
  isProjEmbedding_pi C.proj (fun _ ↦ isProjEmbedding_projSpace) C.hom_ext

variable [IsNoetherianRing R] {κ : Type} [Finite κ] {j : κ → B}

/-- The family `X` over the closure has the theta tori as fibres: at each point `b` there is a model
of the fibre on the torus at `y b` whose theta coordinates are those of the torus. -/
def HasThetaFibres (X : ThetaFamily D C.scheme.left C.toIntegers) : Prop :=
  ∀ b : B, X.IsModelledOn (C.complexPoint b) (y b).torus

end AnyParameters

variable [Fintype D.levelTorsion] (C : ThetaClosure R (id : FamilyParameter D → FamilyParameter D))

variable [IsDedekindDomain R] (M : Submonoid (𝓞 E)) [IsLocalization M R]

/-- The point `b` of the domain of `F` is generic: the point of the closure at `b` specialises to
the points at all parameters in the domain of `F`. -/
def IsGenericParameter (F : AnalyticFamily D) (b : BallBase D.Index) : Prop :=
  b ∈ F.domain ∧
    ∀ b' ∈ F.domain, C.complexPoint (F, b) (closedPoint ℂ) ⤳ C.complexPoint (F, b') (closedPoint ℂ)

end ThetaClosure

end New.Variety.ThetaNull

end
end GRHReadable
end


