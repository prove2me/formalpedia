-- Prove2me | Definitions.hex_dc.hex_21.Def_GRHReadableT119
-- name    : GRHReadableT119
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:36:55.997191+00:00
-- url     : https://prove2.me/theorems/dc214ac8-e6ec-52c7-9bc5-a7da4870de1c
-- title:
--   Definitions bundle GRHReadableT119 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 27 declarations of that development: 5 definitions, 2 inductive types or structures, 1 instance and 19 theorems. The definitions and types are `GRHReadable.New.Variety.IsEigenQuotient`, `GRHReadable.New.Variety.Model`, `GRHReadable.New.Variety.Model.legPullback`, `GRHReadable.New.Variety.SolutionQuotient`, `GRHReadable.New.Variety.dualOfIntegral`, `GRHReadable.New.Variety.solutionLattice`, `GRHReadable.New.Variety.tripleClass`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.SmoothBaseChange`, `Lib.PadicComparison.Primitive.ComparisonTheorem`, `Lib.Shimura.CongruenceRelation.EichlerShimura`, `Lib.Shimura.Eigenspace`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.PELDataExistence`, `Lib.Shimura.Transfer.Lefschetz`.
--
--   **Imports.** It imports the bundles `GRHReadableT092`, `GRHReadableT100`, `GRHReadableT101` and `GRHReadableT102` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT141` and `GRHReadableT142`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_ca.hex_b9.Def_GRHReadableT100
import Definitions.hex_ad.hex_34.Def_GRHReadableT101
import Definitions.hex_64.hex_d1.Def_GRHReadableT102

section
-- module Solutions.GRHReadable.Lib.Cohomology.SmoothBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Charted varieties, and smooth base change from a valuation ring to its fraction field

From local charts to whole varieties, for cohomology computed on test rings.

* `New.Variety.algToBaseChange`, `New.Variety.isBijective_algToBaseChange`: the cohomology of the
  base change `Y_A` on all test rings agrees with that of `Y` on tests over `A`
  (`New.Variety.TestOver`).
* `New.Variety.ComparedTheory.mem_of_isClosedClass_of_isCharting`: a class of functors governed by
  `New.Variety.ComparedTheory.IsFiniteLerayHirsch` that contains the point contains every functor
  charted by pieces étale over tori (`New.Variety.IsCharting`).
* `New.Variety.isTestCohomEquiv_baseChangeTransition`: let `A` be a valuation ring of an algebraic
  closure `Ω` of `ℚ`, of residue characteristic `p ≠ ℓ`, and let `Y` be charted; then the mod `ℓ`
  cohomology of `Y_A` and of `Y_Ω` agree.

`D.IsFiniteLerayHirsch N` says that the cohomology of `N` with locally constant `ZMod ℓ`
coefficients is finite and computes that of the theory `D`. The functor
`relFreeAb (offClosedFibre X)` is `ℤ[X] / ℤ[U]`, where `U` consists of the points over the tests in
which the maximal ideal of `A` generates the unit ideal.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: A closed class P of functors D → Ab: (a) P contains every zero
  functor N (written `𝟙 N = 0`); (b) for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 with X₁ in P,
  the middle term X₂ is in P exactly when the quotient X₃ is.
* `New.Variety.geomPoints`: The functor of points of the base change `X ×_R Ω` of a scheme `X` over
  `R`.

## Relation to the literature

Known result: Smooth base change, with restriction to the generic fibre bijective on cohomology.
Here it is proved for schemes that are covered by finitely many pieces étale over tori and are not
assumed proper. The base is the valuation ring of a place above p of an algebraic closure of Q, the
coefficients are the constant F_ℓ with ℓ invertible, and the result is deduced from proper base
change and duality on products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2
(1973); Stacks Project Tag 0EYQ; for the route through the class of the diagonal, Zavyalov, Poincaré
duality in abstract 6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv
2410.08200).
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.nonZeroDivisors _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.CommRingCat _root_.GRHReadable.Set _root_.Set _root_.Localization _root_.CategoryTheory.Localization _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.IsSmoothAt _root_.GRHReadable.New.Variety.Comparison

-- Several proofs below (the universal point of `isBijective_algToBaseChange`, the units in
-- `isBijective_restrict_restrictScalars_iff`) fail without this option.
set_option backward.isDefEq.respectTransparency false

variable {C : Type _} [Category C] {ℓ : ℕ} {R : CommRingCat} {A : Type} [CommRing A]
  [Algebra R A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (D : ComparedTheory g)

/-- Let `ℓ` be prime and `A` a valuation ring of the algebraic closure `Ω` of `ℚ` (a `ClosurePlace`)
and an `R`-algebra, with a prime `p` in its maximal ideal and `ℓ` a unit. Suppose `Y` is charted
over `R` (`IsCharted`: its functor of points on `R`-algebras has a subfunctor `V` with
`IsCharting V`). Then pull-back `Hⁿ(Y_A, ℤ/ℓ) → Hⁿ(Y_Ω, ℤ/ℓ)` along `Y_Ω → Y_A` is bijective for all
`n`, where cohomology is computed on test rings with locally constant coefficients. -/
lemma isTestCohomEquiv_baseChangeTransition [ThePrime ℓ]
    {A : ClosurePlace} {p : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
    (hℓ : IsUnit (ℓ : A)) [Algebra R A] (Y : Over (Spec R)) [IsCharted Y R] :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (Y := geomPoints R A Y)
      (baseChangeTransition (pointsToBase Y.hom) (ofHom A.subtype) rfl) := by
  -- Compare the cohomology of tests over `A` with that of tests over `Ω` (the comparison `κ`). The
  -- functors on which `κ` is bijective form a class to which
  -- `ComparedTheory.mem_of_isClosedClass_of_isCharting` applies; it contains the point, hence `Y`.
  -- Then `isBijective_algToBaseChange` translates back to the base changes of `Y`.
  -- `h_inverts`, `algebra_Ω` and `h_faithful` serve as instances (for the theory of locally
  -- constant functions and for the line formula).
  have h_inverts : InvertsPrime A ℓ := .mk hℓ
  -- The line formula holds because `A ⊆ Ω` embeds in `ℂ_[ℓ]`.
  have algebra_Ω : Algebra Ω ℂ_[ℓ] :=
    ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp Classical.ofNonempty).toAlgebra
  have h_faithful : FaithfulSMul A ℂ_[ℓ] := A.faithfulSMul
  have h_line : (Theory.locallyConstant (A := A)).HasLineFormula := hasLineFormula_locallyConstant A
  -- With no comparison maps, `D.IsFiniteLerayHirsch N` says that `N` has no cohomology: the map
  -- from the empty direct sum to the cohomology is bijective.
  let D : ComparedTheory (𝟭 (TestOver A)) := ⟨Theory.locallyConstant, Empty, nofun, h_line, h_line⟩
  have h_acyclic (N : AbFunctor (TestOver A)) :
      (∀ n, Subsingleton (H N (locConstAlong (𝟭 _)) n)) ↔ D.IsFiniteLerayHirsch N := by
    constructor
    · -- The total cohomology is then trivial, so the empty direct sum maps bijectively onto it.
      intro h_sub
      exact ⟨Unique.bijective (B := TotalH N (locConstAlong _)), .of_subsingleton⟩
    · -- The empty direct sum maps onto the total cohomology, so it and each degree are trivial.
      rintro ⟨h_bij, -⟩ n
      have h_total : Subsingleton (TotalH N (locConstAlong (𝟭 _))) := h_bij.surjective.subsingleton
      exact (DirectSum.of_injective n).subsingleton
  let κ := Comparison.restrict (TestOver.restrictScalars A Ω) (locConstAlong (𝟭 _))
  have h_iff {X : TestOver A ⥤ Type 1} :
      κ.IsBijective (𝟙 (κ.functor ⋙ freeAb X)) ↔ D.IsFiniteLerayHirsch
        (relFreeAb (offClosedFibre X)) :=
    (isBijective_restrict_restrictScalars_iff hp).trans (h_acyclic _)
  -- The point: both `A` and `Ω` are domains, so both sides are the constants `ZMod ℓ`.
  have h_pt : κ.IsBijective (freeAbMap (𝟙 (κ.functor ⋙ reprBy (TestOver.ofSelf A)))) := by
    refine κ.isBijective_of_repr ⟨⟨structureMap⟩⟩
      (fun c ↦ ((pointMap_ofSelf_bijective _).of_comp_iff' _).1 (pointMap_ofSelf_bijective c)) ?_
    exact ((bijective_const_of_isDomain (B := .of A)).of_comp_iff _).1
      (bijective_const_of_isDomain (B := .of Ω))
  have h_cl : IsClosedClass fun N ↦ κ.IsBijective (𝟙 (κ.functor ⋙ N)) :=
    (κ.devissage (𝟭 _) (𝟙 _)).isClosedClass
  have h_Y : κ.IsBijective (𝟙 (κ.functor ⋙ freeAb
    ((ι _ ⋙ restrictAlg R A) ⋙ algPointsOf R R Y))) := by
    refine D.mem_of_isClosedClass_of_isCharting h_cl h_iff IsCharted.exists_isCharting ?_
    -- `freeAb` maps the identity to the identity.
    rwa [freeAbMap, freeAb.map_id] at h_pt
  -- Both `H(Y_A) → H(Y on tests over A) → H(Y on tests over Ω)` and `H(Y_Ω) → H(Y on tests over Ω)`
  -- are bijective, hence so is `H(Y_A) → H(Y_Ω)`.
  have h_A := isBijective_algToBaseChange A Y (locConstCoeff ⟨ZMod ℓ⟩)
  let algebra_R_Ω : Algebra R Ω := .compHom Ω (algebraMap R A)
  have h_Ω := isBijective_algToBaseChange Ω Y (locConstCoeff ⟨ZMod ℓ⟩)
  -- (`(… :)` elaborates the composite `H(Y_A) → H(Y on tests over Ω)` on its own.)
  refine IsBijective.eqv ((h_Ω.trans_iff ?_).1 (h_A.trans h_Y rfl :))
  exact freeAb.hom_ext fun _ _ ↦ rfl

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.TensorProduct.AlgebraTensorModule _root_.AlgebraicGeometry _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.Comparison _root_.DirectSum _root_.ULift _root_.CategoryTheory.ULift _root_.CommRingCat _root_.CategoryTheory.Over

variable {p : ℕ} [ThePrime p]
  {M : ModuleCat OFlat} {R : CommRingCat}
  (Ω : Type) [Field.{0} Ω] [Algebra R Ω] [Algebra Ω ℂ_[p]]

set_option backward.isDefEq.respectTransparency false

/-- Primitive comparison. Let `Ω` be algebraically closed with a map to `ℂ_p`, `Y` proper over `R`
and charted over `Ω` (`IsCharted`), and `M` an `O^♭`-module. Assume `ac`: for each perfect
`O^♭`-algebra `b`, the functor `S ↦ Hom(b, S^♭)` on p-adic tests, with coefficients `S ↦ S^♭ ⊗ M`,
has cohomology `b ⊗ M` in degree 0. Write `X` for the points of `Y_Ω` on test rings. Then (a) the
cohomology of `Y_Ω` commutes with flat extension of coefficients; (b) each `Hⁿ(Y_Ω, 𝔽_p)` is finite;
(c) if moreover `R` maps to `O_C` compatibly (`he`), then `primitiveMap ⊗ M` induces a bijection in
every degree, along `toGenericPoints` followed by `algToBaseChange` (points of `Y` over tests over
`Ω` taken as points of `Y_Ω`). Here `primitiveMap` is the natural map `O^♭ ⊗ LC(Spec S[1/p]) → S^♭`,
with `LC` the locally constant `𝔽_p`-valued functions. The bijection goes from the cohomology of
`Y_Ω` with coefficients `A ↦ O^♭ ⊗ LC(Spec A) ⊗ M` to that of `S ↦ Y(S)` on p-adic tests with
coefficients `S^♭ ⊗ M`. Only (c) uses the map `R → O_C`. -/
lemma finite_and_primitive_comparison [IsAlgClosed Ω]
    (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) (Y : Over (Spec R)) [IsCharted Y Ω]
    [IsProper Y.hom] :
    let X := testIncl ⋙ geomPoints R Ω Y
    -- (a)
    HasFlatBaseChange (freeAb X) ∧
    -- (b)
    (∀ n : ℕ, Finite (H (freeAb X) (locConstCoeff ⟨ZMod p⟩) n)) ∧
    -- (c)
    ∀ [Algebra R OC] (he : ∀ r : R, algebraMap Ω ℂ_[p] (algebraMap R Ω r) = algebraMap R OC r),
      CoeffCompBijective primitiveMap
        (freeAbMap (Y := X)
          (toGenericPoints Ω he Y ≫
            whiskerLeft (genericTestOver Ω) (whiskerLeft _ (algToBaseChange Ω Y))))
        (tensorCoeff M) := by
  -- The comparison `c` induced by `primitiveMap` is bijective iff a basis of `M` over `ZMod p`
  -- gives a bijective Leray–Hirsch map. This holds at the point `Ω`, so at `Y` by
  -- `ComparedTheory.mem_of_isClosedClass_of_isCharting`.
  have h_inverts : InvertsPrime Ω p :=
    InvertsPrime.mk (NeZero.nat_of_neZero (algebraMap Ω ℂ_[p])).out.isUnit
  let module_ZMod : Module (ZMod p) M := Module.restrictScalars (ZMod p) OFlat M
  -- `M ⊗[ZMod p] L ≅ (OFlat ⊗[ZMod p] L) ⊗[OFlat] M` for `L` the locally constant functions.
  let γ₀ : asModules (TestOver.toTest Ω ⋙ testIncl ⋙ locConstAlg) ⋙ tensorWith OFlat M ≅
      (TestOver.toTest Ω ⋙ oFlatLocConst) ⋙ tensorCoeff M :=
    NatIso.ofComponents
      (fun _ ↦ ((cancelBaseChange ..).symm ≪≫ₗ TensorProduct.comm ..).toModuleIso)
      fun _ ↦ ModuleCat.hom_ext (tmul_ext fun _ _ ↦ rfl)
  let γ := isoWhiskerRight γ₀ (moduleCoeff (𝟭 _))
  let b := Module.Free.chooseBasis (ZMod p) M
  let c : Comparison (TestOver.toTest Ω ⋙ oFlatLocConst ⋙ moduleCoeff (tensorCoeff M))
      (tilt ⋙ moduleCoeff (tensorCoeff M)) :=
    ⟨genericTestOver Ω, whiskerRight primitiveMap (moduleCoeff _)⟩
  -- The tilted theory, with the classes `x ↦ b i ⊗ x` of degree zero. It and the locally
  -- constant theory satisfy the projective line formula.
  let θ (i : Module.Free.ChooseBasisIndex (ZMod p) M) :=
    mk₀ (whiskerLeft _ (tensorWith.mk _ (b i) _ ≫ γ.hom) ≫ c.coeffHom)
  let D : ComparedTheory (genericTestOver Ω) :=
    ⟨tiltTheory Ω M ac, _, θ, hasLineFormula_tiltTheory _ ac, hasLineFormula_locallyConstant Ω⟩
  have lh_iff {X : TestOver Ω ⥤ Type 1} {X' : PadicTest ⥤ Type 1}
      (hX : HasFlatBaseChange (freeAb X)) (u : X' ≅ c.functor ⋙ X) :
      IsLerayHirschBasis D.comparison (freeAb X) ↔ c.IsBijective (freeAbMap u.hom) := by
    -- By the basis `b`, flat base change and `γ`, the cohomology of `M ⊗ L` is a sum of copies
    -- of that of `L`.
    let E : (_ →₀ TotalH (freeAb X) _) ≃+ TotalH (freeAb X) _ :=
      ((equivFinsuppOfBasisLeft b).symm ≪≫ₗ directSumRight ..).toAddEquiv.trans
        (congrAddEquiv fun n ↦
          .trans (.ofBijective _ (hX ..))
            (.ofBijective _ (H.push_bijective_of_isIso γ.isIso_hom n)))
    -- The `i`-th copy is mapped by pushing along `x ↦ b i ⊗ x` and `γ`.
    have hE (i : Module.Free.ChooseBasisIndex (ZMod p) M) (n : ℕ)
        (x : H (freeAb X)
          (moduleCoeff (asModules (TestOver.toTest Ω ⋙ testIncl ⋙ locConstAlg))) n) :
        E (.single i (.of _ n x)) =
          TotalH.comp (.comp (.of _ n x) (.homClass (tensorWith.mk _ (b i) _)))
            (.homClass γ.hom) := by
      simp [E, ← lof_eq_of (ZMod p)]
      -- on the summand `n`: base change sends `b i ⊗ x` to the push of `x` along `x ↦ b i ⊗ x`,
      -- and pushing along a map is composing with its class (`of_comp_homClass`)
      simp only [lof_eq_of, of_comp_homClass, ← AddEquiv.coe_toAddMonoidHom, coe_congrAddEquiv,
        DirectSum.map_of]
      rfl
    -- Under `E` the Leray–Hirsch map is restriction along `genericTestOver Ω` followed by
    -- `c.coeffHom`.
    have key : (lerayHirsch D.comparison (freeAb X)).toAddMonoidHom =
        (mapThenComp (restrictAlong (genericTestOver Ω)) (.homClass c.coeffHom)).comp
          E.toAddMonoidHom := by
      ext i n x : 3
      refine (lerayHirsch_single ..).trans (.trans ?_ congr(mapThenComp _ _ $(hE i n x)).symm)
      -- unfold `mapThenComp`: restrict the composite along `genericTestOver Ω`, then compose
      simp only [mapThenComp, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.flip_apply]
      rw [TotalH.map_comp_assoc, TotalH.map_comp_assoc]
      simp_rw [map_homClass, ← homClass_comp]
      rfl
    -- Pull-back along the isomorphism `u` is bijective, and so is `E`.
    erw [← bijective_totalH_iff_isBijective,
      (IsCohomEquiv.of_isIso _).bijective_pullbackAlong.of_comp_iff',
      ← E.bijective.of_comp_iff]
    exact .of_eq (congrArg (fun f : _ →+ _ ↦ Bijective f) key)
  -- The point satisfies `D.IsFiniteLerayHirsch` (Leray–Hirsch and finiteness): `OFlat` and `Ω` are
  -- both initial, `ac` holds at `OFlat`, and the values of the two coefficients agree because the
  -- locally constant functions on `Spec Ω` are constant.
  have h_point : D.IsFiniteLerayHirsch (freeAb (reprBy (.ofSelf Ω))) := by
    let u : tilt ⋙ reprBy (.of OFlat OFlat) ≅ c.functor ⋙ reprBy (.ofSelf Ω) :=
      tiltReprIsoGenericRepr Ω
    have h_bij : c.IsBijective (freeAbMap u.hom) := by
      refine .transfer (ac _)
        (bijective_of_isIso ((moduleCoeff _).map (oFlatLocConstOfSelfIso Ω).hom)) fun _ _ _ ↦ ?_
      -- Both sides are induced by a map of algebras out of the initial `OFlat`.
      erw [← (moduleCoeff _).map_comp_apply, ← map_comp_apply,
        CommAlgCat.isInitialSelf.hom_ext (_ ≫ _)]
      rfl
    -- The cohomology of the point with coefficients `L` consists of the constants `ZMod p`.
    exact ⟨(lh_iff (hasFlatBaseChange_freeAb_reprBy _) u).2 h_bij,
      .of_surjective _ ((sectionEquiv ..).surjective.comp
        (bijective_const_of_isDomain (B := .of Ω)).2)⟩
  -- So on the charted `Y` the Leray–Hirsch map is bijective and the mod `p` cohomology is finite.
  obtain ⟨h_lh, h_fin⟩ :=
    D.mem_of_isClosedClass_of_isCharting D.isClosedClass_isFiniteLerayHirsch
      D.isFiniteLerayHirsch_freeAb_iff_relFreeAb
      (IsCharted.exists_isCharting (Y := Y) (k := Ω)) h_point
  -- So far `Y` lives on tests over `Ω`, where it has flat base change. Restriction from all
  -- tests to these is bijective on cohomology (`isBijective_algToBaseChange`), which carries over
  -- each claim.
  refine ⟨hasFlatBaseChange_geomPoints Ω Y, fun n ↦ ?_, fun he ↦ ?_⟩
  · -- Degree `n` embeds in the total cohomology, which is finite.
    exact (isBijective_algToBaseChange ..).finite_iff.2 (h_fin.of_injective _ (of_injective n))
  · -- `toGenericPoints` is bijective by the valuative criterion.
    exact (isBijective_algToBaseChange Ω Y _).trans
      ((lh_iff (hasFlatBaseChange_algPointsOf Ω Y)
        (isoOfAppBijective (toGenericPoints Ω he Y) (·.bijective_generic_points))).1 h_lh)
      (freeAb.hom_ext fun _ _ ↦ rfl)

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/

section FiniteCohomology

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.ModuleCat.Algebra

namespace New.Variety

variable {p : ℕ} [ThePrime p]
  {R : CommRingCat} [Algebra R Ω]
  {Y : Over (AlgebraicGeometry.Spec R)} [IsCharted (R := R) Y Ω] [AlgebraicGeometry.IsProper Y.hom]

/-- For `Y` proper over `R` and charted over `Ω`, the cohomology `Hⁿ(Y_Ω, ℤ_p)`, computed on test
rings, is a finitely generated `ℤ_p`-module. -/
lemma finite_padic_cohomology (n : ℕ) :
    Module.Finite ℤ_[p] (H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) := by
  -- The primitive comparison, after a choice of embedding of `Ω` in `ℂ_p`, gives the finiteness of
  -- `Hⁿ(Y_Ω, 𝔽_p)` (its acyclicity hypothesis is supplied for the zero module); finiteness
  -- modulo `p` lifts to `ℤ_p` by `finite_H_ellAdicCoeff`.
  let alg_Ω : Algebra Ω ℂ_[p] := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ_[p]).toAlgebra
  obtain ⟨-, h_finite_mod_p, -⟩ :=
    finite_and_primitive_comparison Ω (isAcyclicOnPerfect_almostCoeff (N := Unit) (by simp)) Y
  exact finite_H_ellAdicCoeff (h_finite_mod_p n)

/-- For `Y` proper over `R` and charted over `Ω`, the `p`-adic cohomology `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)` is
finite-dimensional over `ℚ_p`. -/
instance instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp {n : ℕ} : Module.Finite ℚ_[p] (ellAdicCohom R Ω n ⟨Y⟩) :=
  (finite_padic_cohomology n).base_change ℤ_[p] ℚ_[p] _

end New.Variety

end FiniteCohomology
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.EichlerShimura
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ellAdicPull end GRHReadable.New.Variety.ellAdicPull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The congruence relation and the trivial action of inertia on ℓ-adic cohomology

The Eichler–Shimura argument: a relation between Frobenius twists of points in characteristic p
gives a relation between pull-backs and Galois action on ℓ-adic cohomology.

* `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`: the absolute Frobenius acts trivially on
  cohomology.
* `New.Variety.ellAdicCohom.congruence_relation`: the congruence relation
  `New.Variety.CongruenceRelation` on points gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on Vⁿ(Y), for a Frobenius
  element g.
* `New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia`: inertia acts trivially (the case q = 1
  of the relation).

The idea: extend classes from Ω to the valuation ring A, then restrict to the special fibre.
`New.Variety.ellAdicCohom` is X ↦ Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ), with the action
`New.Variety.ellAdicCohom.galoisAction` of Γ; `New.Variety.ellAdicPull` is the pull-back along a map
of free abelian functors (`freeAb` sends a functor to its pointwise free abelian group);
`New.Variety.IsCharted` is the hypothesis on Y that stands in for smoothness: it gives smooth base
change, so that pull-back from A to Ω is bijective on the cohomology of Y.

Notions from other files:
* `New.IsFrob`: σ stabilises the valuation subring A and σx ≡ x^q modulo the maximal ideal for all x
  in A; for q = 1 this is membership in the inertia group.
* `New.Variety.mapOnTests`: For a map u: X → Y of set-valued functors on rings, its restriction to a
  map of functors on test rings.
* `New.Variety.ellAdicCoeff`: The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the
  ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known result: Smooth proper reduction gives unramified ℓ-adic cohomology, and Frobenius relations
pass to it. Here the base is the valuation ring of a place. Source: Stacks project, Tags 0GKD (SGA4
XVI 2.2) and 03SN (SGA5 XV); Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki
355 (1969).
-/

namespace New.Variety.ellAdicCohom

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.GRHReadable.New.Variety.ellAdicPull _root_.GRHReadable.New.Variety.Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

include hR hℓ hp

/-- The Eichler–Shimura relation. Let A ⊂ Ω (an algebraic closure of ℚ) be a valuation ring
containing the image of R (`hR`), with p in its maximal ideal (`hp`) and ℓ a unit (`hℓ`); let Γ act
on Ω by R-algebra automorphisms, and let g ∈ Γ be a Frobenius for p^f at A, i.e. g stabilises A and
acts as x ↦ x^(p^f) modulo its maximal ideal. Let W, Y be proper over R with Y charted over R
(`New.Variety.IsCharted`); if uᵢ : W → Y satisfy ∑ mᵢ [Frob_(p^(f eᵢ)) uᵢ(w)] = 0 (in the sense of
`Cancels`; Frob_q composes a k-point with Spec of the map x ↦ x^q of k) at the field points w of W
of characteristic p killing the preimage in R of A's maximal ideal
(`New.Variety.CongruenceRelation`), then ∑ mᵢ uᵢ^*(g^(−eᵢ) x) = 0 for every x in Vⁿ(Y) = ℚ_ℓ ⊗ Hⁿ(Y
×_R Ω, ℤ_ℓ), with Γ acting through Ω. -/
lemma congruence_relation [IsProper W.hom] {g : Γ} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I]
    (u : I → (W ⟶ Y)) (e : I → ℕ) (m : I → ℤ)
    (h_cong : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (fun i : I ↦ e i * f) u)
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) :
    ∑ i : I,
      m i • (ellAdicCohom R Ω n).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by
  -- Lift `x` to a class `y` over the valuation ring `A`, restrict to the special fibre `U₀`, where
  -- `g⁻¹ ^ e i` is undone by Frobenius, and use the relation at geometric points of `U₀`.
  algebraize [RingHom.codRestrict _ A hR]
  -- smooth base change: pull-back from `A` to `Ω` is bijective on the cohomology of `Y`
  obtain ⟨y, rfl⟩ := (isTestCohomEquiv_baseChangeTransition hp hℓ
    Y).bijective_ellAdicPull.surjective x
  -- `σ i` is `g⁻¹ ^ e i` on `A`, and `μ i` sends `(x, ω)` to `(u i x, ω ∘ σ i)`
  let σ (i : I) : A →+* A := (MulSemiringAction.toRingHom ..).restrict A A fun a ↦
    (mem_decompGroup_iff.mp (pow_mem (inv_mem hg.left) (e i)) a).mpr
  -- `σ i` fixes the image of `R`
  have h_σ_alg (i : I) : ofHom (algebraMap R A) ≫ ofHom (σ i) = ofHom (algebraMap R A) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext <| smul_algebraMap _ r
  let μ (i : I) : geomPoints R A W ⟶ geomPoints R A Y :=
    (geomPoints R A).map (u i) ≫ baseChangeTransition _ (ofHom (σ i)) (h_σ_alg i)
  -- it suffices that the sum vanishes over `A`, before passing to `Ω`
  suffices h_sum : ∑ i, m i • ellAdicPull n (freeAb.map (mapOnTests (μ i))) y = 0 by
    let toA :
        testIncl ⋙ baseChangeOf (pointsToBase W.hom) (ofHom (algebraMap R A) ≫ ofHom A.subtype) ⟶
          testIncl ⋙ geomPoints R A W :=
      mapOnTests (Y := geomPoints R A W) (baseChangeTransition _ (ofHom A.subtype) rfl)
    -- each term is the pull-back along `toA` of the matching term over `A`; `erw`, since the
    -- terms match these lemmas only up to unfolding definitions
    conv_lhs =>
      enter [2, i]
      erw [comp, ← freeAb.map_comp, comp, ← freeAb.map_comp, freeAb.map_comp toA (mapOnTests (μ i)),
        ← comp, ← map_zsmul]
    erw [← map_sum, h_sum, map_zero]
    rfl
  -- the special fibre: the points that kill the maximal ideal of `A`; they have characteristic `p`
  let s₀ : geomPoints R A W ⟶ reprBy (of A) :=
    fibreProd.snd (pointsToBase W.hom) (reprMap (ofHom (algebraMap R A)))
  let U₀ : Subfunctor (geomPoints R A W) := zeroPoints s₀ (A.valuation · < 1)
  have h_char (B : CommRingCat) (x : U₀.toFunctor.obj B) : (p : B) = 0 := by
    simpa using x.property p hp
  -- restriction to `U₀` is injective by proper base change
  have h_res : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (mapOnTests U₀.ι)) := by
    have h_max : (IsLocalRing.maximalIdeal A : Set A) = fun a : A ↦ A.valuation a < 1 :=
      Set.ext A.valuation_lt_one_iff
    unfold U₀
    rw [← h_max]
    exact ((isProperOver_pointsToBase _).baseChange _).proper_base_change hℓ
  refine h_res.bijective_ellAdicPull.injective ?_
  -- `F i` is `μ i` after the Frobenius of exponent `p ^ (e i * f)` on `U₀`, which acts trivially
  let F (i : I) : U₀.toFunctor ⟶ geomPoints R A Y := frobEnd h_char (e i * f) ≫ U₀.ι ≫ μ i
  trans ellAdicPull n (∑ i, m i • freeAb.map (mapOnTests (F i))) y
  · simp [F, ← comp, ellAdicPull_frobEnd]
  · -- the sum vanishes on the locus where the points `F i x` cancel; it is enough that this locus
    -- is dense
    suffices h_dense : IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
      (relationLocus m fun i ↦ mapOnTests (F i)) by
      refine h_dense.isCohomEquiv.bijective_ellAdicPull.injective ((comp ..).trans ?_)
      simp [relationLocus_sum_eq_zero]
    -- by properness it is enough to treat points `x` at which the `F i` coincide whenever they do
    -- at some geometric point `z` (`h_coinc`)
    refine ((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences F
      fun {k} hk_field hk_closed z B x h_coinc ↦ ?_
    -- at `z = (w, ω)`, with `w` the `W`-component `z.val.val.fst`:
    -- `ω a = ω (σ i a) ^ p ^ (e i * f)`, as `g` is a Frobenius
    let ω : of A ⟶ of k := baseRingMap s₀ z.val
    have h_frob (i : I) (a : A) : ω a = ω (σ i a) ^ p ^ (e i * f) := by
      have h_val : A.valuation ((a : Ω) - (σ i a : Ω) ^ (p ^ f) ^ e i) < 1 := by
        simpa [σ] using (hg.pow (e i)).right (σ i a) (by simp)
      have h_zero : ω (a - σ i a ^ (p ^ f) ^ e i) = 0 := z.property _ <| by
        show A.valuation ((a : Ω) - ((σ i a ^ (p ^ f) ^ e i : A) : Ω)) < 1
        simpa using h_val
      simpa [sub_eq_zero, ← pow_mul'] using h_zero
    -- so `F i z = (Frob (u i w), ω)`, and these points cancel by the congruence relation
    have hk_char : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (h_char _ z)
    have h_cancel : Cancels m fun i ↦
        Spec.map (ofHom (iterateFrobenius k p (e i * f))) ≫ z.val.val.fst.down ≫ (u i).left :=
      h_cong k _ fun r hr ↦
        (congrArg (fun t ↦ t.down.hom r) z.val.property).trans (z.property _ hr)
    refine h_cancel.mono fun i i' hij ↦
      h_coinc i i' (baseChangeOf.ext (congrArg ULift.up hij) fun a ↦ ?_)
    -- the ring map of `F i z` is `ω ∘ σ i` followed by the Frobenius of exponent `p ^ (e i * f)`
    show ω (σ i a) ^ p ^ (e i * f) = ω (σ i' a) ^ p ^ (e i' * f)
    rw [← h_frob i, ← h_frob i']

end New.Variety.ellAdicCohom
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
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

section Model

open _root_.NumberField _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Fintype _root_.Module

/-- The tower of Kuga–Sato varieties over `R`, given by a list of properties. A level `i` is a
finite set of pairs (non-zero integer of `E`, element of `New.Variety.GUPlus`), ordered by
inclusion. The data are a base Z = `base`, schemes W_i = `cover i` with legs p_g = `leg i g` from
W_i to Z (π = p_1), sets s_i = `legIndices i`, finite groups Δ_i = `deckGroup i` acting through
`deck i`, maps m_α = `mulMap α` of Z, complex points `point i` and the relative dimension
`dimension` of Z; the other fields are properties of these. -/
structure New.Variety.Model {E : Type} [Field E] [CMBase E] (n : Type)
    [Fintype n] [DecidableEq n] (d₀ : ℕ) [HasQuadSubfield d₀ E] (𝔑 : 𝓞 E) (ν : ℕ)
    (R : Subalgebra (𝓞 E) E) where
  /-- The base scheme Z over `Spec R`. -/
  base : Over (Spec ⟨R⟩)
  /-- The scheme W_i over `Spec R` at level `i`. -/
  cover : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) → Over (Spec ⟨R⟩)
  /-- The set s_i of adelic matrices whose legs the fields at level `i` speak about. -/
  legIndices (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : Set (GL n (𝔸f E))
  /-- The legs p_g : W_i → Z, one for each coset gK(𝔑); the leg of `1` is called π. -/
  leg (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    GL n (𝔸f E) ⧸ levelGU n 𝔑 → (cover i ⟶ base)
  /-- The identity lies in every s_i. -/
  one_mem (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : 1 ∈ legIndices i
  /-- For `g` in `GUPlus E n` and any level `j`, all large levels `i` have g ∈ s_i and a map
  f : W_i → W_j with p_q ∘ f = p_{gq} for all q ∈ s_j. -/
  eventually_translate {g : GL n (𝔸f E)} (j : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    g ∈ GUPlus E n →
      ∀ᶠ i in Filter.atTop, g ∈ legIndices i ∧ ∃ f, ∀ q ∈ legIndices j, f ≫ leg j q = leg i (g * q)
  /-- The finite group Δ_i at level `i`. -/
  deckGroup (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : FiniteGrp
  /-- The action of Δ_i on W_i. -/
  deck (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    deckGroup i →* CategoryTheory.End (cover i)
  /-- For each δ ∈ Δ_i there is κ ∈ K(𝔑) with p_q ∘ δ = p_{κq} for all q ∈ s_i. -/
  deck_comp_leg (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (δ : (deckGroup i).toGrp) :
    ∃ κ : levelGU n 𝔑, ∀ q ∈ legIndices i, (deck i δ).asHom ≫ leg i q = leg i (κ.1 * q)
  /-- The maps m_α : Z → Z, one for each family `α` of `ν` integers of `E`. -/
  mulMap (α : Fin ν → 𝓞 E) : base ⟶ base
  /-- The complex point [a]_i of W_i attached to `a`. -/
  point (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
    ModuliPoint E n ν → (specOver R ℂ ⟶ cover i)
  /-- Every complex point of W_i is some [a]_i. -/
  point_surjective (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : (point i).Surjective
  /-- π[a]_i = π[b]_i exactly when `a` and `b` are isomorphic at level K(𝔑). -/
  point_eq_iff (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (a b : ModuliPoint E n ν) :
    point i a ≫ leg i ⟦1⟧ = point i b ≫ leg i ⟦1⟧ ↔
      ∃ z : GL n E, a.IsLevelIso (levelGU n 𝔑) z b
  /-- For `g` in `GUPlus E n` with g ∈ s_i, m_α p_g [a]_i = π[a·(g, α)]_i. -/
  point_leg {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)} g (α : Fin ν → 𝓞 E)
    (a : ModuliPoint E n ν) : ↑g ∈ legIndices i →
    point i a ≫ leg i g.1 ≫ mulMap α = point i (a.act g α) ≫ leg i ⟦1⟧
  /-- The relative dimension of Z over `Spec R`. -/
  dimension : ℕ
  /-- Z is smooth over `Spec R` of relative dimension `dimension`. -/
  smooth : SmoothOfRelativeDimension dimension base.hom
  /-- Z is proper over `Spec R`. -/
  [proper : IsProper base.hom]
  /-- W_i is a closed subscheme of a projective space over `Spec R`. -/
  [projective (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : HasProjEmbedding (cover i).hom]
  /-- W_i is reduced. -/
  [isReduced (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) :
      AlgebraicGeometry.IsReduced (cover i).left]
  /-- π is onto, and its fibres in characteristic `0` are torsors under Δ_i. -/
  covering (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) : IsGaloisCovering (leg i ⟦1⟧) (deck i)
  /-- Let g ∈ s_i and let z : a·(g, α) ≅ a at level K(𝔑) have separable characteristic polynomial,
  with `a.reflection` the involution `markedReflection` of `z` at its `μ`-th listed root. Then at
  [a]_i the polynomial `localTerm` is a constant times det(1 - X (dπ)⁻¹ d(m_α p_g)), in the sense
  of `IsTangentPoly`. -/
  tangent (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (g : GUPlus E n) (α : Fin ν → 𝓞 E)
    (a : ModuliPoint E n ν) (z : GL n E) (μ : n) :
    g.1 ∈ legIndices i → z.val.charpoly.Separable → a.reflection = markedReflection z μ →
      (a.act g α).IsLevelIso (levelGU n 𝔑) z a →
      IsTangentPoly dimension ((algPoints (ℂ) (CommRingCat.of R)).map (leg i ⟦1⟧))
        ((algPoints (ℂ) (CommRingCat.of R)).map (leg i g.1 ≫ mulMap α))
        ⟨point i a⟩ (localTerm α z.val.charpoly μ)
  /-- The congruence relation at a split place `w` satisfying `IsSafe`, with residue field k_w of
  order q = p^f: if `𝔭` contains the image of `w` and all g_A = `invHeckeIsogeny w A` lie in s_i, A
  a subspace of k_wⁿ of dimension r, then ∑_A (-1)^r q^{r(r-1)/2} [Frob_p^{(n-r)f} p_{g_A}(x)] = 0
  in the sense of `CongruenceRelation`. -/
  congruence (w : SplitFinPlace E) : IsSafe 𝔑 w.1 →
    ∀ i (𝔭 : Set R), (∀ c ∈ w.1.1, algebraMap (𝓞 E) R c ∈ 𝔭) →
      (∀ A, invHeckeIsogeny w A ∈ legIndices i) →
      let r (A : Submodule (ResField (w : FinPlace E)) (n → ResField (w : FinPlace E))) :=
        finrank (ResField w.1) A
      ∀ ⦃p f : ℕ⦄ [Fact p.Prime], w.1.q = p ^ f →
        CongruenceRelation (fun A ↦ (-1) ^ r A * w.1.q ^ (r A).choose 2) 𝔭 p
          (fun A ↦ (card n - r A) * f)
          (leg i <| invHeckeIsogeny w ·)

end Model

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

open _root_.LinearMap _root_.Submodule

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {k : Type} [CommRing k] {ν : ℕ} {R : Subalgebra (𝓞 E) E}
  (T : Model n d₀ 𝔑 ν R)
  (F : (Over (AlgebraicGeometry.Spec (CommRingCat.of R)))ᵒᵖ ⥤ ModuleCat.{2} k)

/-- For a contravariant functor F to k-modules, the pull-back F(Z) → F(W_i) along the leg of level
`i` at the coset `q`. -/
def Model.legPullback (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    (q : GL n (𝔸f E) ⧸ levelGU n 𝔑) : F.obj (Opposite.op T.base) →ₗ[k] F.obj
      (Opposite.op (T.cover i)) :=
  (F.map (T.leg i q).op).hom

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

/-! ## Levels for finitely many isogenies, torsion classes and finite index -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.Lefschetz
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

variable {E : Type} [Field E] [CMBase E] {d₀ : ℕ}
  {n : Type} [Fintype n] [DecidableEq n] [HasQuadSubfield d₀ E]
  {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E} (X : Model n d₀ 𝔑 ν R)

/-- The class under `GL n E` of the marked triple `(x · levelGU n 𝔑, t)`: the coset of `x` and the
pair `t`. -/
noncomputable abbrev tripleClass (𝔑 : 𝓞 E) (x : GL n (𝔸f E)) (t : GL n E × n) :
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  ⟦((x : GL n (𝔸f E) ⧸ levelGU n 𝔑), t)⟧

/-- At a neat level, let the vectors of `p` run through representatives `u` of the groups `L j`
modulo the lattice of `p.frame`, and let `δ` run through the deck group. The points so obtained on
level `i` are distinct. -/
lemma Model.point_comp_deck_injective [Nonempty n] (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (p : ModuliPoint E n ν)
    (L : Fin ν → AddSubgroup (RealVectors E n)) :
    Function.Injective fun u : (∀ j : Fin ν, L j ⧸ (frameLattice p.frame).addSubgroupOf (L j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by
  rintro ⟨u, δ⟩ ⟨v, ε⟩ e
  -- Both points have the same image in the base, so they are isomorphic by some `w`, and `w = 1`
  -- by neatness.
  have h_base : X.point i {p with markedPoint j := (u j).out} ≫ X.leg i ⟦1⟧ =
      X.point i {p with markedPoint j := (v j).out} ≫ X.leg i ⟦1⟧ := by
    simpa only [Category.assoc, (X.covering i).comp_eq] using congrArg (· ≫ X.leg i ⟦1⟧) e
  obtain ⟨w, hw⟩ := (X.point_eq_iff i _ _).mp h_base
  obtain rfl : w = 1 := h_neat.eq_one_of_mem_levelGU p.isSignedFrame hw.mem_level hw.reflection_eq
  obtain rfl : u = v := by
    funext j
    have h_diff : ((u j).out - (v j).out).val ∈ frameLattice p.frame := by
      simpa using hw.sub_mem_lattice j
    exact Quotient.out_equiv_out.mp (Quotient.exact (eq_iff_sub_mem.mpr h_diff))
  -- The deck group acts freely.
  let y : specOver R ℂ ⟶ X.cover i := X.point i {p with markedPoint j := (u j).out}
  have h_deck : y ≫ X.leg i ⟦1⟧ = (y ≫ (X.deck i ε).asHom) ≫ X.leg i ⟦1⟧ := by
    rw [Category.assoc, (X.covering i).comp_eq]
  -- `δ` and `ε` move `y` to the same point over the base, so they agree.
  exact Prod.ext rfl (((X.covering i).torsor ℂ _ _ (congrArg (·.left) h_deck)).unique
    (congrArg (·.left) e) rfl)

/-- The group of vectors `P` with `(1 - 2 β z) P` in the lattice `frameLattice x`: the solutions of
`P ≡ 2 β z P` modulo the lattice of `x`. -/
noncomputable def solutionLattice (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) :
    AddSubgroup (RealVectors E n) :=
  (frameLattice x).comap
    (realVecAction (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E))).toAddMonoidHom

/-- The solutions of `P ≡ 2 β z P` modulo the lattice of `x`. -/
abbrev SolutionQuotient (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) : Type :=
  solutionLattice x z β ⧸ (frameLattice x).addSubgroupOf (solutionLattice x z β)

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Eigenspace
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.IsEigenQuotient end GRHReadable.New.Variety.IsEigenQuotient
namespace GRHReadable.New.Variety.ellAdicCohom end GRHReadable.New.Variety.ellAdicCohom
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

/-- `r` is the largest quotient on which `T` acts by `θ`: the `ℚ_ℓ`-linear maps
`F i : V i → ℚ̄_ℓ ^ N` intertwine `ρ i` with `matrixRep r` (the matrices `r g` acting on
`ℚ̄_ℓ ^ N`), have values that span, turn `T i s` into the scalar `θ s`, and are universal among the
families of maps to `ℚ̄_ℓ`-vector spaces that do so. -/
structure IsEigenQuotient : Prop where
  /-- The `F i` are equivariant. -/
  map_equivariant : ∀ (i : ι) (g : Γ) (x : V i), matrixRep r g (F i x) = F i (ρ i g x)
  /-- The values of the `F i` span `ℚ̄_ℓ ^ N`. -/
  span_range_eq_top : span (PadicAlgCl ℓ) (Set.range fun x : Σ i : ι, V i ↦ F x.1 x.2) = ⊤
  /-- `F i` turns `T i s` into the scalar `θ s`. -/
  map_T_eq_smul : ∀ (i : ι) (s : σ) (x : V i), F i (T i s x) = θ s • F i x
  /-- Every family `f` of maps to a `ℚ̄_ℓ`-vector space that turns each `T i s` into `θ s` factors
  through `F`. -/
  exists_factor : ∀ (M : Type) [AddCommGroup M] [Module (PadicAlgCl ℓ) M] [Module ℚ_[ℓ] M]
      [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) M] (f : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] M),
    (∀ (i : ι) (s : σ) (x : V i), f i (T i s x) = θ s • f i x) →
    ∃ φ : (Fin N → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] M, ∀ (i : ι) (x : V i), φ (F i x) = f i x

variable {ρ T}

variable {θ r F} (h : IsEigenQuotient ρ T θ r F) {s : Finset ℕ} {m : ℕ → ℤ} {d : ℕ → ℕ}
  (t : ℕ → σ) [OverGp Γ ℓ] (hρ : ∀ i : ι, IsCrystalline (ρ i))

include h hρ

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (hypothesis `h`).
If every `ρ i` is crystalline (hypothesis `hρ`), then so is the representation `g ↦ r g` on
`ℚ̄_ℓ ^ N`. -/
lemma IsEigenQuotient.isCrystalline : IsCrystalline (matrixRep r) := by
  -- It is enough that each `1 ⊗ y` lies in the span of the fixed periods. These `y` are closed
  -- under addition, and the vectors `c • F i x` generate additively.
  obtain ⟨h_equiv, h_span, -⟩ := h
  refine isAdmissible_of_one_tmul_mem_span fun y ↦
    closure_induction (hx := eq_top_iff'.1 h_span y) (by simp)
      (by simp +contextual [tmul_add, add_mem]) ?_
  rintro c _ ⟨⟨i, x⟩, rfl⟩
  -- `c • F i` is an equivariant map from the crystalline representation `ρ i`.
  exact (hρ i).periodTensorMap_mem_span_fixedPeriods (ρ' := matrixRep r) (f := c • F i)
    (by simp [← h_equiv]) (1 ⊗ₜ x)

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (hypothesis `h`),
and let the `ρ i` be crystalline (hypothesis `hρ`). Let `toGp` (from the instance `[OverGp Γ ℓ]`)
have open image. Let `toGp g` act on the residue field as `x ↦ x ^ (1 / ℓ ^ f)`. If
`∑ k ∈ s, m k • T (t k) ∘ β(g ^ d k)` vanishes on each `B ⊗ V i`, with `β` the linearised Frobenius
`linearFrob`, then the polynomial `∑ k ∈ s, m k θ (t k) X ^ d k` kills `β(g)` for `r`. -/
lemma IsEigenQuotient.isKilledBy {f : ℕ} {g : Γ} (hg : IsWeilPair (toGp g) f)
    (h_rel : ∀ (i : ι) (y : Bmax ⊗[ℤ_[ℓ]] V i),
      ∑ k ∈ s,
        m k •
          baseChange Bmax ((T i (t k)).restrictScalars ℤ_[ℓ])
            (linearFrob (ρ i) (g ^ d k) (d k * f) y) = 0) :
    IsKilledBy (matrixRep r) g f (∑ k ∈ s, C (m k * θ (t k)) * X ^ d k) := by
  -- Vectors `c • F i x` generate additively, so test the operator on `φ.baseChange _ (a ⊗ₜ x)`
  -- with `φ = c • F i`; there it equals the image under `φ` of the relation `h_rel`.
  have h_pcr : IsPotentiallyCrystalline (matrixRep r) :=
    (h.isCrystalline hρ).isPotentiallyCrystalline
  obtain ⟨h_equiv, h_span, h_eig, -⟩ := h
  refine ⟨h_pcr, AlgebraTensorModule.ext fun a y ↦ ?_⟩
  have hy : y ∈ span (PadicAlgCl ℓ) (Set.range fun x : Σ i : ι, V i ↦ F x.1 x.2) :=
    h_span.ge mem_top
  refine closure_induction (hx := hy) (by simp)
    (by simp +contextual only [tmul_add, map_add, implies_true]) ?_
  rintro c _ ⟨⟨i, x⟩, rfl⟩
  let φ : V i →ₗ[ℤ_[ℓ]] Fin N → PadicAlgCl ℓ := (c • F i).restrictScalars ℤ_[ℓ]
  have h_tmul : a ⊗ₜ[ℤ_[ℓ]] (c • F i x) =
      φ.baseChange Bmax (a ⊗ₜ x) :=
    (φ.baseChange_tmul a x).symm
  -- `linearFrob` is natural for the equivariant map `φ`, and multiplicative in `(g, f)`.
  have h_frob (n : ℕ) (z : Bmax ⊗[ℤ_[ℓ]] V i) :
      (linearFrob (matrixRep r) g f ^ n) (φ.baseChange _ z) =
        φ.baseChange _ (linearFrob (ρ i) (g ^ n) (n * f) z) := by
    rw [← linearFrob_pow h_pcr hg,
      baseChange_linearFrob (hρ i).isPotentiallyCrystalline (hg.pow n) h_pcr φ
        (by simp [φ, ← h_equiv])]
  -- `φ` turns `T i (t k)` into the scalar `θ (t k)`.
  have h_coef (k : ℕ) (z : Bmax ⊗[ℤ_[ℓ]] V i) :
      coeffEnd (PadicAlgCl ℓ) _ (m k * θ (t k)) (φ.baseChange Bmax z) =
        φ.baseChange _ (m k • baseChange _ ((T i (t k)).restrictScalars ℤ_[ℓ]) z) := by
    refine z.inductionOn ?_ (by simp +contextual only [map_add, smul_add, implies_true])
    simp [h_eig, φ, smul_comm c, smul_smul]
  -- The operator at `φ (a ⊗ₜ x)` is the image under `φ` of the relation `h_rel` at `a ⊗ₜ x`.
  simp only [h_tmul, LinearMap.zero_apply]
  rw [← map_zero (φ.baseChange Bmax), ← h_rel i (a ⊗ₜ x)]
  simp only [eval₂_finsetSum, C_mul_X_pow_eq_monomial, eval₂_monomial, LinearMap.sum_apply,
    End.mul_apply, h_frob, h_coef, map_sum]

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (`h`), the `ρ i`
crystalline (`hρ`), `toGp` (from `[OverGp Γ ℓ]`) of open image, and the `T i s` commuting with each
other and with `Γ`. Let `γ : ℚ̄_ℓ → ℂ_ℓ` agree with `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`. If `u` is not a Hodge–Tate
jump of `r` at `γ`, some combination `c` of words in `σ` has (a) `c(a ∘ θ) = 1` and
(b) `c(T)` killing the vectors of Hodge–Tate weight `u` in each `ℂ_ℓ ⊗ V i`. -/
lemma IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero [Fintype ι]
    [∀ i, Module.Finite ℚ_[ℓ] (V i)] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    {a : Gp ℓ} (ha : ∀ x : PadicAlgCl ℓ, γ x = a x)
    (hTρ : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hTT : ∀ (i : ι) (s t : σ), Commute (T i s) (T i t)) (h_jump : jump (matrixRep r) γ u = 0) :
    ∃ c : List σ →₀ PadicAlgCl ℓ,
      -- (a) the combination `c` of words takes the value `1` at `a ∘ θ`
      (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦ z * (L.map (a ∘ θ)).prod) = 1 ∧
      -- (b) at `T i` it kills the vectors of weight `u`
      ∀ (i : ι) (y : ℂ_[ℓ] ⊗[ℤ_[ℓ]] V i),
        HasHodgeTateWeight (ρ i) u y →
        (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦
            z • ((L.map (T i)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y = 0 := by
  classical
  -- Words in `T` act by composition on the finite-dimensional space of families of forms of weight
  -- `u`. There is no joint eigenvector for `a ∘ θ`, so `exists_words_comb_eq_zero` gives `c`
  -- killing this space. Then pair `c(T) y` with a basis of forms, each of some weight.
  obtain ⟨h_equiv, h_span, -, h_univ⟩ := h
  let Φ (v : ℤ) (L : List σ) :
      End (PadicAlgCl ℓ) (∀ i, hodgeTateMaps (ρ i) (toAlgHom ..) v) :=
    piMap fun i ↦ hodgeTateMaps.pull (L.map (T i)).prod
      (by simp [← End.mul_apply, (Commute.list_prod_left ..).eq, *])
  have h_alg : Algebra.IsAlgebraic ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.isAlgebraic ℚ_[ℓ] ℤ_[ℓ]⁰
  have h_no_eigen (f : ∀ i : ι, hodgeTateMaps (ρ i) (toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u)
      (hf : ∀ s : σ, Φ u [s] f = (a ∘ θ) s • f) : f = 0 := by
    -- By the universal property of the quotient, `f` factors through a `γ`-semilinear form `φ`,
    -- which has weight `u` for `r` and so vanishes.
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → PadicAlgCl ℓ) →ₛₗ[(γ : PadicAlgCl ℓ →+* ℂ_[ℓ])] ℂ_[ℓ],
        ∀ (i : ι) (x : V i), φ (F i x) = (f i).val x := by
      -- let `ℚ̄_ℓ` act on `ℂ_ℓ` through `γ`, so that a `γ`-semilinear form is linear
      let := γ.toModule
      have h_eig (i : ι) (s : σ) (x : V i) : (f i).val (T i s x) = γ (θ s) * (f i).val x := by
        have h_f_apply : ((Φ u [s] f) i).val x = (((a ∘ θ) s • f) i).val x := by rw [hf s]
        simpa [Φ, hodgeTateMaps.pull, ha, Algebra.smul_def] using! h_f_apply
      -- the instances are passed by hand, since `ℂ_ℓ` carries another action of `ℚ̄_ℓ`
      obtain ⟨φ, hφ⟩ := @h_univ ℂ_[ℓ] _ _ _ (.of_algHom (γ.extendScalarsOfIsLocalization _ _⁰))
        (fun i ↦ ⟨(f i).val.toAddHom, by simp [Algebra.smul_def]⟩) h_eig
      exact ⟨⟨φ.1, φ.2⟩, hφ⟩
    have h_mem : φ ∈ hodgeTateMaps (matrixRep r) γ u :=
      mem_hodgeTateMaps_of_span h_span fun ⟨i, x⟩ ↦ by simpa [↓h_equiv, ← hφ] using! (f i).prop x
    ext
    simp [← hφ, jump_eq_zero_iff.1 h_jump φ h_mem]
  have h_comm (s t : σ) : Commute (Φ u [s]) (Φ u [t]) := by
    -- Both sides apply the same form to `x` moved by `T j s` and `T j t`, which commute.
    ext i f j x
    exact congrArg _ (LinearMap.congr_fun (hTT j s t).eq.symm x)
  obtain ⟨c, h_one, h_kill⟩ := exists_words_comb_eq_zero (Φ u) (by aesop) h_comm h_no_eigen
  refine ⟨c, h_one, fun i y hy ↦ ?_⟩
  -- A basis `b` of the forms on `V i`, with `b l` of weight `w l` (`hb`).
  obtain ⟨-, w, -, -, b, hb, -⟩ :=
    (hρ i).isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) (toAlgHom ..)
  -- `Λ` is the pairing of `e ⊗ₜ x` with a form `z`, with value `e * z x`.
  let Λ : ℂ_[ℓ] ⊗[ℤ_[ℓ]] V i →ₗ[ℂ_[ℓ]]
      (V i →ₛₗ[(toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] : ℚ_[ℓ] →+* ℂ_[ℓ])] ℂ_[ℓ]) →ₗ[ℂ_[ℓ]] ℂ_[ℓ] :=
    liftBaseChange ℂ_[ℓ]
      (.restrictScalars ℤ_[ℓ] (S := ℚ_[ℓ]) ⟨(b.constr ℕ b).flip.toAddHom, by simp⟩)
  set cT := c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦
    z • ((L.map (T i)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]
  have h_basis (l : Fin (finrank ℚ_[ℓ] (V i))) : Λ (cT y) (b l) = 0 := by
    -- Move `c(T)` to the form: `z = b l ∘ c(T)` has the weight `w l` of `b l`.
    let z : hodgeTateMaps (ρ i) (toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) (w l) :=
      c.sum (fun L e ↦ e • Φ (w l) L) (Pi.single i ⟨b l, hb l⟩) i
    have h_adj : Λ.flip (b l) ∘ₗ cT = Λ.flip z :=
      AlgebraTensorModule.ext (by simp [Λ, z, cT, Φ, hodgeTateMaps.pull, Finsupp.sum])
    rw [← flip_apply, ← comp_apply, h_adj]
    obtain rfl | hw := eq_or_ne (w l) u
    · -- For `w l = u`, the combination `c(Φ u)` is zero, so `z = 0`.
      have h_z : z = 0 := by simp only [z, h_kill, LinearMap.zero_apply, Pi.zero_apply]
      simp [h_z]
    -- For `w l ≠ u` the pairing of `y` with `z` transforms by two different powers of the
    -- cyclotomic character, so it vanishes by Tate's theorem.
    obtain ⟨_, e, x, rfl⟩ := y.exists_sum_tmul_eq
    refine tate_eq_zero_of_cyclotomicGp_twist (neg_injective.ne hw) (nhds_one_le_map_nearOne Γ
      ((Filter.eventually_all.mpr fun k ↦ z.prop (x k)).mono fun g hg ↦ ?_))
    -- Pair both sides of the weight condition `hy g` with `z`.
    have h_pair : Λ (tensorAction ℂ_[ℓ] (toGp g) (ρ i g) (∑ k, e k ⊗ₜ[ℤ_[ℓ]] x k)) z =
        Λ ((cyclotomicGp (toGp g) ^ (-u)).val • ∑ k, e k ⊗ₜ[ℤ_[ℓ]] x k) z :=
      congrArg (fun y' ↦ Λ y' z) (hy g)
    simpa [Λ, hg, Finset.smul_sum, tensorAction] using h_pair
  -- Every linear form on `ℂ_ℓ ⊗ V i` is the pairing with some form.
  refine (forall_dual_apply_eq_zero_iff ℂ_[ℓ] _).1 fun φ ↦ ?_
  -- The form on `V i` that `φ` restricts to, as a `ℚ_ℓ`-semilinear map.
  let ψ : V i →ₛₗ[(toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] : ℚ_[ℓ] →+* ℂ_[ℓ])] ℂ_[ℓ] :=
    ⟨(((liftBaseChangeEquiv _).symm φ).extendScalarsOfIsLocalization ℤ_[ℓ]⁰ ℚ_[ℓ]).toAddHom,
      by simp [Algebra.smul_def]⟩
  have hφ : φ = Λ.flip ψ := by
    ext
    simp [Λ, ψ]
  rw [hφ, flip_apply, b.ext (f₁ := Λ (cT y)) (f₂ := 0) h_basis, LinearMap.zero_apply]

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

section GaloisRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.IsLocalization _root_.Submodule _root_.GRHReadable.New.Variety.ellAdicCohom _root_.LinearMap _root_.Module.Flat _root_.Filter _root_.GRHReadable.New.Variety.IsEigenQuotient _root_.ModuleCat.Algebra _root_.Int _root_.Finset.Int

open scoped _root_.NumberField

/-- Eichler–Shimura away from `ℓ`. Let the Hecke operators `T` on the cohomology groups `V^n(Z)` of
the model `X` act through the legs of the levels `l w` (`hT_pull`), whose pull-backs along the leg
`X.leg i ⟦1⟧` are injective (`h_inj`), and let `(r, F)` be the largest quotient on which `T` acts by
`ιℓ ∘ θ`. Let `A` lie above the safe place `w`, with `R` integral at `A` and `ℓ` a unit at `A`. Then
the Hecke polynomial of `θ` at `w` kills `r s` for every geometric Frobenius `s` at `A`. -/
lemma New.Variety.Model.aeval_heckePoly_eq_zero_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : (ellAdicCohom (.of R) Ω n).obj (.op X.base)),
      ((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom (T n (w, j) x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          ((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦ galoisAction (.of R) Ω Gal(Ω/E) X.base n) T
        (ιℓ ∘ ↿θ) r F)
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) (hℓ : A.valuation ℓ = 1) :
    Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
      (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) = 0 := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have R_noetherian : IsNoetherianRing R := isNoetherianRing M R inferInstance
  have Z_charted_int : IsCharted X.base R := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have W_charted i : IsCharted (X.cover i) Ω :=
    ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  obtain ⟨hF_gal, hF_span, hF_hecke, -⟩ := h_eig
  -- the residue characteristic `t` with `N w = t ^ f`, and the congruence relation above `A`
  obtain ⟨t, f, -, ht_mem, ht_prime, hq⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow
  have t_prime : Fact t.Prime := ⟨ht_prime⟩
  have ht_val : A.valuation t < 1 := hA.valuation_natCast_lt_one_iff.mpr ht_mem
  have h_cong := X.congruence _ w.prop _ (algebraMap R Ω ⁻¹' A.nonunits) (fun c ↦ (hA c).mpr) (hl w)
  rw [heckePoly]
  norm_cast at h_cong ⊢
  -- on `F n x` the polynomial is `F n` of a combination of `T` and Frobenius, which vanishes after
  -- pull-back to the level `l w` by `congruence_relation`
  refine toLinAlgEquiv'.injective (ext_on_range hF_span fun ⟨n, x⟩ ↦ ?_)
  simp [↓C_mul', -cast_mul]
  -- `matrixRep r` and the eigenvalues, in the form that `hF_gal` and `hF_hecke` use
  have h_rep (g : Gal(Ω/E)) :
      toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) = matrixRep r g := rfl
  have h_eigenvalue (j : ℕ) : ιℓ (θ w j) = (ιℓ ∘ ↿θ) (w, j) := rfl
  conv_lhs =>
    enter [2, j]
    rw [mul_smul, cast_smul_eq_zsmul, h_rep, ← map_pow (matrixRep r), hF_gal, h_eigenvalue,
      ← hF_hecke _ (w, j), ← map_zsmul]
  rw [← map_sum, congrArg (F n) (h_inj n (l w) ?_), map_zero]
  have hs_t : IsFrob A (t ^ f) s⁻¹ := by
    rw [← hq]
    exact hs
  simpa [hT_pull, sum_filter, sum_comm, (finrank_le _).trans_eq, smul_sum] using
    congruence_relation hR (by simpa [ValuationSubring.valuation_eq_one_iff]) ht_val hs_t _
      _ _ (h_cong hq) x

end GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.PELDataExistence
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian

PEL data (`New.PEL`) are the arithmetic input of the moduli problem; this file constructs them.

* `New.Variety.exists_lagrangian`: an isotropic set lies in a self-annihilating subgroup.
* `New.Variety.IsSafeGoodPEL`: PEL data of given rank, level and `β`, good at all safe places.
* `New.Variety.exists_pel`: PEL data of any nonzero rank at every nonzero level divisible by some
  `N` that lies in none of the places of a given finite set `B`, good at all safe places.

Conventions: `CMBase E` is a CM type `Φ` together with a base place `v₀`; `Φ v` is the embedding the
CM type picks at `v`, `ψf` the standard character of the finite adeles, `xiForm ξ x y = ξ yᴴ x`,
`Ô E` the integral finite adeles, and `torsionClass` the quotient map onto
`AdelicTorsion E (Fin n)`, whose kernel is the vectors with entries in `Ô E`.

Notions from other files:
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.Variety.IsSafe 𝔑 w` (for `ℚ(√−d)` in `E`): the place u of ℚ(√−d) below w contains some
  (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its conjugate, and 𝔑 lies neither in w nor in any place
  above ū.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.FractionalIdeal _root_.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Variety.ThetaNull _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.New.QuadField _root_.Quotient _root_.Ideal.Quotient

/-- Existence of Lagrangians. For an alternating bimultiplicative pairing `e` on an abelian
group, every isotropic set lies in a subgroup equal to its own annihilator. -/
lemma exists_lagrangian {V G : Type*} [AddCommGroup V] [CommGroup G] (e : V → V → G)
    (h_sub_div : ∀ x y z : V, e (x - y) z = e x z / e y z ∧ e z (x - y) = e z x / e z y)
    (h_alt : ∀ x : V, e x x = 1) (S : Set V) (hS : IsChain (fun x y : V ↦ e x y = 1) S) :
    ∃ Λ : AddSubgroup V, S ⊆ Λ ∧ ∀ x : V, x ∈ Λ ↔ ∀ y ∈ Λ, e x y = 1 := by
  -- Take a maximal isotropic set `M` containing `S` (Zorn); it is its own annihilator.
  obtain ⟨M, h_max, hSM⟩ := hS.exists_maxChain
  have mem_iff (x : V) : x ∈ M ↔ ∀ y ∈ M, e x y = 1 := by
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · -- A chain gives `e x y = 1` or `e y x = 1`; expanding `e (x - y) (x - y) = 1` links the two.
      grind [h_max.isChain hx hy, h_alt (x - y), div_eq_one]
    · -- An `x` that pairs trivially with `M` can be added to the chain, so lies in it already.
      exact (h_max.2 (h_max.isChain.insert (by tauto)) (M.subset_insert x)).ge (M.mem_insert x)
  -- An annihilator is closed under subtraction, since `e` is multiplicative.
  have h_sub : ∀ x ∈ M, ∀ y ∈ M, x + -y ∈ M := by grind [=_ sub_eq_add_neg, div_self']
  exact ⟨.ofSub M (h_max.nonempty_iff.mp ⟨0⟩) h_sub, hSM, mem_iff⟩

open _root_.Filter _root_.Fin _root_.GRHReadable.Finset _root_.Finset in
/-- For every integer `c` of the CM field `E`, all large enough natural numbers `r` admit a padding
of `c` (`New.Variety.HasPadding E r c`). A padding is a choice of `r - 3` integers `aₗ` of `E` that
span `𝓞 E` over `ℤ` and satisfy `r = c̄ c + 3 + ∑ₗ āₗ aₗ` in `𝓞 E`, where the bar is complex
conjugation. -/
lemma eventually_hasPadding {E : Type} [Field E] [NumberField E] [IsCMField E] (c : 𝓞 E) :
    ∀ᶠ r : ℕ in atTop, HasPadding E r c := by
  -- Let `v` list `c` and a `ℤ`-basis `b` (of length `d`), and write `∑ (1 - v̄ v) = ∑ n i * b i`.
  -- This sum is real, so the norms of `c`, `c`, the `b i` and the `b i + n i` add up to the integer
  -- `2 * (1 + d) + ∑ n i ^ 2`. Pad with `∑ n i ^ 2 + 1` zeros and any number `m` of ones.
  let b : Module.Basis (Fin (Module.finrank ℤ (𝓞 E))) ℤ (𝓞 E) := Module.finBasis ℤ (𝓞 E)
  let d : ℕ := Module.finrank ℤ (𝓞 E)
  let v : Fin (1 + d) → 𝓞 E := append ![c] b
  obtain ⟨n, hn⟩ : ∃ a : Fin (Module.finrank ℤ (𝓞 E)) → ℤ, b.equivFun.symm a = ∑ l : Fin (1 + d),
    (1 - star (v l) * v l) := b.equivFun.symm.surjective (∑ l, (1 - star (v l) * v l))
  have hn_star : star (b.equivFun.symm n) = star (∑ l : Fin (1 + d), (1 - star (v l) * v l)) := by
    rw [hn]
  let zeros : ℕ := (∑ i, (n i * n i).natAbs) + 1
  -- A large `r` is `m + (1 + d + (d + zeros) + 3)` for some `m`.
  rw [← map_add_atTop_eq_nat (1 + d + (d + zeros) + 3), eventually_map]
  filter_upwards with m
  refine ⟨append (m := m) 1 (append v (append (n := zeros) (fun i ↦ b i + n i) 0)), ?_, ?_⟩
  · -- The list contains the basis `b`, so it spans.
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨natAdd _ (castAdd _ (natAdd _ i)), by simp [v]⟩
  -- `erw`: the list has index type `Fin (r - 3)`, which is `Fin (m + …)` only up to unfolding
  erw [sum_univ_add]
  -- Expand the norms of `b i + n i`: the cross terms `∑ n i * b i` and `∑ n i * star (b i)` are
  -- given by `hn` and `hn_star`, and they cancel the norms of `c` and of the `b i`.
  -- After this unfolding, the goal is an identity in `∑ n i * b i` and its conjugate.
  simp [v, d, zeros, sum_univ_add, sum_add_distrib, mul_add, add_mul, mul_comm] at hn hn_star ⊢
  rw [hn, hn_star]
  ring

/-- For `s ≠ 0` there is a purely imaginary `ξ` in the inverse different of `E`, with positive
imaginary parts under the CM type, that generates the inverse different at the primes of `s`. -/
lemma exists_star_eq_neg_and_im_pos {E : Type} [Field E] [CMBase E]
    [HasPrimitiveRoot5040 E] {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),
      -- (a) `ξ` is purely imaginary, in the upper half plane under the CM type
      star ξ = -ξ ∧ (∀ v : InfinitePlace E, 0 < (Φ v ξ).im) ∧
      -- (b) `ξ` lies in the inverse different
      (∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) ∧
      -- (c) for some `m` in the different, `m ξ` is congruent to `-1` modulo `s`
      ∃ m ∈ differentIdeal ℤ (𝓞 E), algebraMap (𝓞 E) E (s * c - 1) = m • ξ := by
  -- With `F = E⁺` and `γ ^ 2 = -1`, take `ξ = a γ + s (z - star z)`, where `a` lies in the inverse
  -- different of `F` and generates it at the primes of `s`, and the integer `z` of `E` makes every
  -- imaginary part positive.
  let F : Subfield E := maximalRealSubfield E
  obtain ⟨γ, -, hγ_sq, hγ_star, -⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  let codiffF : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := dual ℤ ℚ 1
  let codiffE : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := dual ℤ ℚ 1
  -- The ideal `(s)` and a principal multiple of the inverse different of `F` add up to `𝓞 F`.
  obtain ⟨μ₀, h_sum⟩ : ∃ μ₀ : F,
      coeIdeal (span {(s : 𝓞 F)}) + spanSingleton (nonZeroDivisors (𝓞 F)) μ₀ * codiffF = 1 :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq coeIdeal_le_one
      (by simpa [spanSingleton_eq_zero_iff]) (dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨c, a, ha, h_one⟩ : ∃ c : 𝓞 F, ∃ a ∈ codiffF, c • (s : F) + μ₀ * a = 1 := by
    simpa [mem_add, mem_singleton_mul, -Subtype.exists] using one_le.mp h_sum.ge
  -- `μ₀` times the inverse different lies in `𝓞 F`, so `μ₀` lies in the different.
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ ∈ differentIdeal ℤ (𝓞 F), algebraMap (𝓞 F) F μ = μ₀ :=
    (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)).ge ((le_div_iff_mul_le (by simp [codiffF])).mpr
      (le_add_self.trans_eq h_sum) (mem_spanSingleton_self (nonZeroDivisors (𝓞 F)) μ₀))
  -- By `exists_hasFundDomain_toAdele`, every point of `ℂ ^ f` (`f` the number of infinite places)
  -- is moved by an integer into a ball of fixed radius `C`.
  obtain ⟨C, -, -, D, hD, -, -, h_fund⟩ := exists_hasFundDomain_toAdele (E := E)
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, ∀ v : InfinitePlace E,
      ‖Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)‖ ≤ C := by
    obtain ⟨y, hy, -⟩ : ∃! y : E,
        toAdele.toAddMonoidHom y +
          (fun v : InfinitePlace E ↦ Φ v (a * γ / 2 / s) - { re := 0, im := C + 1 }, 0) ∈ D :=
      h_fund (fun v ↦ Φ v (a * γ / 2 / s) - ⟨0, C + 1⟩, 0)
    -- the point `y` is integral, and its shifted embeddings lie in the ball of radius `C`
    obtain ⟨hy_ball, hy_int⟩ := hD hy
    have hy_adele : algebraMap E (𝔸f E) y ∈ Ô E := by simpa using hy_int
    exact ⟨⟨y, algebraMap_mem_Ô.mp hy_adele⟩,
      fun v ↦ (norm_le_pi_norm _ v).trans (mem_closedBall_zero_iff.mp hy_ball)⟩
  refine ⟨a * γ + ↑(s * (z - star z)), μ • γ * (z - star z) + c • 1, ?_, fun v ↦ ?_, ?_,
    γ * algebraMap _ _ μ, ?_, ?_⟩
  · simp [← coe_star_ringOfIntegers, hγ_star, mem_maximalRealSubfield_iff_star_eq.mp, add_comm,
      mul_sub]
  · -- The shift by `(C + 1) i` forces `0 < Im (Φ v z) + Im (Φ v (a γ)) / (2 s)`, and
    -- `Im (Φ v ξ)` is `2 s` times this sum.
    have h_abs_im : |(Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)).im| ≤ C :=
      (Complex.abs_im_le_norm _).trans (hz v)
    have h_im : -(C + 1) < (Φ v (z : E) + (Φ v (a * γ / 2 / s : E) - ⟨0, C + 1⟩)).im :=
      (neg_lt_neg (lt_add_one C)).trans_le (neg_le_of_abs_le h_abs_im)
    simp [field, map_ofNat] at h_im ⊢
    linarith
  · -- `ξ` lies in the inverse different of `E`: `a γ` does by transitivity, the rest is integral.
    have hξ : (a * γ + ↑(s * (z - star z)) : E) ∈ codiffE := by
      apply_rules [Submodule.add_mem, coe_mem_one, smul_mem_dual_one ℤ ℚ F _ _ E ha,
        one_le_dual_one]
    -- `ψf` is trivial on `x Ô` exactly when `x` times the different is integral.
    refine forall_ψf_mul_eq_one_iff.mpr fun e he ↦ ?_
    have he_inv : (e : E) ∈ codiffE⁻¹ := (coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)).le ⟨e, he, rfl⟩
    obtain ⟨w, -, hw⟩ : (e : E) * (a * γ + (↑(s * (z - star z)) : E)) ∈ (1 : FractionalIdeal
      (nonZeroDivisors (𝓞 E)) E) := (mem_inv_iff (by simp [codiffE])).mp he_inv _ hξ
    have h_int : IsIntegral ℤ (e * (a * γ + ↑(s * (z - star z))) : E) := by
      rw [← hw]
      exact w.prop
    rwa [← algebraMap_mem_Ô, map_mul] at h_int
  · -- Transitivity of the different; the relative different of `E / F` is trivial.
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E)]
    exact mul_mem_mul (by simp [F]) (mem_map_of_mem _ hμ)
  · -- The terms in `z - star z` agree; what is left follows from `c s + μ a = 1` and `γ ^ 2 = -1`.
    have h_one_E : ((c • (s : F) + algebraMap (𝓞 F) F μ * a : F) : E) = 1 := by
      rw [h_one, OneMemClass.coe_one]
    have hγ_sq_E : (γ : E) * γ = -1 := by simpa using congrArg (algebraMap (𝓞 E) E) hγ_sq
    linear_combination (norm := skip) h_one_E - ((μ • a : F) : E) * hγ_sq_E
    simp [smul_def, mul_sub, sub_eq_zero]
    ring!

/-- For an embedding `σ` of `E ⊇ QuadField d`, some CM type picks `σ` at its base place and, at
every other place, an embedding whose restriction to `QuadField d` differs from that of `σ`. -/
lemma exists_cmBase_restrict_ne {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ) :
    ∃ Ψ : CMBase E,
      Ψ.Φ Ψ.v₀ = σ ∧
      ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
        (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
          (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E) := by
  classical
  let i : QuadField d →+* E := algebraMap (QuadField d) E
  -- Conjugate `v.embedding` exactly when its restriction to `QuadField d` is on the wrong side.
  use { v₀ := mk σ, mk_Φ := ?_
        Φ v := if (v.embedding.comp i = σ.comp i ↔ v ≠ mk σ) then star v.embedding
          else v.embedding }
  · -- `Φ v₀ = σ`, and at `v ≠ v₀` the chosen embedding restricts differently from `σ`;
    -- `dsimp +instances` unfolds `Φ` and `v₀` of the CM type just built, which is an instance
    dsimp +instances
    grind [mk_embedding, mk_eq_iff, ComplexEmbedding.conjugate_comp]
  · -- Conjugating an embedding does not change its place (`dsimp +instances` as above).
    dsimp +instances
    grind [mk_embedding, mk_eq_iff]

/-- If `ξ` lies in the inverse different, the `r`-torsion vectors are isotropic for the pairing
`ψf (r ^ 2 ξ yᴴ x)`. -/
lemma ψf_xiForm_eq_one_of_torsionClass_eq_zero {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : Type} [Fintype m] {ξ : E} (hξ : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) {r : ℕ}
    {x y : m → 𝔸f E} (hx : torsionClass (r • x) = 0) (hy : torsionClass (r • y) = 0) :
    ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_int : star (r • y) ⬝ᵥ r • x ∈ Ô E := sum_mem fun i _ ↦ by
    apply_rules [mul_mem, star_mem_Ô, torsionClass_eq_zero.mp]
  simpa [star_trivial, -nsmul_eq_mul, ← nsmul_eq_mul, sq, mul_assoc, mul_comm, xiForm] using
    hξ _ h_int

/-- A group of torsion vectors killed by `(s c - 1) (s + 1) ^ 2` has order prime to `s`. -/
lemma coprime_card_of_le_torsionBySet {E : Type} [Field E] [NumberField E] {m : Type} [Fintype m]
    {s : ℕ} {c : 𝓞 E} {T : AddSubgroup (AdelicTorsion E m)}
    (hT :
      T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E m)
          (span {(s * c - 1) * (s.succ : 𝓞 E) ^ 2})).toAddSubgroup) :
    s.Coprime (Nat.card T) := by
  -- The order of `T` divides a power of the norm of `κ`, and that norm is prime to `s`.
  set κ : 𝓞 E := (s * c - 1) * (s.succ : 𝓞 E) ^ 2 with hκ
  refine coprime_of_dvd fun p hp hps hpT ↦ ?_
  have h_norm : p ∣ Ideal.absNorm (span {κ}) := by
    by_cases h_bot : span {κ} = ⊥
    · simp [h_bot]
    · have h_dvd : Nat.card T ∣ Ideal.absNorm (span {κ}) ^ Fintype.card m :=
        (card_torsionBySet_adelicTorsion h_bot).subst (T.card_dvd_of_le hT)
      exact hp.dvd_of_dvd_pow (hpT.trans h_dvd)
  -- Take a prime `P ∣ κ` over `p`. As `p ∣ s`, `s ∈ P`, so `κ ≡ -1` modulo `P`; yet `κ ∈ P`.
  obtain ⟨P, hP_max, hP_under, hPκ⟩ : ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ under ℤ P = span {(p : ℤ)} ∧
    P ∣ span {κ} := exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_norm
  have hs_zero : (s : 𝓞 E ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    simpa [← Int.ofNat_dvd, ← mem_span_singleton (α := ℤ), ← hP_under] using hps
  have hκ_neg_one : Ideal.Quotient.mk P κ = -1 := by simp [hκ, hs_zero]
  have hκ_zero : Ideal.Quotient.mk P κ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.dvd_span_singleton.mp hPκ)
  exact neg_ne_zero.mpr one_ne_zero (hκ_neg_one.symm.trans hκ_zero)

/-- Let `ξ` be purely imaginary (`star ξ = -ξ`) and lie in the inverse different, and let `r : ℕ`.
The pairing `ψf (r ^ 2 ξ yᴴ x)` on `Fin n → 𝔸f E` is alternating and the `r`-torsion vectors are
isotropic for it, so they lie in a subgroup `Λ` that is its own annihilator. -/
lemma exists_lagrangian_xiForm {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n r : ℕ} {ξ : E} (hξ_star : star ξ = -ξ)
    (hξ_int : ∀ u ∈ Ô E, ψf E (u * algebraMap E (𝔸f E) ξ) = 1) :
    ∃ Λ : AddSubgroup (Fin n → 𝔸f E),
      {x : Fin n → 𝔸f E | torsionClass (r • x) = 0} ⊆ (Λ : Set (Fin n → 𝔸f E)) ∧
      ∀ x : Fin n → 𝔸f E, x ∈ Λ ↔ ∀ y ∈ Λ, ψf E (xiForm (r ^ 2 * ξ) x y) = 1 := by
  have h_alt (x : Fin n → 𝔸f E) : ψf E (xiForm (r ^ 2 * ξ) x x) = 1 := by
    -- `star` changes the sign of the value on `(x, x)`, and `ψf_inv_two_mul_add_star` averages over
    -- `star`.
    simp [← ψf_inv_two_mul_add_star, hξ_star, ← Matrix.star_dotProduct, xiForm]
  refine exists_lagrangian (fun x y : Fin n → 𝔸f E ↦ ψf E (xiForm (r ^ 2 * ξ) x y)) ?_ h_alt
    {x | torsionClass (r • x) = 0} ?_
  · -- the pairing is bimultiplicative
    simp [xiForm, mul_sub, AddChar.map_sub_eq_div]
  · intro x hx y hy _
    exact .inl (ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int hx hy)

/-- The vectors `x` that pair trivially with every integral vector under `ψf (ξ zᴴ x)`: the dual of
the integral vectors for this pairing. -/
noncomputable def dualOfIntegral {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (ξ : E) : AddSubgroup (Fin n → 𝔸f E) :=
  ofSub {x : Fin n → 𝔸f E | ∀ z : Fin n → 𝔸f E, torsionClass z = 0 → ψf E (xiForm ξ x z) = 1}
    ⟨0, by simp [xiForm]⟩
    (by simp +contextual [← sub_eq_add_neg, xiForm, mul_sub, AddChar.map_sub_eq_div])

/-- Let `m` lie in the different of `E` with `m ξ = s c - 1`. Then `(s c - 1) r ^ 2` kills the image
in `AdelicTorsion E (Fin n)` of the dual of the integral vectors for `ψf (r ^ 2 ξ zᴴ x)`. -/
lemma map_dualOfIntegral_le_torsionBySet {E : Type} [Field E] [NumberField E] [IsCMField E]
    {n s r : ℕ} {ξ : E} {c m : 𝓞 E} (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hmξ : algebraMap (𝓞 E) E (s * c - 1) = m • ξ) :
    (dualOfIntegral n ((r : E) ^ 2 * ξ)).map torsionClass.toAddMonoidHom ≤
      (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
        (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  refine (Submodule.torsionBySet_span_singleton_eq _).ge (torsionClass_eq_zero.mpr fun l ↦ ?_)
  simp_rw [mul_smul, ← algebraMap_smul E (_ - _), hmξ, smul_assoc]
  refine forall_ψf_mul_eq_one_iff.mp (fun u hu ↦ ?_) m hm
  -- Pair `x` with the integral vector that has `star u` at the index `l`.
  have h_int : torsionClass (Pi.single l (star u)) = 0 := by
    grind [star_mem_Ô, Subring.zero_mem, torsionClass_eq_zero]
  simpa [smul_def, mul_left_comm, mul_assoc, xiForm] using hx _ h_int

/-- If `Φ v` and `Φ v₀` restrict to different embeddings of `QuadField d`, the two restrictions
are complex conjugate. -/
lemma conjugate_comp_eq_of_comp_ne {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] {v : InfinitePlace E}
    (h_ne : (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E)) :
    ComplexEmbedding.conjugate ((Φ v).comp (algebraMap (QuadField d) E)) =
      (Φ v₀).comp (algebraMap (QuadField d) E) := by
  -- both restrictions give the one infinite place of `QuadField d`
  have h_mk : InfinitePlace.mk ((Φ v).comp (algebraMap (QuadField d) E)) =
      InfinitePlace.mk ((Φ v₀).comp (algebraMap (QuadField d) E)) := by
    subsingleton
  exact (mk_eq_iff.mp h_mk).resolve_left h_ne

/-- A finite place `w` whose norm divides `s` does not contain a natural number `N` prime to `s`:
otherwise `N` and the norm of `w`, which lies in `w`, would be coprime elements of `w`. -/
lemma natCast_notMem_of_coprime {E : Type} [Field E] [NumberField E] {s N : ℕ}
    (w : FinPlace E) (h_dvd : w.q ∣ s) (h_coprime : s.Coprime N) :
    (N : 𝓞 E) ∉ w.asIdeal :=
  w.isPrime.notMem_of_isCoprime_of_mem (h_coprime.of_dvd_left h_dvd).cast w.asIdeal.absNorm_mem

end New.Variety
end GRHReadable
end


