-- Prove2me | Definitions.hex_81.hex_8f.Def_GRHReadableT086
-- name    : GRHReadableT086
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:28:00.209034+00:00
-- url     : https://prove2.me/theorems/818ff4f8-5a75-5a9c-bacb-9bc0ed246a65
-- title:
--   Definitions bundle GRHReadableT086 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 19 declarations of that development: 6 definitions and 13 theorems. The definitions and types are `GRHReadable.New.Variety.crysBaseChangeAdj`, `GRHReadable.New.Variety.crysClasses`, `GRHReadable.New.Variety.frobPowHom`, `GRHReadable.New.Variety.oFlatLocConstOfSelfIso`, `GRHReadable.New.Variety.tiltReprIsoGenericRepr`, `GRHReadable.New.coordProjector`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.TestFunction`, `Lib.Cohomology.PointClass.ProjectiveSpace`, `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.CrystallineFrobenius`, `Lib.PadicComparison.HodgeTate.PeriodMap`, `Lib.PadicComparison.Primitive.ComparisonTheorem`.
--
--   **Imports.** It imports the bundles `GRHReadableT065`, `GRHReadableT069`, `GRHReadableT070`, `GRHReadableT071` and `GRHReadableT072` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT099`, `GRHReadableT102` and `GRHReadableT103`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_92.hex_46.Def_GRHReadableT069
import Definitions.hex_e7.hex_63.Def_GRHReadableT070
import Definitions.hex_9f.hex_b9.Def_GRHReadableT071
import Definitions.hex_ef.hex_4a.Def_GRHReadableT072

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Multiplicative

namespace New

section Radical

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] (T : Finset n)

/-- The diagonal projector on the coordinates in `T`. -/
noncomputable def coordProjector : Matrix n n k := diagonal fun i : n ↦ if i ∈ T then 1 else 0

end Radical

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

/-- The points `[v]` and `[w]` of projective `d`-space agree iff `u • v = w` for a unit `u` of
`A`. -/
lemma mk_eq_mk_iff_exists_unit {hv : span (Set.range v) = ⊤} {hw : span (Set.range w) = ⊤} :
    mk v hv = mk w hw ↔ ∃ u : Aˣ, u • v = w :=
  eq_comm.trans Quotient.eq

/-- The image of the point `[v]` under a map `f` of `k`-algebras is `[f ∘ v]`. -/
lemma map_mk {B : CommAlg k} (f : A ⟶ B) (hv : span (Set.range v) = ⊤) :
    (projSpace k d).map f (mk v hv) = mk (f ∘ v) (unimodular.map f (a := ⟨v⟩) hv) :=
  rfl

/-! ### The map `ℙ^d × ℙ¹ → ℙ^(d+1)` -/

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
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.ComparisonMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.HodgeTatePair.instCoeffActionScalarCoeff _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TimesBNat end GRHReadable.New.Variety.TimesBNat
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline comparison: bijectivity on étale charts and spanning of period cohomology

Write A_inf = `New.Period.Ainf`, A_max = `New.Period.Amax`, B_max = `New.Period.Bmax`, and 𝔡(B) =
`New.Variety.pdIdeal` B for the ideal of the x with n! ∣ x^n for all n. Here ξ = `New.Period.xi`
generates the kernel of θ : A_inf → O_C. Fix an action of A_inf on A_max satisfying
`New.Variety.CrysPeriodAlgebra`. For a functor P on O_C-algebras, the crystalline comparison
compares two cohomologies. The first is that of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete
A_max-algebras D, with coefficients B_max ⊗ D. The second is that of P on p-adic tests. Finally, let
S be a complete discrete valuation ring with uniformiser p, let O_C be an algebra over a ring R with
a map R → S/𝔡(S), let A_max be an S-algebra, and assume a given natural map from D ↦ D/𝔡(D) (as
R-algebras via O_C → A_max/𝔡(A_max)) to D ↦ D/𝔡(D) (via R → S/𝔡(S)) on p-torsion-free p-complete
A_max-algebras is an isomorphism; let V be a subfunctor of a functor X on R-algebras with
`New.Variety.IsCharting` V (V covers X and is built from charts étale over tori). Then the classes
pulled back from D ↦ V(D/𝔡) on p-torsion-free p-complete S-algebras span the period cohomology of V
over B_max when it is finite.

## Main definitions and results

* `New.Variety.CrysPeriodAlgebra`: the properties of an A_inf-algebra structure on A_max that the
  comparison needs.
* `New.Variety.exists_crysPeriodAlgebra`: for each y in O_C with p ∣ y^N, there is an algebra
  structure as in `New.Variety.CrysPeriodAlgebra` that is equivariant for Frobenius and Galois and
  whose map O_C → A_max/𝔡(A_max) kills y.
* `New.Variety.HasCrysComparison`: the comparison along `New.Variety.crysThickening` and
  `New.Variety.testToPdReduction` is bijective in every degree.
* `New.Variety.hasCrysComparison_of_witt`, `New.Variety.hasCrysComparison_of_etale`:
  `New.Variety.HasCrysComparison` holds for P = Hom_{A_inf}(T, −), with scalars restricted from O_C
  to A_inf, when the A_inf-algebra T maps to W(b), for a perfect π-torsion-free O^♭-algebra b, by a
  map bijective on p-adic completions. It also holds for P = Hom(B, −) with B étale over O_C[G],
  where G is a ℚ≥0-module.
* `New.Variety.hasCrysComparison_chart`: the comparison holds for Hom_R(B, −) on O_C-algebras when B
  is étale over R[X_1, …, X_d], each X_i going to a unit t_i. Adjoining all roots of the t_i reduces
  it to `New.Variety.hasCrysComparison_of_etale`.
* `New.Variety.span_range_crysComparison_pull_eq_top`: for S a complete discrete valuation ring with
  uniformiser p, the classes pulled back from the cohomology of D ↦ V(D/𝔡) span the period
  cohomology of V over B_max when it is finite.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p;
  π = p♭ = `New.Variety.pFlat` is ξ mod p, the zeroth Witt coefficient of ξ.
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product S (`ProdRing`); S^♭ is the tilt of S and θ : W(S^♭) → S is
  Fontaine's map.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Variety.compatibleRoots`: The functor of characters ℚ≥0 → A on O_C-algebras A, with the twist
  by s ↦ (ε^s)^♯ as an endomorphism (a functor on O_C-algebras × Bℕ, `New.Variety.TimesBNat`).
* `New.Variety.IsLine`: A map Y → U from a functor with an endomorphism is a line if the cohomology
  of U maps bijectively to that of Y on the product with Bℕ.

## Relation to the literature

Known result: Crystalline comparison for p-adic étale cohomology with good reduction. Only
crystallinity is proved here. It is for cohomology on p-adic test rings, which is not identified
with étale cohomology. There is no filtration and no identification with crystalline cohomology.
Invariants come from p-complete torsion-free rings modulo elements with divided powers, and they are
compared on toric towers one coordinate at a time. Source: Bhatt, Morrow, Scholze, Integral p-adic
Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i) (first proved in Faltings, Crystalline cohomology and
p-adic Galois representations, 1989); for the site, Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12;
for the line lemma, Andreatta–Brinon, Acyclicité géométrique de B_cris relatif, 2013, Comment. Math.
Helv. 88.
-/

noncomputable section

namespace New.Variety

/-!
## Frobenius-twisted actions of A_inf on A_max and their existence

The crystalline comparison uses A_max = `New.Period.Amax` as an algebra over A_inf =
`New.Period.Ainf` through a structure as in `New.Variety.CrysPeriodAlgebra`;
`New.Variety.exists_crysPeriodAlgebra` builds one from the usual map composed with a power of
Frobenius.

* `New.Variety.integersToPdQuotient`: the ring map O_C → A_max/𝔡(A_max) induced by such an algebra
  structure.
-/

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

section CrystallineLines

open _root_.GRHReadable.Nat _root_.Nat _root_.AddMonoidAlgebra _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.SModEq _root_.WittVector _root_.NNRat _root_.GRHReadable.New.Variety.Envelope

variable {p : ℕ} [ThePrime p]
/-- Let a ∈ ℚ≥0 have denominator greater than 1, so that a is not an integer. Then
p · ([ε^a] − 1) divides μ = [ε] − 1 in A_max, where [ε^a] is the Teichmüller lift of ε^a
(`New.Variety.epsPowNNRat`) mapped from A_inf to A_max by the algebra structure that
`CrysPeriodAlgebra` fixes. -/
lemma CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {a : ℚ≥0} (ha : 1 < a.den) :
    ↑p * (algebraMap Ainf Amax (teichmuller p (epsPowNNRat (Multiplicative.ofAdd a))) - 1) ∣
      algebraMap Ainf Amax mu := by
  -- Let `a = m / l` in lowest terms and `x = [ε ^ (1 / l)]`. Then `[ε ^ a] - 1` and `μ` are
  -- `x - 1` times `∑ i < m, x ^ i` and `∑ i < l, x ^ i`; `θ x` is a primitive `l`-th root of unity.
  let x : Ainf := teichmuller p (epsPowNNRat (.ofAdd (a.den : ℚ≥0)⁻¹))
  let ι : Ainf →+* Amax := algebraMap Ainf Amax
  have h_prim : IsPrimitiveRoot (epsPow (Multiplicative.ofAdd (a.den : ℚ)⁻¹)).untilt a.den := by
    simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd (a.den : ℚ)⁻¹)
  -- `θ` kills the sum of `l` terms, so `ξ` divides it, and `p` divides the image of `ξ`
  have h_theta : theta (∑ i ∈ Finset.range a.den, x ^ i) = 0 := by
    simpa [x, theta_teichmuller] using h_prim.geom_sum_eq_zero ha
  have h_den : ↑p ∣ ι (∑ i ∈ Finset.range a.den, x ^ i) :=
    h.dvd_xi.trans (map_dvd ι (theta_eq_zero_iff_xi_dvd.mp h_theta))
  -- the sum of `m` terms is a cyclotomic unit modulo the divided power ideal, hence a unit
  have h_num_mod : IsUnit (pdQuotientMk Amax (∑ i ∈ Finset.range a.num, ι x ^ i)) := by
    simpa [x, ι, integersToPdQuotient_untilt] using!
      (h_prim.geom_sum_isUnit ha a.coprime_num_den).map integersToPdQuotient
  have h_num : IsUnit (∑ i ∈ Finset.range a.num, ι x ^ i) :=
    h.isLocalHom_pdQuotientMk.map_nonunit _ h_num_mod
  have h_dvd_pow : p * (ι x ^ a.num - 1) ∣ ι x ^ a.den - 1 := by
    simpa [geom_sum_mul] using mul_dvd_mul h_den (h_num.mul_left_dvd.mpr (refl (ι x - 1)))
  -- `x ^ m = [ε ^ a]` and `x ^ l = [ε]`
  have h_pow_num : ι x ^ a.num = ι (teichmuller p (epsPowNNRat (.ofAdd a))) := by
    simp [x, ι, ← map_pow, ← ofAdd_nsmul, ← cast_def, ← division_def]
  have h_pow_den : ι x ^ a.den - 1 = ι mu := by
    simp [x, ι, ← epsPow_one, ← map_pow, ← ofAdd_nsmul, mu]
  rwa [h_pow_num, h_pow_den] at h_dvd_pow

/-- Let t ∈ A be a unit modulo 𝔡(A), E = `lineEnvelope t` with the map i from A and the variable
v, and γ an endomorphism of E that fixes A (`hγ_fix`) and multiplies v^a by [ε^a] for every
a ∈ ℚ≥0 (`hγ_v`). Then B_max ⊗ − (`crysPeriodCoeff`) turns i and γ into a Koszul-exact pair. -/
lemma koszulExact_lineEnvelope {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {A : CrysTest Amax} {t : A.obj} (ht : IsUnit (pdQuotientMk A.obj t))
    (γ : lineEnvelope t ⟶ lineEnvelope t)
    (hγ_fix : (lineEnvelope.incl t ≫ γ).hom.hom = (lineEnvelope.incl t).hom.hom)
    (hγ_v : MonoidHom.comp γ.hom.hom (lineEnvelope.var t) =
      (algebraMap Amax (lineEnvelope t).obj).toMonoidHom.comp
        ((algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)) *
        lineEnvelope.var t) :
    KoszulExact (crysPeriodCoeff.map (lineEnvelope.incl t)) (crysPeriodCoeff.map γ) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  -- the algebra structures on `E` are fixed once, so that later steps do not search for them
  let algebra_A_E : Algebra A E := inferInstance
  let algebra_preEnvelope_E : Algebra (preEnvelope {z}) E := inferInstance
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  let γ' : E →ₐ[A] E := ⟨γ.hom.hom, fun c ↦ DFunLike.congr_fun hγ_fix c⟩
  -- the basis `v ^ a * y n` of the uncompleted envelope, with `z ^ n = n ! * y n`
  obtain ⟨y, b, hb, hz⟩ : ∃ (y : ℕ → preEnvelope {z})
      (b : Module.Basis (Set.Ico (0 : ℚ≥0) 1 × ℕ) A (preEnvelope {z})),
      (∀ a n, b (a, n) = algebraMap A[ℚ≥0] _ (single (a : ℚ≥0) 1) * y n) ∧
        ∀ n, algebraMap A[ℚ≥0] _ z ^ n = n ! * y n :=
    exists_preEnvelope_basis A z ((basis ..).reindex NNRat.equivIcoProdNat) (single · 1)
      (by simp [NNRat.equivIcoProdNat]) rfl
  have v_unit_mod : IsUnit (pdQuotientMk E (v (.ofAdd 1))) := by
    rw [pdQuotientMk_lineEnvelope_var_ofAdd_one t]
    exact ht.map (pdQuotientMap _)
  have v_unit : IsUnit (v (.ofAdd 1)) := E.property.isLocalHom_pdQuotientMk.map_nonunit _ v_unit_mod
  -- apply `koszulExact_pd_line` with `q = μ` and `η = [ε ^ a] - 1`; for `0 < a < 1`, `p * η`
  -- divides `μ`
  refine koszulExact_pd_line A E isCompletionBijective_completion (b := b)
    (u := fun a ↦ v (.ofAdd (a : ℚ≥0))) (y := fun n ↦ algebraMap _ E (y n)) (t := t)
    (fun a n ↦ ?_) (fun n ↦ ?_) v_unit rfl
    h.p_cube_dvd_mu h.isUnit_mu γ' ?_ fun a ha ↦ ⟨e (.ofAdd (a : ℚ≥0)) - 1, ?_, ?_⟩
  · -- `hb`: the basis is `v ^ a` times the divided powers `y n`
    exact (congrArg (algebraMap (preEnvelope {z}) E) (hb a n)).trans (map_mul ..)
  · -- `hy`: `(t - v) ^ n = n ! * y n`
    have hz_E : algebraMap A[ℚ≥0] E z = algebraMap A E t - v (.ofAdd 1) := map_sub ..
    simpa [← hz_E] using! congrArg (algebraMap (preEnvelope {z}) E) (hz n)
  · -- `hγv`: `γ v = (μ + 1) • v`, as `[ε] = μ + 1`
    have h_one : γ' (v (.ofAdd 1)) = algebraMap Amax E (e (.ofAdd 1)) * v (.ofAdd 1) :=
      DFunLike.congr_fun hγ_v _
    simpa [e, ← epsPow_one, mu, Algebra.smul_def] using h_one
  · -- `hγu`: `γ (v ^ a) = (η + 1) • v ^ a` with `η = [ε ^ a] - 1`
    have h_a : γ' (v (.ofAdd (a : ℚ≥0))) =
        algebraMap Amax E (e (.ofAdd (a : ℚ≥0))) * v (.ofAdd (a : ℚ≥0)) :=
      DFunLike.congr_fun hγ_v _
    simpa [Algebra.smul_def] using h_a
  · -- `hγu`: `p * η` divides `μ`, as `a` lies strictly between `0` and `1` and is not an
    -- integer
    obtain ⟨-, h_lt_one⟩ : 0 ≤ (a : ℚ≥0) ∧ (a : ℚ≥0) < 1 := a.property
    have h_den : 1 < (a : ℚ≥0).den := by
      refine Nat.lt_of_le_of_ne (a : ℚ≥0).den_pos fun h_den_eq ↦ ha ?_
      simpa [← h_den_eq, lt_def, num] using h_lt_one
    exact h.p_mul_teichmuller_sub_one_dvd h_den

/-- Let A be a p-torsion-free p-complete A_max-algebra (with the standing structure
`CrysPeriodAlgebra`) and y a unit of A/𝔡(A), where 𝔡 is the ideal `New.Variety.pdIdeal` and
`pdReduction` sends D to D/𝔡(D), an O_C-algebra through `integersToPdQuotient`. On such algebras D,
let Y(D) be the pairs of a map f : A → D and a character s : ℚ≥0 → D/𝔡(D) with s(1) = f(y), with the
twist multiplying s by the image of a ↦ (ε^a)^♯. Then forgetting s induces a bijection, in every
degree, from the cohomology of Hom(A, −) to that of Y on the product with Bℕ (the homotopy quotient
by the twist), with coefficients D ↦ B_max ⊗_{A_max} D (`crysPeriodCoeff`). -/
lemma compatibleRootsAreLines_crysTest {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines crysPeriodCoeff (pdReduction integersToPdQuotient) := by
  -- Write `𝔡` for the divided power ideal `pdIdeal`. The root systems of `t` modulo `𝔡` are
  -- represented by the divided power envelope `E` of `A[v ^ ℚ≥0]` along `z = t - v`. It has the
  -- topological basis `v ^ a * z ^ n / n !`, `0 ≤ a < 1`, and the twist `γ` multiplies `v ^ a` by
  -- `[ε ^ a]`; `koszulExact_lineEnvelope` gives the exactness that `IsLine.of_acyclic` asks for.
  rintro A ⟨⟨t⟩⟩ ht
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let x : (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩) E :=
    lineEnvelope.point t
  have x_univ : ∀ B : CrysTest Amax, Bijective (pointMap x B) :=
    bijective_pointMap_lineEnvelope_point t
  -- the twist of the universal point is induced by an endomorphism `γ` of `E`
  obtain ⟨⟨γ⟩, hγ⟩ := (x_univ E).surjective ((TimesBNat.shiftEnd _ 1).asHom.app E x)
  obtain ⟨hγ_roots, hγ_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hγ)
  refine .of_acyclic (ψ := 𝟭 _) (F' := crysPeriodCoeff) (isoOfAppBijective _ x_univ)
    (IsCohomEquiv.of_isIso _).bij i γ (fun D f ↦ rfl) ⟨uliftCoyonedaEquiv.injective hγ⟩ ?_
  -- `γ (v ^ a) = [ε ^ a] * v ^ a`: this holds modulo `𝔡`, and lifts of root systems are unique
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  have hγ_v : MonoidHom.comp γ.hom.hom v = (algebraMap Amax E).toMonoidHom.comp e * v := by
    refine E.property.monoidHom_lift_bijective.injective (MonoidHom.ext fun a ↦ ?_)
    refine (DFunLike.congr_fun (congrArg ULift.down hγ_roots) a).trans ?_
    exact congrArg (pdQuotientMap _ · * _) (integersToPdQuotient_untilt _)
  -- `γ` fixes the image of `A`
  have hγ_i : i ≫ γ = i := congrArg ULift.down hγ_maps
  exact koszulExact_lineEnvelope ht γ (by rw [hγ_i]) hγ_v

end CrystallineLines

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

section CrystallineChart

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddMonoidAlgebra _root_.CommRingCat _root_.RingHom _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.Algebra.TensorProduct _root_.MvPolynomial _root_.Fin _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.TimesBNat _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.ULift _root_.CategoryTheory.ULift

variable {p : ℕ} [ThePrime p]

variable {C C' : Type 1} [Category C] [Category C']
  {F : AbFunctor C} {F' : AbFunctor C'} {c : Comparison (C := C) (C' := C') F F'}
  {ψ : C ⥤ CommAlg OC} {ψ' : C' ⥤ CommAlg OC} {η : ψ' ⟶ c.functor ⋙ ψ} in
/-- Let c be a comparison from F on C to F' on C' (a functor φ : C' ⥤ C with a map of coefficients),
ψ and ψ' functors to O_C-algebras with η : ψ' ⟶ φ ⋙ ψ, and U a functor on O_C-algebras. Let t₁, …,
t_n be unit-valued functions on U (`h_unit`), x a point of U(T), and r_i root systems of the t_i(x),
that is, characters of ℚ≥0 with r_i(1) = t_i(x) (`h_root`). Suppose that T, with x and the r_i,
represents the points y of U together with root systems s_i of the t_i(y) (`h_rep`). Suppose root
systems form lines (`CompatibleRootsAreLines`) for ψ with F and for ψ' with F': for each unit of
ψ(A), projecting its root systems to Hom(A, −) is bijective on cohomology. Then bijectivity of c on
the functor represented by T (`hT`) implies bijectivity on U. Here c is bijective on P when the maps
Hⁿ(ψ ⋙ P, F) → Hⁿ(ψ' ⋙ P, F') induced along η are bijective for all n. -/
lemma Comparison.IsBijective.isBijectiveOn_of_compatibleRoots {n : ℕ} {U : CommAlg OC ⥤ Type 1}
    {T : CommAlg OC} (h_lines : CompatibleRootsAreLines F ψ)
    (h_lines' : CompatibleRootsAreLines F' ψ')
    (hT : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶ underlyingSet))
    (x : (fun X : Type 1 ↦ X) (U.obj T))
    (r : Fin n → Multiplicative ℚ≥0 →* T)
    (h_unit : ∀ (i : Fin n) (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A)),
      IsUnit (t i A y).down)
    (h_root : ∀ i : Fin n, ⟨r i (Multiplicative.ofAdd 1)⟩ = t i T x)
    (h_rep : ∀ (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A))
      (s : Fin n → Multiplicative ℚ≥0 →* A),
      (∀ i : Fin n, ⟨s i (Multiplicative.ofAdd 1)⟩ = t i A y) →
      ∃! f : (reprBy T).obj A,
        pointMap x A f = y ∧ ∀ i : Fin n, MonoidHom.comp f.down.hom (r i) = s i) :
    c.IsBijectiveOn η U := by
  -- Induction on the number of units, adjoining the roots of `t 0` first.
  induction n generalizing U with
  | zero =>
    -- With no unit, `h_rep` says that `x` represents `U`.
    have h_bij : AllBijective fun A : CommAlg OC ↦ (pointMap x).app A := by
      simp_all [AllBijective, bijective_iff_existsUnique]
    exact (c.isClosedClass η).freeAb_of_bijective (pointMap x) h_bij hT
  | succ n ih =>
    -- `Y` is the functor of points of `U` with a root system of `t 0`, with its action of `ℕ`. It
    -- is a line over `U` on both sides, because its fibres over points are.
    let Y : TimesBNat (CommAlg OC) ⥤ Type 1 := fibreProd compatibleRoots.atOne (whiskerLeft _ (t 0))
    let a : Y ⟶ TimesBNat.fst _ ⋙ U := fibreProd.snd ..
    have h_line {D : Type 1} [Category D] {G : AbFunctor D} {χ : D ⥤ CommAlg OC}
        (h : CompatibleRootsAreLines G χ) : IsLine G ((χ.prod _).whiskerLeft a) :=
      isBijective_of_fibres (χ.whiskerLeft (t 0))
        (isPullback_fibreProd.map (Variety.restrictAlong _)) fun B y ↦ h _ _ (h_unit 0 _ _)
    -- With the action forgotten, `Y` carries the `n` other units and is covered by `ih`.
    have hY : c.IsBijectiveOn η (incl _ ⋙ Y) := by
      refine ih ((incl _).whiskerLeft a ≫ t ·.succ) ⟨(_, _), h_root 0⟩ _
        (fun i B y ↦ h_unit i.succ B _) (tail h_root) ?_
      rintro A ⟨⟨⟨s₀⟩, y⟩, hs₀⟩ s hs
      -- A root system `s₀` of `t 0` and root systems `s` of the others are one tuple `cons s₀ s`.
      refine (existsUnique_congr fun f ↦ ?_).1 (h_rep A y (cons s₀ s) (cases hs₀ hs))
      -- a point of `Y` is a subtype only after unfolding `fibreProd`, which `rw` does not do
      erw [Subtype.ext_iff, Prod.mk_inj, up_inj, forall_fin_succ]
      tauto
    let c' : Comparison (TimesBNat.fst C ⋙ F) (TimesBNat.fst C' ⋙ F') :=
      ⟨c.functor.prod (𝟭 _), (TimesBNat.fst C').whiskerLeft c.coeffHom⟩
    -- The comparison `c'` over `C × Bℕ` is bijective on `Y × ℕ`, which on both sides has the
    -- cohomology of `Y` with the action forgotten (`isLine_fst`); hence it is bijective on
    -- `Y`.
    have hY' : c'.IsBijectiveOn (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _)) Y := by
      -- `(… :)` elaborates the term before unifying it with the goal
      refine ((c'.isClosedClass (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _))).of_prod_nat (Y := Y)
        fun m ↦ ?_ :)
      refine ((isLine_fst (X := ψ ⋙ incl _ ⋙ Y) m).of_comp_iff _).1 ?_
      refine (funext pull_trans).symm.subst (hY.trans isLine_fst ?_ m)
      exact freeAb.hom_ext fun _ _ ↦ rfl
    -- Both lines carry the bijection from `Y` down to `U`.
    refine ((h_line h_lines').trans_iff ?_).1 ((h_line h_lines).trans hY' rfl)
    exact freeAb.hom_ext fun _ _ ↦ rfl

end CrystallineChart

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `New.Variety.crysComparison`, `New.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

section CrystallineClasses

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.Submodule _root_.LinearEquiv _root_.IsDiscreteValuationRing _root_.MvPolynomial _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Module _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.Module.Flat _root_.LinearMap _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.Submodule.Quotient _root_.Module.Quotient _root_.GRHReadable.New.Variety.Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

/-- Completed base change along S → A_max (`crysBaseChange`) is left adjoint to restriction of
scalars, between p-torsion-free p-complete S-algebras and A_max-algebras. -/
def crysBaseChangeAdj [Module.Flat S Amax] :
    crysBaseChange (S := S) ⊣ CrysTest.restrictScalars S := by
  -- Maps from the completion of `Amax ⊗ A` to the complete algebra `B` are maps from `Amax ⊗ A`.
  have bij_cpl (A : CrysTest S) (B : CrysTest Amax) :
      Bijective fun g : (crysBaseChange.obj A).obj ⟶ B.obj ↦ toCrysBaseChange.app A ≫ g :=
    (isCompletionBijective_completion (B := (algBaseChange Amax).obj A.obj)).comp_bijective
      (toCrysBaseChange.app A) B.property.complete
  let homEquiv (A : CrysTest S) (B : CrysTest Amax) :
      (crysBaseChange.obj A ⟶ B) ≃ (A ⟶ (CrysTest.restrictScalars S).obj B) :=
    -- Forget the subcategory, restrict along the map to the completion (`B` is complete), and use
    -- the adjunction of base change.
    .trans (.mk _ .mk) <| .trans (.ofBijective _ (bij_cpl A B)) <|
      (algBaseChangeAdj.homEquiv ..).trans (.mk (fun f ↦ ⟨f⟩) fun f ↦ f.hom)
  refine .mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f ↦ (homEquiv ..).surjective.forall.2 fun g ↦ ?_
      homEquiv_naturality_right := fun _ _ ↦ rfl }
  -- Naturality in `A`: both sides restrict `g` along `f` and the map to the completion.
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  ext
  exact congrArg _ (toCrysBaseChange.naturality_apply f (1 ⊗ₜ _))

attribute [-instance] addCommGroupH in
/-- Completing the coefficients is bijective on cohomology, under a finiteness condition. Let S be a
p-torsion-free p-complete discrete valuation ring with uniformiser p, over which A_max is a flat
algebra. Let N be a functor to abelian groups on p-torsion-free p-complete S-algebras D that has
flat base change (`New.Variety.HasFlatBaseChange`). Let L D be the p-adic completion of A_max ⊗_S D
(`crysBaseChange`). Suppose that B_max ⊗ H^m(N, L D) is a finite B_max-module in every degree m.
Then the map H^n(N, A_max ⊗_S D) → H^n(N, L D) induced by the completion is bijective. -/
lemma bijective_pullₗ_toCrysBaseChange [IsDomain S] [IsDiscreteValuationRing S]
    [Module.Flat S Amax] (hS : IsCompleteTorsionFree S) (hp : Irreducible (p : S))
    {N : CrysTest S ⥤ Ab} (hN : HasFlatBaseChange N)
    (h_fin : ∀ m : ℕ, Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff ((crysBaseChange ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) m))
    (n : ℕ) :
    Bijective (pullₗ (φ := 𝟭 (CrysTest S)) (Φ := asModules (ι _) ⋙ tensorWith Amax Amax)
      (Φ' := asModules (crysBaseChange ⋙ ι _)) (N := N)
      (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) (𝟙 N) n) := by
  -- By flat base change and reduction mod `p`, it suffices that `H^m(N, D)` have finite rank
  -- over `S` whenever the kernel of the map is `p`-divisible. We show that independent families
  -- stay independent in `Bmax ⊗ H^m(N, L D)`, which is finite.
  -- A topological basis of `Amax` over `S`, given by its coordinate functionals. `h_max` and
  -- `h_complete` are the instances that `Amax.nonempty_adicBasis` needs.
  have h_max : (Ideal.span {(p : S)}).IsMaximal := hp.prime.isMaximal_span_singleton
  have h_complete : IsAdicComplete (Ideal.span {(p : S)}) S := hS.complete
  obtain ⟨coord⟩ := Amax.nonempty_adicBasis S (rfl : Ideal.span {(p : S)} = _)
  -- `flatEquiv m` is flat base change, and `complMap m` passes from the coefficients `Amax ⊗ D` to
  -- their completion.
  let flatEquiv (m : ℕ) : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) m ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) m)
  -- `toCompl` is the map of coefficients to the completion, typed as
  -- `isBijective_of_isReductionMod` states it.
  let toCompl : 𝟭 (CrysTest S) ⋙ asModules (ι _) ⋙ tensorWith Amax Amax ⟶
      asModules (crysBaseChange ⋙ ι _) :=
    whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))
  let complMap (m : ℕ) : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m →ₗ[Amax]
      H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m :=
    pullₗ toCompl (𝟙 N) m
  -- If the kernel of `complMap m` is `p`-divisible, `z ↦ complMap m (flatEquiv m (1 ⊗ z))` keeps
  -- independence.
  have h_indep (m : ℕ)
      (h_div : ∀ x : (complMap m).ker, ∃ y : (complMap m).ker, (p : Amax) • y = x)
      (s : Set (H N (moduleCoeff (asModules (ι _))) m)) (hs : LinearIndepOn S id s) :
      LinearIndependent Amax fun z : s ↦ complMap m (flatEquiv m (1 ⊗ₜ z.val)) := by
    -- A coefficient `a d` vanishes if all its coordinates `coord.coord i (a d)` do, and these are
    -- the coefficients of a relation over `S`.
    rw [linearIndependent_iff']
    intro w a h_sum d hd
    refine coord.eq_zero_of_coord fun i ↦ linearIndependent_iff'.1 hs w (coord.coord i ∘ a) ?_ d hd
    -- The coordinate `ω = coord.coord i ⊗ 1` maps the kernel to a `p`-divisible subset of a
    -- derived `p`-complete module, and such a subset is zero.
    let ω (x : (complMap m).ker) : H N (moduleCoeff (asModules (ι _))) m :=
      lift (.lsmul S _ ∘ₗ coord.coord i) ((flatEquiv m).symm x)
    have h_approx (x : (complMap m).ker) : ∃ (c : S) (y : (complMap m).ker),
        ω x = (0 : S →ₗ[S] H N (moduleCoeff (asModules (ι _))) m) c + (p : S) • ω y := by
      obtain ⟨y, hy⟩ := h_div x
      exact ⟨0, y, by simp [ω, ← hy, Nat.cast_smul_eq_nsmul]⟩
    have hω (x : (complMap m).ker) : ω x = 0 := by
      obtain ⟨c, hc⟩ :=
        (IsDerivedComplete.cohomology (fun D ↦ D.property.isDerivedComplete)
          ..).exists_apply_eq_of_approx
          hS.isDerivedComplete 0 ω h_approx x
      rw [← hc, LinearMap.zero_apply]
    have h_sum_ker : ∑ d ∈ w, a d • flatEquiv m (1 ⊗ₜ d.val) ∈ (complMap m).ker := by
      simpa using h_sum
    -- Applying `ω` to the relation gives the relation between the coordinates.
    simpa [ω, smul_tmul'] using hω ⟨_, h_sum_ker⟩
  refine hN.isBijective_of_isReductionMod hS h.isCompleteTorsionFree (fun D ↦ D.property) hp toCompl
    (fun m h_div ↦ ?_) (fun D ↦ (crysBaseChange.obj D).property)
    (fun _ _ _ _ ↦ .comp_algebraMap) n
  -- An independent family of `H^m(N, D)` of the size of its rank stays independent in the finite
  -- module `Bmax ⊗ H^m(N, L D)`, so the rank is finite.
  obtain ⟨s, hs_rank, hs⟩ := exists_set_linearIndependent S (H N (moduleCoeff (asModules (ι _))) m)
  -- The instance that `lt_aleph0_of_finite` needs.
  have h_fin_m : Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m) := h_fin m
  exact hs_rank.ge.trans_lt
    (linearIndependent_one_tmul (S := Bmax) (h_indep m h_div s hs)).lt_aleph0_of_finite

end CrystallineClasses

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.ComparisonTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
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

/-- The functors `S ↦ Hom(O^♭, S^♭)` (maps of `O^♭`-algebras) and `S ↦ Hom(Ω, S[1/p])` (maps of
tests over `Ω`) on `p`-adic tests are isomorphic: each value is a single point, since `O^♭` and
`Ω` are initial. -/
noncomputable def tiltReprIsoGenericRepr [IsAbsIntegrallyClosedLocal Ω] :
    tilt ⋙ reprBy (.of OFlat OFlat) ≅ genericTestOver Ω ⋙ reprBy (.ofSelf Ω) :=
  -- at each test there is exactly one map of `O^♭`-algebras out of `O^♭`
  have h_init (A : PadicTest) : Bijective ((toUnit (tilt ⋙ reprBy (.of OFlat OFlat))).app A) :=
    ⟨fun _ _ _ ↦ congrArg ULift.up (CommAlgCat.hom_ext (by ext)), fun _ ↦ ⟨⟨structureMap⟩, rfl⟩⟩
  isoOfAppBijective _ h_init ≪≫ isoWhiskerLeft _
    (isoOfAppBijective _ pointMap_ofSelf_bijective).symm

/-- The locally constant functions on `Spec Ω`, tensored with `O^♭` (`oFlatLocConst` at the test
`Ω`), are `O^♭` itself: on the spectrum of a field the locally constant functions are
constant. -/
noncomputable def oFlatLocConstOfSelfIso [IsAbsIntegrallyClosedLocal Ω] :
    CommAlgCat.of OFlat OFlat ≅ (TestOver.toTest Ω ⋙ oFlatLocConst).obj (.ofSelf Ω) :=
  CommAlgCat.isoMk (.ofBijective _ (Algebra.TensorProduct.includeLeft_bijective
    ((bijective_const_of_isDomain (B := .of Ω)).of_comp_left up_injective)))

end New.Variety

/-! ## Finite generation of p-adic cohomology and continuity of the Galois action -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.PeriodMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
-/

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.AlgebraicGeometry _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

omit [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- Let `γ` send `a ⊗ x` to `θ (a ⊗ 1 ⊗ w)`, where `w` is the Witt vector over the tilt obtained
from `x`, and let `β` act as `σ` on the elements `θ (a ⊗ 1 ⊗ w)` with `w` fixed by Frobenius
(`ActsAsOnFrobeniusFixed`). Then the comparison `x ↦ γ (σ a ⊗ x)` is the comparison
`x ↦ γ (a ⊗ x)` followed by `β`, since Witt vectors of locally constant `𝔽_p`-valued functions are
fixed by Frobenius. -/
lemma coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    {g : Gp p} {σ : K →ₗ[ℤ_[p]] K} {β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ}
    (hβ : ActsAsOnFrobeniusFixed θ g β σ) (a : K) :
    -- `cmp b` is the comparison `x ↦ γ (b ⊗ x)`
    let cmp (b : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
      ⟨genericTest, whiskerLeft genericTest (tensorWith.mk K b _) ≫ coeffMap γ⟩
    (cmp (σ a)).coeffHom = ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom := by
  intro cmp
  ext c ⟨w⟩
  let w' : WittVector p c.TiltRing := WittVector.map (locConstToTilt.app c).hom.toRingHom w
  have h_frob (i : ℕ) : w'.coeff i ^ p = w'.coeff i :=
    (map_pow ..).symm.trans (congrArg _ (LocallyConstant.ext fun _ ↦ ZMod.pow_card _))
  have h_acts : β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ =
      ⟨periodTmul θ c (σ a) w'⟩ := hβ c a w' h_frob
  -- both sides are `θ (σ a ⊗ 1 ⊗ w')`: the left one by `hγ`, the right one by `hγ` and `hβ`
  have h_lhs : (cmp (σ a)).coeffHom.app c ⟨w⟩ = ⟨periodTmul θ c (σ a) w'⟩ :=
    congrArg ULift.up (hγ c (σ a) w)
  have h_rhs : ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom.app c ⟨w⟩ =
      β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ :=
    congrArg (β.app c) (congrArg ULift.up (hγ (PadicTest.twist g c) a w))
  exact h_lhs.trans (h_rhs.trans h_acts).symm

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.CrystallineFrobenius
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

The `p`-adic cohomology `New.Variety.ellAdicCohom` of a proper scheme `Y` is crystalline when `Y` is
charted (`New.Variety.IsCharted`) over a noetherian ring `R` that maps into the valuation ring of a
`p`-adic place of `Ω`, and over `Ω`. A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between
maps of proper schemes (`New.Variety.CongruenceRelation`) gives the same relation between the
operators on `New.Period.Bmax ⊗ Vⁿ(Y)`.

## Overview of this theory

Let `R` be a commutative ring and `Ω` a fixed algebraic closure of `ℚ` that is an `R`-algebra. Call
a scheme charted over a ring if it is built from charts étale over tori (`New.Variety.IsCharted`).
Let `Vⁿ(Y)` be `New.Variety.ellAdicCohom` for `ℓ = p`, that is, `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)`. A place above
`p` is given by a valuation ring `A` of `Ω` containing the image of `R`.

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over an
  algebraically closed field `Ω` mapping to `ℂ_p`. Let `M` be a module over the tilt `O♭` of
  `O_{ℂ_p}`, with `B ↦ B ⊗ M` acyclic along tilting at perfect `O♭`-algebras. Then the cohomology of
  `Y_Ω` commutes with flat extension of coefficients, and each `Hⁿ(Y_Ω, 𝔽_p)` is finite. If also `R`
  maps compatibly to `O_{ℂ_p}`, the cohomology of `Y_Ω` with coefficients (locally constant `O♭`)
  `⊗ M` maps bijectively to that of `S ↦ Y(S)`. Here `S` runs over the `p`-adic test rings
  (`New.Variety.PadicTest`), with coefficients `S♭ ⊗ M`.
* `New.Variety.exists_period_map`: let `R` map to `O_{ℂ_p}` compatibly with an embedding `Ω → ℚ̄_p`.
  Let `S` be a `p`-torsion-free, `p`-adically complete `A_inf`-algebra and `K` a flat `S`-algebra
  over `ℚ_p`, as in `IsPeriodRingPair`. There are `K`-linear maps from `K ⊗ Vⁿ(Y)` to `Hⁿ` of
  `T ↦ Y(T)` on test rings `T`, with coefficients built from `K` and `W(T♭)`. These maps are natural
  and Galois-compatible. They are bijective when `Y` is proper and charted over `Ω`.
* `New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`: let `R` be noetherian, `K` a field,
  and `Y` proper and charted over `R` and over `Ω`. Then the decomposition group of `A` over `K`
  acts crystallinely on `Vⁿ(Y)`. Let `W` be proper and charted over `Ω`, with maps `uᵢ : W ⟶ Y`.
  Suppose that `∑ mᵢ [Frob^{aᵢ}(uᵢ x)] = 0` at the field-valued points `x` of the special fibre of
  `W`. Suppose also that each `γᵢ` in the decomposition group acts on the residue field as
  `x ↦ x ^ (1/p^aᵢ)`. Then `∑ mᵢ uᵢ^* ∘ linearFrob(γᵢ, aᵢ) = 0` on `Bmax ⊗ Vⁿ(Y)`.
* `New.Variety.exists_hasHodgeTateWeight`: let `Y` be proper, smooth of relative dimension `d` and
  charted over `Ω`. Let `E` be a field between `R` and `Ω`, and let `E → k → ℚ̄_p` be compatible,
  with a section `ε` of `k → ℚ̄_p`. Fix `h`, a proper `W`, and a class `x` in degree-`q` Hodge
  cohomology of `Y` over `E`. Then there are `v` in `ℂ_p ⊗ V^(q+h)(Y)` and an `ε`-semilinear map `Θ`
  with two properties. First, `v` has Hodge–Tate weight `h` for the decomposition group over `E`.
  Second, `hodgeTateMap h (u^* x) = Θ(u^* v)` for every `u : W ⟶ Y`.

These replace the primitive, crystalline and Hodge–Tate comparison theorems (Faltings, Scholze,
Bhatt–Morrow–Scholze) as used in `Lib.Shimura.Eigenspace`. There is no integral form, no Hodge–Tate
decomposition, and no identification with étale or crystalline cohomology.

`Descent` defines the test rings and proves acyclicity for almost coefficients. `Duality` on powers
of `ℙ¹`, with `Lib.Cohomology.SmoothBaseChange`, extends the comparison from a point to `Y`.
`Primitive` deduces the first result and lifts it to periods by `Completion`; the map is in
`HodgeTate.PeriodMap`. `Crystalline` uses `ToricTower` (roots of one unit at a time) for the
crystalline statement, and `CrystallineFrobenius` treats Frobenius. `HodgeTate` builds the
Hodge–Tate map.

## Main definitions and results

* `New.Variety.exists_cancels_frobPow_locally`: if p divides a power of z and a fixed power of z
  divides the image of 𝔴, then near each maximal ideal of a test the relation holds modulo z.

Notions from other files:
* `New.Variety.Cancels`: the integers m_i add up to zero on every fibre of a family v_i, that is, Σ
  m_i [v_i] = 0 in the free abelian group on the v_i.
* `New.Variety.CongruenceRelation`: Σ m_i [F_i u_i(x)] = 0 (`New.Variety.Cancels`) for every point x
  of W in a field of characteristic p that kills 𝔴, where F_i is the a_i-th iterate of Frobenius.
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, not Fontaine's B_cris), over
  which crystalline representations are defined.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Congruence relation for the crystalline Frobenius. In the literature, characteristic
polynomials are compared through cycle classes. Here a relation among Frobenius twists of maps,
given on points of the special fibre, is carried directly to a relation among operators on
crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math. 100, §4.2.3,
through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over finite fields,
1974, Invent. Math. 23, Thm 2(2); for the ramified base, Berthelot–Ogus, F-isocrystals and de Rham
cohomology I, 1983, Invent. Math. 72.
-/

/-!
## A Frobenius relation on p-adic tests modulo an element of O_C

A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between maps u_i : W → Y of proper R-schemes,
known at points x in fields that kill an ideal 𝔴 (`New.Variety.CongruenceRelation`), is carried over
to points with values in p-adic tests (`New.Variety.PadicTest`), modulo an element z of O_C.
-/

/-!
## Crystallinity and the Frobenius congruence relation

The period map of `New.Variety.exists_period_map` identifies `Bmax ⊗ Vⁿ(Y)` with cohomology on
`p`-adic tests. The classes that come from points over the period ring modulo its ideal
`New.Variety.pdIdeal` span it (`New.Variety.span_range_crysComparison_pull_eq_top`). On such classes
an operator is determined by how it moves those points. The trivial relation `[y] - [y] = 0` gives
Galois invariance.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Fact _root_.CharP _root_.GRHReadable.New.Variety.Comparison _root_.Algebra.TensorProduct _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.Set _root_.Set

/-- Suppose the structure map `hP.algebraMap : Ainf → Amax` commutes with the action of
`(a, σ) ∈ FrobGal`. Then there is a natural transformation `τ` from the σ-twisted period sheaf to
the untwisted one. These are the functors from p-adic tests to commutative rings sending a test `c`
to the p-adic completion of `Amax ⊗ W(c^♭)`, with the tilt taken of `PadicTest.twist σ c` for the
twisted sheaf. `τ` sends the class of `b ⊗ w` to `((a, σ) • b) ⊗ W(Frob^a)(w)`, and modulo the
divided-power ideal (`pdQuotientMap`) it sends `testToPdReduction y` to
`(testToPdReduction y) ^ p ^ a` for every `y` in the ring `c.ProdRing` of the test. -/
lemma exists_period_twist {p : ℕ} [ThePrime p] [hP : CrysPeriodAlgebra] (a : ℕ) (σ : Gp p)
    (h_smul : ∀ z : Ainf,
      ((.ofAdd a, σ) : FrobGal) • hP.algebraMap z = hP.algebraMap (((.ofAdd a, σ) : FrobGal) • z)) :
    ∃ τ :
          PadicTest.twist σ ⋙ (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat ⟶
            (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat,
      (∀ {c : PadicTest} {b b' : Amax} {w w' : WittVector p c.TiltRing},
        toRingHom FrobGal Amax (.ofAdd a, σ) b = b' →
        WittVector.map (iterateFrobenius c.TiltRing p a) w = w' →
        τ.app c (AdicCompletion.of _ _ (b ⊗ₜ w)) = .of _ _ (b' ⊗ₜ w')) ∧
      ∀ (c : PadicTest) (y : c.ProdRing),
        pdQuotientMap (τ.app c).hom (testToPdReduction.app ((PadicTest.twist σ).obj c) y) =
          testToPdReduction.app c y ^ p ^ a := by
  -- The action `t` on `Amax ⊗ W(c♭)` passes to the completion.
  let F : Amax →+* Amax := toRingHom FrobGal Amax (.ofAdd a, σ)
  obtain ⟨t, ht⟩ := exists_tensor_twist (ψ := PadicTest.twist σ) (Θ := tilt ⋙ wittFunctor) F h_smul
    ⟨fun c ↦ CommRingCat.ofHom (WittVector.map (iterateFrobenius c.TiltRing p a)),
      fun _ _ _ ↦ ext_apply fun _ ↦ ext fun _ ↦ (map_pow ..).symm⟩
    fun _ _ ↦ ext fun _ ↦ (congrArg (fun x ↦ x ^ p ^ a) (tiltMap_comp ..)).trans (map_pow ..).symm
  let τ :
      PadicTest.twist σ ⋙ (tilt ⋙ periodAlg Amax) ⋙ forget₂ .. ⟶
        (tilt ⋙ periodAlg Amax) ⋙ forget₂ .. :=
    (Functor.whiskerRight t
      (.mk _ (CommAlgCat.ofHom ·.hom.toIntAlgHom) ⋙ algCompletion ℤ p ⋙ forget₂ _ CommRingCat) :)
  have hτ {c b b' w w'} (hb : F b = b')
      (hw : WittVector.map (iterateFrobenius c.TiltRing p a) w = w') :
      τ.app c (.of _ _ (b ⊗ₜ w)) = .of _ _ (b' ⊗ₜ w') :=
    (adicMap_algebraMap ..).trans (congrArg _ ((ht ..).trans (congrArg₂ _ hb hw)))
  refine ⟨τ, hτ, fun c y ↦ ?_⟩
  -- Untilts exhaust the test, and `τ` raises a Teichmüller element to the power `p ^ a`.
  obtain ⟨b, rfl⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) y
  rw [← fontaineTheta_teichmuller]
  refine (congrArg (pdQuotientMap (τ.app c).hom) (testToPdReduction_theta ..)).trans ?_
  refine (congrArg _ (hτ (map_one _) (map_teichmuller ..))).trans ?_
  refine (testToPdReduction_theta c
    (teichmuller p (iterateFrobenius c.TiltRing p a b))).symm.trans ?_
  rw [fontaineTheta_teichmuller, fontaineTheta_teichmuller, iterateFrobenius_def, map_pow]
  exact map_pow (testToPdReduction.app c).hom _ _

/-- Degree-`n` cohomology of the points of `V` in `B ⧸ pdIdeal B`, where `B` runs over the
`p`-torsion-free, `p`-adically complete `W(k)`-algebras and `R` acts through `teichReduction πk`,
with coefficients `B`. The periods `C z` of `map_J_tensorAction_eq_pull` and
`sum_linearFrob_apply_eq_zero` are indexed by its elements `z`. -/
noncomputable abbrev crysClasses (p : ℕ) [ThePrime p] {R : CommRingCat} {k : Type}
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) {Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) (n : ℕ) : Type 2 :=
  H (freeAb.obj (pdReduction (teichReduction (p := p) πk) ⋙ V.toFunctor))
    (moduleCoeff (asModules (ObjectProperty.ι fun A : CommAlg (WittVector p k) ↦
      IsCompleteTorsionFree A))) n

/-- Let `z ^ p ^ a = z` on `k`, and let `W(k) → A_max` agree with `integersToPdQuotient` on the
Teichmüller lifts of the image of `R` (`hr`). Then `x ↦ x ^ p ^ a` on `B ⧸ pdIdeal B`, for the
crystalline tests `B`, is a map of `R`-algebras from the structure through `integersToPdQuotient` to
the structure through `teichReduction πk`. -/
noncomputable def frobPowHom {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] {R : CommRingCat}
    [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :
    pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶
      CrysTest.restrictScalars (WittVector p k) ⋙ pdReduction (teichReduction (p := p) πk) where
  app B := CommAlg.homOfRingHom (frobPow B.p_eq_zero_mod_pdIdeal a) fun z ↦ by
    -- `z ^ p ^ a` and `z` have the same image in `k`.
    have hz : pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z) ^ p ^ a := by
      rw [← map_pow, ← map_pow, ← hr, map_pow πk, ha (πk z)]
    exact ((congrArg (pdQuotientMap _) hz).trans (map_pow ..)).symm
  naturality _ _ _ := by
    ext
    exact (map_pow ..).symm

/-- For `a = 0` the map `frobPowHom` is `x ↦ x ^ p ^ 0 = x`, so it is bijective at every test. -/
lemma bijective_frobPowHom_zero_app {p : ℕ} [ThePrime p] [CrysPeriodAlgebra]
    {R : CommRingCat} [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (B : CrysTest Amax) :
    Bijective ((frobPowHom πk hr 0 pow_one).app B) := by
  have h_id : ⇑((frobPowHom πk hr 0 pow_one).app B) = id := funext pow_one
  rw [h_id]
  exact bijective_id

/-- Let `algebraMap : W(k) → A_max` be the unique lift of `ℓ : k → A_max ⧸ pdIdeal A_max` (`h_lift`,
`h_lift_unique`), where `ℓ` comes from `integersToPdQuotient` on `R` (`hℓ`). If `z ^ p ^ a = z` on
`k`, then the pair `(a, toGp s)` fixes the image of `W(k)` in `A_max`. -/
lemma toRingHom_algebraMap_witt_eq {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] (πk : R →+* k) (hπk : Surjective πk) (ℓ : k →+* Amax ⧸ pdIdeal Amax)
    (hℓ : ∀ z : R, ℓ (πk z) = integersToPdQuotient (algebraMap R OC z))
    [Algebra (WittVector p k) Amax]
    (h_lift : ∀ w : WittVector p k,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax w) = ℓ (w.coeff 0))
    (h_lift_unique : ∀ g' : WittVector p k →+* Amax,
      (∀ w : WittVector p k, pdQuotientMk Amax (g' w) = ℓ (w.coeff 0)) →
        g' = algebraMap (WittVector p k) Amax)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (w : WittVector p k) :
    toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
      algebraMap (WittVector p k) Amax w := by
  let μ : FrobGal := (.ofAdd a, toGp s)
  let F : Amax →+* Amax := toRingHom FrobGal Amax μ
  -- By `ha`, the map `F ∘ algebraMap` lifts the same map `ℓ` as `algebraMap`.
  refine RingHom.congr_fun (h_lift_unique (F.comp (algebraMap (WittVector p k) Amax)) fun w ↦ ?_) w
  obtain ⟨y, hy⟩ := hπk (w.coeff 0)
  obtain ⟨b : OFlat, hb⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) (algebraMap R OC y)
  have h_inv : μ.2 • algebraMap R OC y = algebraMap R OC y :=
    Subtype.ext (by simp [μ, ← he_algebraMap, he_smul])
  calc
    _ = pdQuotientMap F (integersToPdQuotient (algebraMap R OC y)) :=
      congrArg (pdQuotientMap F) ((h_lift w).trans (by rw [← hℓ, hy]))
    _ = integersToPdQuotient (μ • b).untilt := by
      rw [← hb, integersToPdQuotient_untilt, integersToPdQuotient_untilt, ← smul_teichmuller,
        ← h_smul]
      rfl
    _ = integersToPdQuotient ((μ.2 • b.untilt) ^ p ^ a) := congrArg _ (untilt_frobGal_smul μ b)
    _ = ℓ (w.coeff 0) := by rw [hb, h_inv, ← map_pow (algebraMap R OC), ← hℓ, map_pow, ha, hy]

/-- The main step of `ellAdicCohom.isCrystalline_and_linearFrob_rel`, for a period map `J` and a
subfunctor `V` of the points of `Y`. Let `C z` restrict on `V` to the pull-back of the crystalline
class `z` along the reduction of points (`hC`), and let every pair `(a, toGp s)` with
`z ^ p ^ a = z` on `k` fix `W(k)` in `A_max`. If `z ^ p ^ a = z` on `k`, then `(a, toGp s)` acting
on `Bmax`, with `s` acting on the cohomology, sends `C z` to a period that restricts to the
pull-back of `z` along the reduction of points followed by `Frob ^ a`. -/
lemma map_J_tensorAction_eq_pull {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_witt_fixed : ∀ a : ℕ, (∀ z : k, z ^ p ^ a = z) → ∀ (s : Γ) (w : WittVector p k),
      toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
        algebraMap (WittVector p k) Amax w)
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {Y : Over (Spec R)} (V : Subfunctor (algPointsOf R R Y)) (n : ℕ)
    {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (hC : ∀ z : crysClasses p πk V n, H.map (periodCoeff (p := p))
        (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n (J Y (C z)) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller 0 pow_one))) n z)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n) :
    H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
        (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
          (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z := by
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  let μ : FrobGal := (.ofAdd a, toGp s)
  let F : Amax →+* Amax := toRingHom FrobGal Amax μ
  -- `μ` acts on the period sheaves: by `τ` over `Amax` and by `β` over `Bmax`.
  obtain ⟨τ, hτ, h_eta⟩ := exists_period_twist a (toGp s) (h_smul μ)
  obtain ⟨β, hβ⟩ := exists_tensor_twist (τ := F) (toRingHom FrobGal Bmax μ) (by simp [F]) τ
    fun _ _ ↦ hτ rfl (map_one _)
  let cmp : Comparison Ψ Ψ := ⟨PadicTest.twist (toGp s),
    (Functor.whiskerRight β (liftCoeff (forget₂ _ RingCat ⋙ forget₂ ..)) :)⟩
  -- `F` fixes the image of `W(k)` (`h_witt_fixed`), so `τ` is a map `κ` of algebras over `W(k)`.
  let κ : PadicTest.twist (toGp s) ⋙ crysComparison.functor ⟶ crysComparison.functor :=
    { app c := ⟨ofHom ⟨(τ.app c).hom, fun _ ↦ hτ (h_witt_fixed a ha s _) (map_one _)⟩⟩
      naturality _ _ _ := by
        ext
        apply τ.naturality_apply }
  -- `incl` includes the points of `V`, `δ` twists them by `s`, and `red a ha` reduces them and
  -- composes with `Frob ^ a`.
  let incl := freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι
  let δ := Functor.whiskerRight (toTwistAlg he_algebraMap he_smul s) (freeAb V.toFunctor)
  let red (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :=
    freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))
  let Zcr := freeAb (pdReduction (teichReduction (p := p) πk) ⋙ V.toFunctor)
  let α : _ ⟶ (crysComparison.trans cmp).functor ⋙ Zcr :=
    δ ≫ (PadicTest.twist (toGp s)).whiskerLeft (red 0 pow_one)
  -- Moving the reduced points by `κ` is composing them with `Frob ^ a`.
  have h_points : α ≫ Functor.whiskerRight κ Zcr = red a ha := by
    ext c : 2
    let ZV := freeAb V.toFunctor
    refine ((ZV.map_comp ..).trans ((ZV.map_comp ..) =≫ _)).symm.trans
      (congrArg _ (ext_apply fun y ↦ ?_))
    -- `x ^ p ^ 0 = x`, then `h_eta`
    exact (congrArg (pdQuotientMap (τ.app c).hom) (pow_one _)).trans (h_eta c y)
  -- Twisting the coefficients by `β` is moving the period ring by `κ`: both give `1 ⊗ τ x`.
  have h_coeff : (crysComparison.trans cmp).coeffHom =
      Functor.whiskerRight κ _ ≫ crysComparison.coeffHom := by
    ext
    -- `hβ` at `1 ⊗ x`, with `μ 1 = 1`.
    exact congrArg up ((hβ ..).trans (congrArg (· ⊗ₜ _) (toRingHom FrobGal Bmax μ).map_one))
  have h_pull : (crysComparison.trans cmp).pull α n = crysComparison.pull (red a ha) n :=
    (congrArg (pull ⟨_, ·⟩ _ n) h_coeff).trans
      ((pull_whiskerRight κ crysComparison.coeffHom _).trans
        (congrArg (crysComparison.pull · n) h_points))
  -- `J` turns the action of `μ` and `s` into the comparison `cmp`, because `β` acts by `μ` on
  -- `Bmax` and fixes the Witt vectors with coefficients in the prime field.
  have h_twist : J Y (tensorAction Bmax μ (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z)) =
      cmp.pull (freeAbMap (toTwistPoints he_algebraMap he_smul s Y)) n (J Y (C z)) :=
    hJ.equivariant Y s _ cmp.coeffHom (fun c b w hw ↦
      -- The coordinates of `w` are fixed by Frobenius, so `Frob ^ a` fixes `w`.
      have h_frob_w : WittVector.map (iterateFrobenius c.TiltRing p a) w = w :=
        ext fun i ↦ (congrFun (pow_iterate ..) _).symm.trans (iterate_fixed (hw i) _)
      congrArg up ((hβ ..).trans (congrArg _ (hτ (map_one _) h_frob_w)))) _
  -- Twisting points by `s` commutes with the inclusion of the points of `V`.
  have h_square : incl ≫ freeAbMap (toTwistPoints he_algebraMap he_smul s Y) =
      δ ≫ cmp.functor.whiskerLeft incl :=
    freeAb.hom_ext fun _ _ ↦ rfl
  refine .trans ?_ ((pull_trans z).trans (DFunLike.congr_fun h_pull z))
  calc
    _ = cmp.pull δ n (H.map Ψ incl n (J Y (C z))) :=
      (congrArg (H.map Ψ incl n) h_twist).trans (map_pull_eq_pull_map h_square n _)
    _ = cmp.pull δ n (crysComparison.pull (red 0 pow_one) n z) := congrArg _ (hC z)

/-- The congruence relation of `ellAdicCohom.isCrystalline_and_linearFrob_rel` on one period `C z`.
Let `periodCoeff` have Zariski descent (`h_zar`), let `V` be cohomologically dense (`hV_dense`), and
let the periods be fixed by `Γ` (`h_fixed`) and moved by the Weil pairs as in `h_action`. If the
relation of the points `Frob ^ a i (u i x)` holds near every closed point of a test once `p` and
`x₀` vanish (`h_rel_loc`), and `integersToPdQuotient` kills `x₀`, then
`∑ m i • (u i)^* ∘ linearFrob (γ i) (a i)` kills `C z`. -/
lemma sum_linearFrob_apply_eq_zero {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {W Y : Over (Spec R)} [IsProper W.hom] [IsCharted W Ω] (V : Subfunctor (algPointsOf R R Y))
    (n : ℕ) {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (h_zar : HasZariskiDescent PadicTest.ringFunctor (periodCoeff (p := p)))
    (hV_dense : IsCohomDense (periodCoeff (p := p)) (V.whisker (algFunctor ⋙ restrictAlg R OC)))
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (h_crys : IsCrystalline (ellAdicCohom.galoisAction R Ω Γ Y n))
    (h_fixed : ∀ {𝓕 : Filter Γ} (z : crysClasses p πk V n),
      C z ∈ fixedPeriods (ellAdicCohom.galoisAction R Ω Γ Y n) Bmax 𝓕)
    (h_action : ∀ (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n),
      H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
          (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
            (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
        crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z)
    (h_pow : ∀ {s : Γ} {f : ℕ}, IsWeilPair (toGp s) f → ∀ z : k, z ^ p ^ f = z)
    {ι : Type} [Fintype ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ) (γ : ι → Γ) (m : ι → ℤ)
    (hW : ∀ i : ι, IsWeilPair (toGp (γ i)) (a i)) (x₀ : OC) (hx_zero : integersToPdQuotient x₀ = 0)
    (h_rel_loc : ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
      (𝔪 : Ideal ((algFunctor ⋙ restrictAlg R OC).obj c)), 𝔪.IsMaximal →
      ∃ b ∉ 𝔪, ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
        (ρ : (algFunctor ⋙ restrictAlg R OC).obj c →+* D),
        IsUnit (ρ b) → ρ (c.structureMap x₀) = 0 →
          Cancels m fun i : ι ↦ Spec.map (CommRingCat.ofHom ((frobPow hpD (a i)).comp ρ)) ≫
            x.down.left ≫ (u i).left)
    (z : crysClasses p πk V n) :
    (∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob (ellAdicCohom.galoisAction R Ω Γ Y n) (γ i) (a i)) (C z) = 0 := by
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  let V' := V.whisker (algFunctor ⋙ restrictAlg R OC)
  -- It suffices to work on the dense set `T` of points of `W` that every `u i` sends into `V`.
  let T := ⨅ i, V'.preimage (testPoints.map (u i))
  have hT : IsCohomDense Ψ T := InfClosed.iInf_mem (s := IsCohomDense Ψ) (fun _ hU _ ↦ hU.inf)
    (.of_top_le le_rfl) fun _ ↦ hV_dense.preimage _
  refine (hJ.bijective W).injective ((hT.isCohomEquiv n).1 ?_)
  -- `linearFrob` acts on the fixed period `C z` as the Weil pair, giving the class `y i`, and `J`
  -- commutes with pull-backs.
  let y (i : ι) : H (freeAb.obj (testPoints.obj Y)) Ψ n :=
    J Y (tensorAction Bmax ((.ofAdd (a i), toGp (γ i)) : FrobGal)
      (ellAdicCohom.galoisAction R Ω Γ Y n (γ i)) (C z))
  simp [linearFrob_apply h_crys.isPotentiallyCrystalline (hW _), h_fixed, hJ.natural, Ψ, H.map_map]
  show ∑ i, m i • H.map Ψ (freeAb.map T.ι ≫ freeAb.map (testPoints.map (u i))) n (y i) = 0
  -- `δ i` takes a point `w` of `T` to `u i w`; `red i` takes it on to the point over the period
  -- ring modulo divided powers, composed with `Frob ^ a i`.
  let δ (i : ι) : T.toFunctor ⟶ V'.toFunctor := T.homOfLe (iInf_le _ i) ≫ Subfunctor.fromPreimage ..
  let red (i : ι) := toCrysPoints V (frobPowHom πk h_teichmuller (a i) (h_pow (hW i)))
  let v (i : ι) := δ i ≫ red i
  -- On `T` the `i`-th term is the pull-back of the crystalline class `z` along `v i`.
  have h_term (i : ι) : H.map Ψ (freeAb.map T.ι ≫ freeAb.map (testPoints.map (u i))) n (y i) =
      crysComparison.pull (freeAbMap (v i)) n z :=
    calc
      _ = H.map Ψ (freeAb.map (δ i)) n (H.map Ψ (freeAb.map V'.ι) n (y i)) :=
        (congrArg (H.map Ψ · n (y i)) freeAb.hom_ext).trans (H.map_comp ..)
      _ = H.map Ψ (freeAb.map (δ i)) n (crysComparison.pull (freeAbMap (red i)) n z) :=
        congrArg _ (h_action _ (h_pow (hW i)) _ z)
      _ = _ := H.map_map (δ i) (red i) _
  -- So it remains to see that the locus where `∑ m i [v i w] = 0` is locally everything in `T`.
  suffices h_loc : IsZariskiLocallyTop PadicTest.ringFunctor (relationLocus m v) from
    (Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·) (h_term i)).trans
      (H.sum_map_eq_zero_of_relationLocus m v (h_zar h_loc).isCohomEquiv _)
  intro c w 𝔪 h𝔪
  obtain ⟨b, hb, h_rel⟩ := h_rel_loc c (T.ι.app c w) 𝔪 h𝔪
  refine ⟨b, hb, fun B f hf ↦ ?_⟩
  -- Apply `h_rel` in the period ring of `B` modulo divided powers, where `p` and `x₀` vanish.
  let π := (testToPdReduction.app B).hom.comp f
  have h_cancel : Cancels m fun i ↦ Spec.map (CommRingCat.ofHom
      ((frobPow (crysThickening.obj B).p_eq_zero_mod_pdIdeal (a i)).comp π.toRingHom)) ≫
        (T.ι.app c w).down.left ≫ (u i).left :=
    h_rel _ _ π.toRingHom (hf.map (testToPdReduction.app B).hom)
      ((π.commutes x₀).trans ((congrArg (pdQuotientMap _) hx_zero).trans (map_zero _)))
  refine ((congrArg _ (funext fun i ↦ ?_)).mpr h_cancel).mono fun _ _ he ↦
    Subtype.ext (down_injective (Over.OverMorphism.ext he))
  -- The point `v i` of the image of `w` in `B` is `Frob ^ a i (u i w)`, read through `π`.
  exact (_ ≫= Category.assoc ..).trans (Spec.map_comp_assoc ..).symm

end New.Variety
end GRHReadable
end


