-- Prove2me | Definitions.hex_9e.hex_b7.Def_GRHReadableT042
-- name    : GRHReadableT042
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:15:53.215058+00:00
-- url     : https://prove2.me/theorems/9eb7cb3c-09b2-57fc-b801-0f2c85ca40a7
-- title:
--   Definitions bundle GRHReadableT042 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 92 declarations of that development: 3 definitions, 1 inductive type or structure, 3 instances and 85 theorems. The definitions and types are `GRHReadable.New.IsExpLimit`, `GRHReadable.New.PEL.rTorsion`, `GRHReadable.New.ThetaTori.IsHermitianAction.MulKernel`, `GRHReadable.New.Variety.ThetaNull.IsFlatClosure`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.General.Algebra.FittingIdealsAndLengths`, `Lib.General.Geometry.GaloisCovers`, `Lib.General.Geometry.GeometricPoints`, `Lib.General.Geometry.SerreTheorem`, `Lib.General.Geometry.SmoothnessCriterion`, `Lib.General.NumberTheory.SUnitsAndClassNumber`, `Lib.Shimura.AbelianScheme.TangentCoordinates`, `Lib.Shimura.ArcExtension`, `Lib.Shimura.GoodReduction.GaussSums`, `Lib.Shimura.ThetaGroup`, `Lib.Shimura.ThetaModuli.FlatClosure`, `Lib.Shimura.ThetaModuli.PELThetaTori`, `Lib.Shimura.Uniformisation.AdelicFrames`, `Lib.Shimura.Uniformisation.AppellHumbert`, `Lib.Shimura.Uniformisation.HolomorphicFamilies`, `Lib.Shimura.Uniformisation.LieExponential`.
--
--   **Imports.** It imports the bundles `GRHReadableT022`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT027`, `GRHReadableT030` and `GRHReadableT031` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT058` and `GRHReadableT059`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_a1.hex_7e.Def_GRHReadableT022
import Definitions.hex_72.hex_66.Def_GRHReadableT024
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_64.hex_0e.Def_GRHReadableT026
import Definitions.hex_24.hex_3e.Def_GRHReadableT027
import Definitions.hex_19.hex_11.Def_GRHReadableT030
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

instance instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a) :=
  h.finiteQuotient (by simp [NeZero.ne])

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

/-! ### Maps and monotonicity of relative lengths -/

/-! ### Length bounds over a discrete valuation ring -/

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
-- module Solutions.GRHReadable.Lib.General.Geometry.GeometricPoints
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.EtaleChart.mono_pointMap _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Geometric points, specialisation, separating products and integral abelian varieties

Let `k` be an algebraically closed field. For schemes and morphisms locally of finite type, points
with values in `k` detect nonempty locally closed sets and images of morphisms, and this is used to
spread properties over commutative group schemes.
Smooth morphisms are shown to be geometrically reduced, and abelian schemes over `k` are shown to be
integral. The file also records that flat morphisms are injective on stalks. Finally it gives
criteria for families of complex points to be separating over a stalk of the base and on a product
of flat schemes.

## Main definitions and results

* `New.exists_section_mem`, `New.exists_point_mem`: a nonempty locally closed set in a scheme
  locally of finite type over `k` contains a `k`-point.
* `New.IsDenseFamily.of_fibres`: if the complex points `η i` are dense in `S` and `A` is smooth over
  `S`, a family containing every complex point of `A` over the `η i` is dense in `A`.
* `New.AddObj.property_of_isOpenImmersion`: take a commutative group scheme (`New.AddObj`) locally
  of finite type over `k`. A property induced by a property of ring maps spreads from a nonempty
  open part to the whole scheme, by translation.
* `New.AddObj.smoothOfRelativeDimension_of_fibres`: the relative dimension of an abelian scheme can
  be read off the fibres through a dense family of points.
* `New.isSeparatingFamily_stalk`: for `A` and `S` reduced and dense points of `A` with finitely many
  images in `S`, the lifts of those that factor through a stalk of `S` separate the base change of
  `A` to that stalk.
* `New.IsSeparatingFamily.prod`: separating points of `B`, paired with dense points of the fibres of
  `A` over their images in `S`, separate `A ×_S B`, for `A`, `B` flat and locally of finite type,
  `A` reduced, and `S` reduced, locally noetherian, with finitely many dense complex points.

Notions from other files:
* `New.IsDenseFamily`: the images of a family of complex points are dense.
* `New.IsSeparatingFamily`: the family is dense and the scheme is reduced.
* `New.IsAbelianScheme`: a smooth proper commutative group scheme on which multiplication by every
  `m ≠ 0` is surjective.
* `New.translation`: translation x ↦ x + z by a section z of a commutative group scheme.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

/-! ## Points over algebraically closed fields -/

/-!
## Geometric reducedness of smooth morphisms and integral abelian varieties

Two instances. A smooth morphism of schemes is geometrically reduced (locally it is étale over a
polynomial ring, `New.Variety.isReduced_of_algebra_etale`). An abelian scheme over an algebraically
closed field is integral. Here `New.IsAbelianScheme` asks a commutative group scheme to be smooth,
proper and divisible (multiplication by each `m ≠ 0` is onto); divisibility takes the place of the
usual connectedness of the fibres, and the second instance recovers it.
-/

/-!
## Specialisation to geometric points and flat morphisms on stalks

`New.Variety.AllSpecializeTo S Q` says that every point of `S` specialises to a geometric point with
the property `Q`.
-/

/-!
## Separating families of points over a stalk and on products of flat schemes

A family of complex points of a scheme is separating (`New.IsSeparatingFamily`) if the scheme is
reduced and the points are dense (`New.IsDenseFamily`); regular functions are then determined by
their values there.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.pullback _root_.GRHReadable.Set _root_.Set _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn _root_.Filter

/-- The form of `New.stalk_eq_zero_of_forall_factor` in which the index `i`, the map `ψ` from the
stalk to `ℂ` and the factorisation of `ξ i` via `Spec.map ψ` are bundled into one triple `p` (so
that `p.snd.fst` is `ψ`): for `S` reduced with finitely many dense complex points `ξ i`, an element
`a` of the stalk at `x` is zero if `ψ a = 0` for every such triple. -/
lemma stalk_eq_zero_of_dense {S : Scheme} [IsReduced S] {J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} (hξ : IsDenseFamily ξ) {x : S} (a : S.presheaf.stalk x)
    (h_vanish : ∀ p : Σ' (i : J) (ψ : S.presheaf.stalk x ⟶ .of ℂ),
      Spec.map ψ ≫ S.fromSpecStalk x = ξ i, p.snd.fst a = 0) : a = 0 :=
  stalk_eq_zero_of_forall_factor hξ a fun i ψ hψ ↦ h_vanish ⟨i, ψ, hψ⟩

open _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant _root_.AlgebraicGeometry.LocallyOfFiniteType _root_.CategoryTheory.CartesianMonoidalCategory

/-- Let S be reduced and locally noetherian, with a finite family of complex points whose images are
dense. Let A and B be flat and locally of finite type over S, with A reduced. Let η_w be complex
points of S, and let y_w be complex points of B over η_w that separate B, meaning B is reduced and
the images of the y_w are dense. Suppose that for each w the complex points e_w(v) of A over η_w
have dense image in the fibre A ×_S Spec ℂ over η_w. Then the complex points (e_w(v), y_w) separate
A ×_S B: it is reduced and their images are dense (`New.IsSeparatingFamily`). -/
lemma IsSeparatingFamily.prod {S : Scheme} [IsReduced S] {A B : Over S} {V W J : Type} [Finite J]
    {ξ : J → (Spec (.of ℂ) ⟶ S)} {η : W → (Spec (.of ℂ) ⟶ S)} [LocallyOfFiniteType A.hom]
    [LocallyOfFiniteType B.hom] [IsLocallyNoetherian S] [Flat A.hom] [Flat B.hom]
    {y : ∀ w : W, Over.mk (η w) ⟶ B} {e : ∀ w : W, V → (Over.mk (η w) ⟶ A)}
    (hy : IsSeparatingFamily fun w : W ↦ (y w).left) (hξ : IsDenseFamily ξ)
    (h_red : IsReduced A.left)
    (he : ∀ w : W, IsDenseFamily fun v : V ↦
      (pullback.lift (e w v).left (𝟙 (Spec (.of ℂ))) (e w v).w :
        Spec (.of ℂ) ⟶ pullback A.hom (η w))) :
    IsSeparatingFamily fun ((w, v) : W × V) ↦
      ((CartesianMonoidalCategory.lift (e w v) (y w)).left : Spec (.of ℂ) ⟶ (A ⊗ B).left) := by
  obtain ⟨hB_red : IsReduced B.left, hB_dense⟩ := hy
  have : IsLocallyNoetherian A.left := isLocallyNoetherian A.hom
  have : IsLocallyNoetherian B.left := isLocallyNoetherian B.hom
  -- The smooth locus of `A` over `S`, with inclusion `j`, is dense.
  let j : A.hom.smoothLocus.toScheme ⟶ A.left := A.hom.smoothLocus.ι
  have : Smooth (j ≫ A.hom) := by
    simp [j, ← Hom.smoothLocus_eq_top_iff, ← j.preimage_smoothLocus_eq]
  have : IsDominant j := ⟨(dense_smoothLocus_of_isDenseFamily hξ A.hom).denseRange_val⟩
  have : IsSchemeTheoreticallyDominant j := of_isDominant j
  -- Hence `A ×_S B` is reduced: the flat base change `j'` of `j` is scheme-theoretically dominant,
  -- and its source is smooth over the reduced `B`.
  let j' : pullback (j ≫ A.hom) B.hom ⟶ pullback A.hom B.hom :=
    (pullbackRightPullbackFstIso A.hom B.hom j).inv ≫ snd j (fst A.hom B.hom)
  refine ⟨isReduced j', .of_closure ?_⟩
  -- The points of `A ⊗ B` over some `y w` are dense, as `A` is universally open over `S`. Such a
  -- point comes from the fibre of `A` at `η w`, where the `e w v` are dense.
  refine (hB_dense.preimage (pullback.snd A.hom B.hom).isOpenMap).mono ?_
  rintro t ⟨w, hw⟩
  have ht : pullback.snd A.hom B.hom t ∈ range (y w).left := ⟨_, hw⟩
  obtain ⟨u, rfl⟩ : t ∈ range (A ◁ y w).left := by simpa [range_map, whiskerLeft_left] using ht
  refine map_mem_closure (by fun_prop) (he w u) (forall_mem_range.2 fun v ↦ ⟨(w, v), ?_⟩)
  -- The map `A ◁ y w` from the fibre sends `(e w v, 𝟙)` to `(e w v, y w)`.
  have h_lift : lift (e w v) (𝟙 _) ≫ A ◁ y w = lift (e w v) (y w) := by simp
  exact congrArg (fun m : Over.mk (η w) ⟶ A ⊗ B ↦ m.left (IsLocalRing.closedPoint ℂ)) h_lift.symm

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.AbelianScheme.TangentCoordinates
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Étale coordinates at zero, infinitesimal points and unramified torsion

Let A be a commutative group scheme over S with an action of a ring O. The file studies the tangent
space of A at 0 through coordinate functions evaluated at points that vanish modulo a square-zero
ideal.

## Main definitions and results

* `New.IsSqZeroExt`, `New.IsInfinitesimal`, `New.tangentCoords`: square-zero extensions ψ, points
  that vanish modulo ker ψ, and their coordinates z(y) − z(0).
* `New.IsEtaleChart`, `New.exists_isEtaleChart`: étale coordinates; they exist on a smooth scheme.
* `New.IsLieChart`, `New.exists_isLieChart`: coordinates at 0 that are additive on infinitesimal
  points and in which O acts by matrices.
* `New.HasSignature`, `New.HasSignature.of_points`: the rank-one signature condition for ρ, b, b' on
  these matrices passes from a jointly injective family of ring maps to every map φ into a local
  ring for which φ(ρ b − ρ b') is a unit.
* `New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero`: torsion of invertible order in an abelian
  scheme over a local ring is unramified. The ideal I cutting out the locus where the section
  vanishes satisfies I ≤ I² by
  `New.IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero`, so I = 0 by Nakayama's
  lemma.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

noncomputable section

/-!
## Étale coordinates at 0, the Lie action and infinitesimal points

The tangent space at 0 of a commutative group scheme A over S, through coordinates. The coordinate
functions are sections over an open V. They are evaluated at ring-valued points through
`New.PointFn.ofSection`. `New.LandsIn t V` says that the point t lands in the open V, `AddObj A`
makes A a commutative group scheme over S (group structures on all Hom(T, A), functorial in T), and
`New.ModuleObj O A` is an action of the ring O on A (O-module structures on all groups Hom(T, A),
functorial in T).
-/

section TangentCoords

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TrivSqZeroExt _root_.CommRingCat _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Over _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing

namespace New

variable {S X : Scheme} {A : Over S} {ι O : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  {f : X ⟶ S} [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} {ψ : C ⟶ C'} {z : ι → Γ(A.1, V)}
  {y : Over.mk t ⟶ A} [CommRing O] [ModuleObj O A]

/-! ### Existence of charts; the signature condition -/

/-- Let y be a C-point of A over t : Spec C → S that is infinitesimal for ψ : C → C', and let a be
the morphism over S induced by a ring map χ : C → D. If φ : D → B and κ : C' → B satisfy
χ ≫ φ = ψ ≫ κ, the pull-back a ≫ y is infinitesimal for φ. -/
lemma IsInfinitesimal.precomp (hy : IsInfinitesimal ψ y) {χ : C ⟶ D} {t' : Spec D ⟶ S}
    (a : mk t' ⟶ mk t) (ha_left : a.left = Spec.map χ) {φ : D ⟶ B} (κ : C' ⟶ B)
    (h_comm : χ ≫ φ = ψ ≫ κ) : IsInfinitesimal φ (a ≫ y) := by
  -- Compose `hy` with `map κ`; by `h_comm` and `ha_left`, `map κ ≫ map ψ = map φ ≫ a.left`.
  have h_red : map κ ≫ map ψ ≫ y.left = map κ ≫ (0 : mk (map ψ ≫ t) ⟶ A).left :=
    congrArg (map κ ≫ ·) hy.map_comp_left
  ext
  simpa [ha_left, h_comm, Hom.zero_def, ← show a.left ≫ t = t' from a.w, ← map_comp_assoc,
    -map_comp] using h_red

namespace IsEtaleChart

/-! ### Points that vanish modulo a square-zero ideal -/

/-- Let the open V contain the zero C-point, and let y be a C-point that is infinitesimal for a
square-zero extension ψ. For the morphism a over S induced by a ring map χ : C → D, the
coordinates z(a ≫ y) − z(0) are those of y mapped by χ. -/
lemma tangentCoords_comp (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y)
    {χ : C ⟶ D} {t' : Spec D ⟶ S} (a : mk t' ⟶ mk t)
    (ha_left : a.left = Spec.map χ) [hψ : IsSqZeroExt ψ] :
    tangentCoords z (a ≫ y) = χ ∘ tangentCoords z y := by
  -- `y` lies in `V` because its reduction `0` does; on `V` the `z k` commute with `χ`.
  have hy_in : LandsIn y.left V :=
    hψ.landsIn_of_comp (by rw [hy.map_comp_left]; exact h_zero_in.comp _)
  simp [← comp_zero a, -comp_zero, tangentCoords, PointFn.isRegularOn_ofSection _ χ, hy_in, ha_left,
    h_zero_in, funext_iff]

/-- The coordinates z(y) − z(0) of a C-point y that is infinitesimal for the square-zero extension
ψ lie in ker ψ; here z are étale coordinates on V, which contains the zero C-point. -/
lemma map_tangentCoords_eq_zero (_hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ]
    (k : ι) :
    ψ (tangentCoords z y k) = 0 := by
  -- `ψ ∘ tangentCoords z y` is `tangentCoords z` of the reduction of `y`, which is `0`.
  have hy_zero : (homMk (map ψ) : mk (map ψ ≫ t) ⟶ mk t) ≫ y = 0 := hy
  have h_nat :=
    tangentCoords_comp (z := z) h_zero_in hy (homMk (map ψ) : mk (map ψ ≫ t) ⟶ mk t) rfl
  rw [hy_zero, tangentCoords_zero] at h_nat
  exact (congrFun h_nat k).symm

end IsEtaleChart

/-! ### Coordinates at 0 -/

variable [Fintype ι]

/-- The functions z of a chart at 0 (`New.IsLieChart`) are étale coordinates on V. -/
lemma IsLieChart.isEtaleChart {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) : IsEtaleChart A.hom V z := h_lie.1

/-- For a chart at 0 over s : Spec B → S and the point t = Spec φ ≫ s of a ring map φ : B → C,
the zero C-point of A lies in V. -/
lemma IsLieChart.zero_landsIn {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t) :
    LandsIn (0 : mk t ⟶ A).left V := (h_lie.2 ht).1

/-- For a chart at 0 over s, the point t = Spec φ ≫ s, and C-points y, x that are infinitesimal
for a square-zero extension ψ: dz(y + x) = dz(y) + dz(x), where dz = `New.tangentCoords z`. -/
lemma IsLieChart.tangentCoords_add {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t)
    {ψ : C ⟶ C'} [IsSqZeroExt ψ] {y x : mk t ⟶ A} (hy : IsInfinitesimal ψ y)
    (hx : IsInfinitesimal ψ x) :
    tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x := ((h_lie.2 ht).2 hy).2 x hx

/-- The four conditions of a chart at 0, each with its own quantifiers, give `New.IsLieChart`. -/
lemma IsLieChart.of_isEtaleChart {s : Spec B ⟶ S} {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι B} (h_chart : IsEtaleChart A.hom V z)
    (h_zero : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : mk t ⟶ A).left V)
    (h_smul : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      ∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y)
    (h_add : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y x : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      IsInfinitesimal ψ x → tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x) :
    IsLieChart A s V z m :=
  ⟨h_chart, fun _ _ _ ht ↦ ⟨h_zero ht, fun _ _ _ _ hy ↦
    ⟨h_smul ht hy, fun _ hx ↦ h_add ht hy hx⟩⟩⟩

/-- Coordinates at 0 exist. Let `A` be a commutative group scheme over `S` with an action of `O`,
smooth of relative dimension `g`, and let `s : Spec B → S` with `B` local. Then there are an open
`V` of `A`, functions `z : Fin g → Γ(A, V)` and `g × g` matrices `m(a)` over `B` (for `a` in `O`)
such that, for every ring map `φ : B → C` with induced point `t = Spec φ ≫ s`, `New.IsLieChart`
holds with the matrices `φ(m(a))`: the `z_i` are étale coordinates on `V`, the zero `C`-point lies
in `V`, and on `C`-points vanishing modulo a square-zero ideal the differentials `dz` are additive
and `a` acts on them by `φ(m(a))`. -/
lemma exists_isLieChart {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B]
    (s : Spec B ⟶ S) :
    ∃ (V : A.left.Opens) (z : Fin g → Γ(A.left, V)), ∃ m : O → Matrix (Fin g) (Fin g) B,
      ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      IsLieChart A t V z fun a : O ↦ (m a).map φ := by
  -- Work with the universal pair of infinitesimal points `Y .inl`, `Y .inr` over the square-zero
  -- extension `B ⊕ B^{2g}`, whose coordinates are the `2g` basis vectors. Every pair of such points
  -- is a pull-back of it, so the coordinates of `c • (y + y')` are linear forms over `B` in those
  -- of `y` and `y'`.
  obtain ⟨V, z, h_mem, hz⟩ := exists_isEtaleChart ((0 : mk s ⟶ A).left (closedPoint B)) hd
  have h_in {C : CommRingCat} {φ : B ⟶ C} : LandsIn (0 : mk (map φ ≫ s) ⟶ A).left V :=
    (landsIn_iff_mem.mpr h_mem).comp _
  -- `Y c` is the infinitesimal point whose `k`-th coordinate is the basis vector number `c k`.
  have h_univ_point (c : Fin g → Fin g ⊕ Fin g) :
      ∃ Y : mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A,
        IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) Y ∧
          tangentCoords z Y = inr ∘ (Pi.single · 1) ∘ c :=
    (hz.existsUnique_tangentCoords_eq h_in isSqZeroExt_fstHom _ (by simp)).exists
  choose Y hY hY_coords using h_univ_point
  -- The coefficients of the linear forms: the `B^{2g}`-parts of the universal coordinates.
  let b (c : O) : Fin g → Fin g ⊕ Fin g → B := snd ∘ tangentCoords z (c • (Y .inl + Y .inr))
  have h_coords_smul_add (c : O) {C C' : CommRingCat} {φ : B ⟶ C} {ψ : C ⟶ C'} [hψ : IsSqZeroExt ψ]
      {y y' : mk (map φ ≫ s) ⟶ A} (hy : IsInfinitesimal ψ y) (hy' : IsInfinitesimal ψ y') :
      tangentCoords z (c • (y + y')) =
        fun k ↦ φ ∘ b c k ⬝ᵥ (tangentCoords z y ⊕ᵥ tangentCoords z y') := by
    let L : Fin g ⊕ Fin g → C := tangentCoords z y ⊕ᵥ tangentCoords z y'
    have h_univ : IsInfinitesimal (ofHom (fstHom B B _).toRingHom) (c • (Y .inl + Y .inr)) :=
      IsInfinitesimal.smul (by rw [IsInfinitesimal, comp_add, hY, hY, add_zero]) c
    have h_ker (v : Fin g ⊕ Fin g → C) : ψ (v ⬝ᵥ L) = 0 := by
      simp [L, dotProduct, hz.map_tangentCoords_eq_zero h_in hy,
        hz.map_tangentCoords_eq_zero h_in hy']
    algebraize [φ.hom]
    -- The entries of `L` lie in the square-zero kernel of `ψ`, so sending the basis vectors to them
    -- is a `B`-algebra map `B ⊕ B^{2g} → C`; `q` is the induced map of schemes over `S`.
    have h_mul_eq_zero (v v' : Fin g ⊕ Fin g → B) :
        Fintype.linearCombination B L v * Fintype.linearCombination B L v' = 0 :=
      -- `Fintype.linearCombination B L v` is `(φ ∘ v) ⬝ᵥ L`, which lies in `ker ψ` by `h_ker`.
      hψ.mul_eq_zero (h_ker (φ ∘ v)) (h_ker (φ ∘ v'))
    let q : mk (map φ ≫ s) ⟶ mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) :=
      (Over.map s).map
        (specOver.map (liftEquivOfComm ⟨Fintype.linearCombination B L, h_mul_eq_zero⟩))
    -- Coordinates determine the point, so `q` pulls the universal pair back to `y`, `y'`.
    have h_pull (c : Fin g → Fin g ⊕ Fin g) {x : mk (map φ ≫ s) ⟶ A} (hx : IsInfinitesimal ψ x)
        (hL : tangentCoords z x = L ∘ c) : q ≫ Y c = x := by
      refine (hz.existsUnique_tangentCoords_eq h_in hψ (tangentCoords z x)
          (hz.map_tangentCoords_eq_zero h_in hx)).unique ⟨(hY c).precomp q rfl (φ ≫ ψ) ?_, ?_⟩
        ⟨hx, rfl⟩
      · exact hom_ext (RingHom.ext fun _ ↦ (map_add _ _ _).trans (add_eq_left.2 (h_ker _)))
      · simp [IsEtaleChart.tangentCoords_comp (z := z) h_in (hY c) q rfl, hY_coords, hL, funext_iff]
    -- The universal coordinates have no `B`-part; pull them back along `q`.
    have h_fst : ∀ k : Fin g, (tangentCoords z (c • Y .inl + c • Y .inr) k).fst = 0 := by
      simpa using hz.map_tangentCoords_eq_zero h_in h_univ
    -- `using!`: the two sides agree only after unfolding `Fintype.linearCombination`.
    simpa [b, h_pull .inl hy rfl, h_pull .inr hy' rfl, lift, h_fst, funext_iff, comp_add] using!
      IsEtaleChart.tangentCoords_comp (z := z) h_in h_univ q rfl
  refine ⟨V, z, toCols₁ ∘ b, fun {C t φ} ht ↦ IsLieChart.of_isEtaleChart hz ?_ ?_ ?_⟩
  · intro C₁ φ₁ t₁ ht₁
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    exact h_in
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y hy a
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    -- Take `y' = 0`: only the first `g` columns of `b a` remain.
    -- `using!`: the sum matches `mulVec` of the first `g` columns only up to unfolding.
    simpa [dotProduct] using! h_coords_smul_add a hy (comp_zero _)
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y x hy hx
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    -- The linear form for `c = 1` at `(y, x)` is the sum of those at `(y, 0)`, `(0, x)`.
    have h_split : tangentCoords z ((1 : O) • (y + x)) =
        tangentCoords z ((1 : O) • (y + 0)) + tangentCoords z ((1 : O) • (0 + x)) := by
      simp only [h_coords_smul_add 1 hy hx, h_coords_smul_add 1 hy (comp_zero _),
        h_coords_smul_add 1 (comp_zero _) hx]
      simp [funext_iff, dotProduct]
    simpa using h_split

end New

end TangentCoords

/-! ## Unramified torsion sections -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.HolomorphicFamilies
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic families of complex points, jets, uniformisations and theta coordinates

Except in `New.Uniformisation.hasSignature_iff`, where `O` is any commutative ring acting on `A`,
`O` is a valuation ring with fraction field `ℂ` (`New.ValuativeArc`), for example `ℂ` itself. This
file develops calculus for families of complex points of schemes over `O` without an
analytification: holomorphic families, jets and a chain rule. These notions are applied to a
uniformisation `V / L ≅ A(O)` of a commutative group scheme `A`, which yields a count of its torsion
points. The file also treats linear systems whose homogeneous coordinates are theta functions, and
their behaviour under operations on line bundles.

## Main definitions and results

* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: jets exist and are
  unique, and they obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`: on a smooth commutative group scheme, if `n • φ`
  is constant to first order in a direction, for some `n ≠ 0`, then so is `φ`.
* `New.Uniformisation.hasSignature_iff`: the condition `New.HasSignature` on the matrices of the
  action of `O` in algebraic coordinates holds iff the space `V` of a uniformisation has a common
  eigenvector `Y ≠ 0` of the maps `F a`, with eigenvalues `ρ a`, such that `F b - ρ c` maps `V` into
  the line of `Y`.
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: pull-back, power, translation and tensor product.
* `New.HasThetaCoords.riemannForm_eq_of_isFrame`: if `N ⊗ M⁻¹` has a frame, the Riemann forms and
  the multipliers of `N` and `M` agree, and along the family the frame is a constant times
  exp((B − B′)(z, z)/2)·θ′/θ.

Notions from other files:
* `New.PointFn`: a function on the points of a scheme X; it assigns to each point Spec R → X, for
  every ring R, an element of R, with no compatibility required.
* `New.LandsIn`: the point t : Spec R → X lands in the open U when all of Spec R maps into U.
* `New.IsAppellHumbert`: Appell–Humbert data (B, χ) for a lattice L: Re B is symmetric, and on L one
  has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), where E(u, v) = Im(B(u, v) − B(v, u))/(2π) is
  the Riemann form of B (`New.RealComplexForm.riemannForm`).
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with f(z + l) = χ(l)·exp(B(l,
  z) + B(l, l)/2)·f(z) for l in L.
* `New.LineBundle.IsHomogeneousCoords`, `New.LineBundle.IsLinearSystem`: v is a vector of
  homogeneous coordinates of the point t for the line bundle N when t lands in the chart U_j exactly
  when v_j is a unit, and then g_jk(t) = v_k/v_j. N is a linear system when each transition function
  g_ij is regular on U_i and zero at the points outside U_i, and the g_ij(t), j varying, are
  homogeneous coordinates of every point t of U_i.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ArcExtension` for sources.
-/

noncomputable section

namespace New

/-!
## Complex points over a valuation ring, holomorphic families and uniformisations

The analytic vocabulary for schemes over a valuation ring `O` with fraction field `ℂ`
(`New.ValuativeArc`; the case `O = ℂ` is included).
-/

section Uniformisation

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.PointFn

/-! ### Valuation rings of `ℂ` and sections over them -/

open _root_.GRHReadable.New.ValuativeArc _root_.CategoryTheory.Over _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.UniversallyClosed _root_.CategoryTheory.CartesianMonoidalCategory

/-! ### Holomorphic families of points and their jets -/

/-! ### Uniformisations and theta coordinates -/

end Uniformisation

/-!
## Germs, jets and tangent vectors of families of complex points

Families `φ` of complex points of a scheme are treated without an analytification. Sections over an
open set are functions on ring-valued points (`New.PointFn.ofSection`), and they are pulled back
along `φ`. For `New.HolomorphicAt`, `Q` is analyticity at `w₀`.

* `New.HasGermAt.of_isHomogeneousCoords`, `New.HasGermAt.of_jointly_mono`: on a projective scheme,
  `HasGermAt` can be tested on homogeneous coordinates (`New.LineBundle.IsHomogeneousCoords`) or on
  maps that separate points.
* `New.HolomorphicAt.exists_isJet`, `New.IsJet.unique`, `New.isJet_comp_iff`: a holomorphic
  family has exactly one jet for each linear map on differentials, and jets obey the chain rule.
* `New.HolomorphicAt.isFirstOrderConst_of_nsmul`, `New.Uniformisation.hasSignature_iff`: on a
  smooth commutative group scheme, if `n • φ` is constant to first order in a direction for some
  `n ≠ 0`, so is `φ`; and the signature condition on the tangent action can be read on the space
  of a uniformisation.
-/

section HolomorphicFamily

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.CartesianMonoidalCategory _root_.Filter _root_.Topology _root_.CommRingCat _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety _root_.AlgebraicGeometry.Spec _root_.GRHReadable.New.PointFn _root_.CategoryTheory.Over _root_.GRHReadable.New.LineBundle _root_.ContinuousLinearMap _root_.GRHReadable.Matrix _root_.Matrix

attribute [local instance low] Fintype.ofFinite

/-! ### Germs of families of points -/

section Germs

variable {X Y : Scheme} {ι : Type} {T : Type*} {U : X.Opens} {Q : (T → ℂ) → Prop}
  {N : LineBundle X ι} [TopologicalSpace T] {φ : T → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : T}

namespace HasGermAt

/-- If `φ` has a germ of class `Q` at `w₀`, so has its composite with a morphism `f : X ⟶ Y`. -/
lemma comp_hom (h_germ : HasGermAt Q φ w₀) (f : X ⟶ Y) : HasGermAt Q (φ · ≫ f) w₀ :=
  fun _ _ hg ↦ h_germ (hg.pull f)

/-- If `N` is a linear system, a family of class `Q` has, near `w₀`, homogeneous coordinates for `N`
of class `Q`. -/
lemma exists_isHomogeneousCoords (h_germ : HasGermAt Q φ w₀) (hN : N.IsLinearSystem) :
    ∃ p : T → ι → ℂ, (∀ i : ι, Q (p · i)) ∧
      ∀ᶠ w : T in 𝓝 w₀, N.IsHomogeneousCoords (φ w) (p w) := by
  -- Take the affine coordinates `N.transition i j` of a chart `N.opens i` that contains `φ w₀`.
  obtain ⟨i, hi⟩ : ∃ i : ι, LandsIn (φ w₀) (N.opens i) := N.exists_landsIn (φ w₀)
  have h_near : ∀ᶠ w : T in 𝓝 w₀, LandsIn (φ w) (N.opens i) :=
    (h_germ (hN.isRegularOn_transition i i) hi).left
  have h_coords_Q (j : ι) : Q fun w : T ↦ N.transition i j (CommRingCat.of ℂ) (φ w) :=
    (h_germ (hN.isRegularOn_transition i j) hi).right
  exact ⟨fun w j ↦ N.transition i j _ (φ w), h_coords_Q,
    h_near.mono fun w h_lands ↦ hN.isHomogeneousCoords_transition h_lands⟩

end HasGermAt

end Germs

variable {X Y S : Scheme} {P : Type _} [FinComplexSpace P] {s : X ⟶ S}
  {φ ψ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : P} {V M : Type}
  {A : Over (Spec (CommRingCat.of ℂ))} [FinComplexSpace V] [AddObj A]
  (u : Uniformisation (O := ℂ) A V) [AddCommGroup M] [Module ℂ M] [Module ℂᵐᵒᵖ M]
  [IsCentralScalar ℂ M] {ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M}
  {τ τ' : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X} {v₀ : V}
  {b : Spec (CommRingCat.of ℂ) ⟶ S} {g : V → P}

namespace IsJet

/-! ### Jets -/

lemma landsIn (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U) : LandsIn τ U :=
  (hτ U 0 hU).left

/-- The value of a section `s` at a jet of `φ` is its value at `φ w₀` plus `ℓ` of the
derivative of `s ∘ φ` at `w₀`. -/
lemma ofSection_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) {U : X.Opens} (hU : LandsIn (φ w₀) U)
    (s : Γ(X, U)) :
    PointFn.ofSection s (CommRingCat.of (TrivSqZeroExt ℂ M)) τ =
      inl (PointFn.ofSection s (CommRingCat.of ℂ) (φ w₀)) +
      inr (ℓ (fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀)) :=
  (hτ U s hU).right

/-- A family has at most one jet for a given linear map `ℓ` on differentials. -/
lemma unique (hτ : IsJet (M := M) φ w₀ ℓ τ) (hτ' : IsJet φ w₀ ℓ τ') : τ = τ' := by
  -- Both jets lie in an affine open set around `φ w₀` and give each section the same value.
  obtain ⟨U, hU, mem⟩ := exists_isAffineOpen_landsIn (φ w₀)
  exact point_eq_of_ofSection_eq hU (hτ.landsIn mem) (hτ'.landsIn mem) fun s ↦
    (hτ.ofSection_eq mem s).trans (hτ'.ofSection_eq mem s).symm

/-- The composite of a jet `τ` of `φ` with a morphism `p : X ⟶ Y` is a jet of `w ↦ φ w ≫ p`. -/
lemma comp_hom (hτ : IsJet (M := M) φ w₀ ℓ τ) (p : X ⟶ Y) : IsJet (φ · ≫ p) w₀ ℓ (τ ≫ p) :=
  fun U s ↦ hτ (p ⁻¹ᵁ U) (p.app U s)

/-- Reducing a jet `τ` of `φ` at `w₀` modulo the square-zero part `M` gives the point `φ w₀`. -/
lemma fst_comp (hτ : IsJet (M := M) φ w₀ ℓ τ) : specMap (fstHom ℂ ℂ M).toRingHom ≫ τ = φ w₀ := by
  -- Both points lie in an affine open set `U` and give each section the same value.
  obtain ⟨U, hU, mem⟩ := exists_isAffineOpen_landsIn (φ w₀)
  refine point_eq_of_ofSection_eq hU ((hτ.landsIn mem).comp _) mem fun s ↦ ?_
  simp [isRegularOn_ofSection s _ _ (hτ.landsIn mem), hτ.ofSection_eq mem s]

/-- If all points `φ w` lie over one point `b` of `S`, a jet `τ` of `φ` lies over `b`, seen as a
point with values in `ℂ ⊕ M`. -/
lemma comp_base_eq (hτ : IsJet (M := M) φ w₀ ℓ τ) (h_over : ∀ w : P, φ w ≫ s = b) :
    τ ≫ s = specMap (algebraMap ℂ (TrivSqZeroExt ℂ M)) ≫ b := by
  -- `φ · ≫ s` is the constant family `b`, and its jet is the constant point `b`.
  have h_const_jet : IsJet (φ · ≫ s) w₀ ℓ (specMap (algebraMap ℂ (TrivSqZeroExt ℂ M)) ≫ b) := by
    simp +contextual [h_over, isRegularOn_ofSection _ _, IsJet, LandsIn.comp, algebraMap_eq_inl]
  exact (hτ.comp_hom s).unique h_const_jet

end IsJet

/-- A family holomorphic at `g v₀`, precomposed with a map `g` analytic at `v₀`, is holomorphic
at `v₀`. -/
lemma HolomorphicAt.comp (hφ : HolomorphicAt φ (g v₀)) (hg : AnalyticAt ℂ g v₀) :
    HolomorphicAt (fun v : V ↦ φ (g v)) v₀ :=
  fun _ _ hf hU ↦ ⟨hg.continuousAt (hφ hf hU).left, (hφ hf hU).right.comp hg⟩

/-- Let `φ` be a family of complex points of `X`, parametrised by a finite-dimensional complex space
`P` and holomorphic at `w₀`, and let `ℓ` be a linear map from linear functionals on `P` to a
ℂ-module `M`. Then there is a point `τ` of `X` over the trivial square-zero extension `ℂ ⊕ M` that
is a jet of `φ` at `w₀` for `ℓ`. That is, `τ` lands in every open containing `φ w₀`, and every
regular function `s` there satisfies `s(τ) = s(φ w₀) + ℓ(d(s ∘ φ) at w₀)`. -/
lemma HolomorphicAt.exists_isJet (hφ : HolomorphicAt φ w₀) (ℓ : (P →ₗ[ℂ] ℂ) →ₗ[ℂ] M) :
    ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ M)) ⟶ X, IsJet (M := M) φ w₀ ℓ τ := by
  -- Sending a section `s` near `x = φ w₀` to the value and the derivative of `s ∘ φ` at `w₀` is a
  -- ring map to `ℂ ⊕ M` that is compatible with restriction, so it factors through the stalk at
  -- `x`; the jet is the corresponding point `Spec (ℂ ⊕ M) → Spec 𝒪_x → X`.
  let x : X := φ w₀ (IsLocalRing.closedPoint ℂ)
  have near {U : X.Opens} (hU : x ∈ U) : ∀ᶠ w : P in 𝓝 w₀, LandsIn (φ w) U :=
    (hφ (isRegularOn_ofSection 0) (landsIn_iff_mem.mpr hU)).left
  have diff {U : X.Opens} (hU : x ∈ U) (s : Γ(X, U)) :
      DifferentiableAt ℂ (fun w ↦ PointFn.ofSection s _ (φ w)) w₀ :=
    (hφ (isRegularOn_ofSection s) (landsIn_iff_mem.mpr hU)).right.differentiableAt
  let jet (f : P → ℂ) : TrivSqZeroExt ℂ M := inl (f w₀) + inr (ℓ (fderiv ℂ f w₀))
  have jet_congr {f g : P → ℂ} (h_eq : f =ᶠ[𝓝 w₀] g) : jet f = jet g := by
    simp only [jet, h_eq.eq_of_nhds, h_eq.fderiv_eq]
  let jetHom {U : X.Opens} (hU : x ∈ U) : Γ(X, U) →+* TrivSqZeroExt ℂ M :=
    { toFun s := jet fun w ↦ PointFn.ofSection s _ (φ w)
      map_one' := by
        have h_one_near : (fun w : P ↦ PointFn.ofSection (1 : Γ(X, U)) _ (φ w)) =ᶠ[𝓝 w₀] 1 :=
          (near hU).mono fun w hw ↦ by simp [ofSection_eq hw]
        simp [jet_congr h_one_near, jet]
      map_mul' s t := by simp [jet, diff hU, fderiv_fun_mul, TrivSqZeroExt.ext_iff]
      map_zero' := by simp [jet]
      map_add' s t := by simp [jet, diff hU, fderiv_fun_add, TrivSqZeroExt.ext_iff] }
  let cocone : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ X.presheaf) :=
    { pt := of (TrivSqZeroExt ℂ M)
      ι.app U := ofHom (jetHom U.unop.property)
      ι.naturality _ V _ := hom_ext <| RingHom.ext fun _ ↦
        jet_congr ((near V.unop.property).mono fun _ ↦ ofSection_map _ _) }
  let stalkHom : X.presheaf.stalk x ⟶ of (TrivSqZeroExt ℂ M) := colimit.desc _ cocone
  refine ⟨map stalkHom ≫ X.fromSpecStalk x, fun U s hU ↦ ?_⟩
  have hx : x ∈ U := landsIn_iff_mem.mp hU
  refine ⟨(landsIn_fromSpecStalk hx).comp _, ?_⟩
  calc PointFn.ofSection s _ (map stalkHom ≫ X.fromSpecStalk x)
    _ = stalkHom (X.presheaf.germ U x hx s) := by
      rw [isRegularOn_ofSection s _ _ (landsIn_fromSpecStalk hx), ofSection_fromSpecStalk]
    _ = jet fun w ↦ PointFn.ofSection s _ (φ w) := colimit.ι_desc_apply cocone ..

/-- The chain rule: if `g : V → P` has derivative `g'` at `v₀`, the jet of `φ ∘ g` at `v₀` in the
direction `v : V` is the jet of `φ` at `g v₀` in the direction `g' v`. -/
lemma isJet_comp_iff {τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ X} {v₀ v : V}
    {g' : V →L[ℂ] P} {g : V → P} (hg : HasFDerivAt (𝕜 := ℂ) g g' v₀) (hφ : HolomorphicAt φ (g v₀)) :
    IsJet (fun u : V ↦ φ (g u)) v₀ (LinearMap.applyₗ v) τ ↔
      IsJet φ (g v₀) (LinearMap.applyₗ (g' v)) τ := by
  -- The chain rule for each section `s` near `φ (g v₀)`.
  refine forall₃_congr fun U s hU ↦ ?_
  have chain : fderiv ℂ (fun w ↦ PointFn.ofSection s _ (φ (g w))) v₀ =
      fderiv ℂ (fun w ↦ PointFn.ofSection s _ (φ w)) (g v₀) ∘L g' :=
    ((hφ (isRegularOn_ofSection s) hU).right.differentiableAt.hasFDerivAt.comp v₀ hg).fderiv
  simp [chain]

/-- `φ` is constant to first order in the direction `v` iff the following holds for every open `U`
containing `φ w₀` and every section `s` over `U`: the derivative of `s ∘ φ` at `w₀` vanishes in the
direction `v`. -/
lemma isFirstOrderConst_iff {v : P} :
    IsFirstOrderConst φ w₀ v ↔ ∀ (U : X.Opens) (s : Γ(X, U)), LandsIn (φ w₀) U →
      fderiv ℂ (fun w : P ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) w₀ v = 0 := by
  simp_all [isRegularOn_ofSection _ _, IsJet, LandsIn.comp, algebraMap_eq_inl,
    TrivSqZeroExt.ext_iff]

/-! ### Immersions and tangent vectors of group schemes -/

/-- Let `A` be the fibre of `s : X ⟶ S` at the complex point `c` of `S`, with `p : A ⟶ X` the map
of the fibre square `h_pb`. Then the uniformisation of `A` followed by `p` is still a holomorphic
immersion at every `z : V`. -/
lemma Uniformisation.isHolomorphicImmersionAt_of_isPullback {p : A.left ⟶ X}
    {c : Spec (CommRingCat.of ℂ) ⟶ S} (h_pb : IsPullback p A.hom s c) (z : V) :
    IsHolomorphicImmersionAt (atGeneric u.expMap · ≫ p) z := by
  obtain ⟨h_hol, h_imm⟩ := u.immersive z
  refine ⟨h_hol.comp_hom p, fun v h_still ↦ h_imm v ?_⟩
  -- The jet `τ` of `u.expMap` in the direction `v` and the constant jet have the same images under
  -- both projections of the fibre product, so they agree.
  obtain ⟨τ, hτ⟩ := h_hol.exists_isJet (M := ℂ) (.applyₗ v)
  obtain rfl : τ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap z :=
    h_pb.hom_ext ((hτ.comp_hom p).unique h_still) (by simp [hτ.comp_base_eq])
  exact hτ

/-- The signature condition read on a uniformisation. Let `u` uniformise `A`, a group scheme over
`ℂ` on which `O` acts, by a space `V` of dimension `d`, and let `A` be the fibre at the complex
point `s` of the group scheme `𝒜`, with `p` the map of the fibre square, compatible with the action
of `O` (`h_bc`). Let `a : O` act on `V` by `F a`, compatibly with `u.expMap` (`hF`), and let `z` be
a Lie chart of `𝒜` over `s` (`h_lieChart`): étale coordinates on an open set `U` around the zero
section, in which `a` acts on tangent vectors by the matrix `m a`. Then `HasSignature ρ b c m` (the
`m a` have a common eigenvector with eigenvalues `ρ a` and a unit coordinate, and `m b - ρ c` maps
into its line) holds iff some `Y ≠ 0` in `V` has `F a Y = ρ a • Y` for all `a`, and `F b - ρ c` maps
`V` into the line of `Y`. -/
lemma Uniformisation.hasSignature_iff {O : Type} {d : ℕ} [CommRing O] [ModuleObj O A]
    {F : O → V →L[ℂ] V} (hF : ∀ (a : O) (w : V), u.expMap (F a w) = a • u.expMap w) {𝒜 : Over S}
    [AddObj 𝒜] [ModuleObj O 𝒜] {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens}
    {z : Fin d → Γ(𝒜.left, U)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p) (hd : Module.finrank ℂ V = d) {ρ : O →+* ℂ} {b c : O} :
    HasSignature ρ b c m ↔
      ∃ Y ≠ (0 : V), (∀ a : O, F a Y = ρ a • Y) ∧
        ∃ ξ : V →ₗ[ℂ] ℂ, ∀ w : V, F b w - ρ c • w = ξ w • Y := by
  -- The derivative `D` at `0` of the coordinates `z` along the uniformisation is an isomorphism
  -- `V ≃ ℂ ^ d` that carries `F a` to the matrix `m a`; both sides then say the same.
  -- `τ v` is the tangent vector at `0` in the direction `v`, a point over the dual numbers.
  obtain ⟨h_hol₀, -⟩ := u.immersive 0
  obtain ⟨h_etale, h_chart⟩ := h_lieChart
  have h_jets : ∀ v : V, ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left,
      IsJet (M := ℂ) (atGeneric u.expMap) 0 (.applyₗ v) τ :=
    fun v ↦ h_hol₀.exists_isJet (M := ℂ) (.applyₗ v)
  choose τ₀ jet using h_jets
  have τ₀_over (v : V) : τ₀ v ≫ A.hom = (specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := by
    simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w
  let τ (v : V) : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ A := homMk (τ₀ v) (τ₀_over v)
  have zero_p : (AddMonObj.zero (X := A)).left ≫ p.left = s ≫ (AddMonObj.zero (X := 𝒜)).left := by
    have h_comp_zero := h_bc.pullSection_comp 0
    rw [map_zero] at h_comp_zero
    simpa [Hom.zero_def] using h_comp_zero
  have zero_mem : LandsIn (s ≫ (AddMonObj.zero (X := 𝒜)).left) U := by
    simpa [Hom.zero_def] using (h_chart (map_id _ =≫ s)).left
  have h_infinitesimal (v : V) :
      IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (h_bc.pointEquiv (τ v)) := by
    refine OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    simp [zero_p, Hom.zero_def, ← map_comp_assoc, ← ofHom_comp]
  let D₀ : V →ₗ[ℂ] Fin d → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  -- The coordinates of `τ v` differ from those of `0` by `ε • D₀ v`, by the definition of a jet.
  have dv_eq (v : V) : tangentCoords z (h_bc.pointEquiv (τ v)) = inr ∘ D₀ v := by
    simp [isRegularOn_ofSection _ _, tangentCoords, τ, zero_p, D₀, (jet v).comp_hom _ U,
      IsGroupBaseChange.pointEquiv, zero_mem, funext_iff, Hom.zero_def, algebraMap_eq_inl]
  -- If `D₀ v = 0`, the image of `τ v` in `𝒜` is `0` as `z` is a chart; and `u` is an immersion.
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : tangentCoords z (h_bc.pointEquiv (τ v)) = 0 := by simp [dv_eq, hv]
    have τ_zero : h_bc.pointEquiv (τ v) = 0 :=
      h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_infinitesimal v) h_coords_zero
    have const : τ₀ v ≫ p.left =
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left := by
      refine (congrArg CommaMorphism.left τ_zero).trans ?_
      simp [zero_p, Hom.zero_def]
    have h_jet_p : IsJet (M := ℂ) (atGeneric u.expMap · ≫ p.left) 0 (.applyₗ v) (τ₀ v ≫ p.left) :=
      (jet v).comp_hom p.left
    rwa [const] at h_jet_p
  let D : V ≃ₗ[ℂ] Fin d → ℂ := D₀.linearEquivOfInjective D₀_inj (by simpa using hd)
  -- Both sides are the jet at `0` of `w ↦ u.expMap (F a w) = a • u.expMap w` in the direction `v`.
  have τ_F (a : O) (v : V) : τ (F a v) = a • τ v := by
    have h_jet_F :
        IsJet (M := ℂ) (atGeneric u.expMap) (F a 0) (.applyₗ (F a v)) (τ₀ (F a v)) := by
      simpa using jet (F a v)
    have chain : IsJet (fun w ↦ atGeneric u.expMap (F a w)) 0 (.applyₗ v) (τ₀ (F a v)) :=
      (isJet_comp_iff (F a).hasFDerivAt (u.immersive (F a 0)).1).mpr h_jet_F
    refine OverMorphism.ext (chain.unique ?_)
    simpa [hF, ← comp_left] using (jet v).comp_hom (τ := (τ v).left) (a • 𝟙 A).left
  -- Take the `ε`-part of the equation `tangentCoords z (a • y) = m a *ᵥ tangentCoords z y` of the
  -- chart, for the image `y` of `τ v` in `𝒜`.
  have D_F (a : O) (v : V) : D (F a v) = m a *ᵥ D v := by
    obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_infinitesimal v)
    have hD_apply (w : V) : D w = D₀ w := rfl
    simpa [dv_eq, mulVec_eq_sum, snd_sum, ← map_smul, ← τ_F, funext_iff, hD_apply,
      algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) (h_act a)
  -- Transport vectors along `D` and linear forms along its dual.
  simp [HasSignature, ↓reindex_equiv D.symm, ← D.apply_eq_iff_eq, D_F, ext_iff_mulVec,
    reindex_equiv (D.symm.dualMap ≪≫ₗ (dotProductEquiv ..).symm).symm, vecMulVec_mulVec, funext_iff,
    sub_mulVec, smul_mulVec]

end HolomorphicFamily

end New

/-!
## Linear lifts, lattice indices and counting torsion points

A uniformisation (`New.Uniformisation`) identifies the sections of A with V modulo its period
lattice `lattice`, the kernel of `expMap`.

* `New.Uniformisation.linear_ext`: a continuous ℂ-linear map into V is determined by its composite
  with the uniformising map.
* `New.relIndex_comap_eq_det_mul_conj_det`: for an injective ℂ-linear F preserving a lattice L, the
  index of L in F⁻¹(L) is |det F|².
* `New.Uniformisation.card_torsion`: A(O) has m^(2 dim V) points killed by m ≠ 0.
-/

section TorsionOfTorus

open _root_.Int _root_.Complex _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.LinearMap _root_.ComplexConjugate _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Module

namespace New

variable {O : Type} [CommRing O] [ValuativeArc O]
  {A : Over (AlgebraicGeometry.Spec (CommRingCat.of O))} [AddObj A] {V : Type} {V' : Type*}
  [FinComplexSpace V] [FinComplexSpace V'] (u : Uniformisation (O := O) A V)

/-- Two continuous ℂ-linear maps into the uniformising space are equal if they agree after the
uniformisation `u.expMap`. -/
lemma Uniformisation.linear_ext {F G : V' →L[ℂ] V} (h : ∀ z : V', u.expMap (F z) = u.expMap (G z)) :
    F = G := by
  -- `F - G` is a continuous map from the connected space `V'` to the discrete lattice `u.lattice`,
  -- so it is constant, with value `(F - G) 0 = 0`.
  have h_mem (z : V') : (F - G) z ∈ u.lattice := by simp [h]
  ext z
  have h_const : (⟨(F - G) z, h_mem z⟩ : u.lattice) = ⟨(F - G) 0, h_mem 0⟩ :=
    TotallyDisconnectedSpace.eq_of_continuous _ ((F - G).continuous.subtype_mk h_mem) z 0
  simpa [sub_eq_zero] using h_const

end New

end TorsionOfTorus

/-!
## Theta coordinates under operations on line bundles

Line bundles `New.LineBundle` are given by a cover and a cocycle; a section `w` is a family of
functions on points, one for each chart, and a frame is a section that vanishes nowhere.

* `New.Uniformisation.atGeneric_add`, `New.Uniformisation.atGeneric_add_of_mem`: on complex
  points the uniformising map turns addition into translation and is periodic for its lattice.
* `New.HasThetaCoords.pull`, `New.HasThetaCoords.pow`, `New.HasThetaCoords.pull_translate`,
  `New.HasThetaCoords.mul`: theta coordinates under pull-back, powers, translation and tensor
  product.
* `New.HasThetaCoords.exists_theta_of_isSection`: a section of `N ⊗ M⁻¹` is given by a theta
  function of the quotient type.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.GaloisCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Complex points over countable rings, Zariski generic members and Galois coverings

This file collects tools for passing between points of schemes over a countable ring and complex
points, and for building Galois coverings from complex points: extensions of embeddings of countable
rings into ℂ, an injective character of the algebraic closure of a finite field, Zariski generic
members of holomorphic families, reduced closures of families of complex points, and criteria for
coverings to be étale or smooth.

## Main definitions and results

* `New.exists_ringEquiv_extend`: two embeddings of a countable ring, into `ℂ` and into an
  algebraically closed field of the same cardinality, are matched by an isomorphism of the fields
  (Steinitz's classification, relative to the ring).
* `New.exists_ringHom_complex_extend` lets one view a point over a field of cardinality at most that
  of ℂ as a complex point, compatibly with given embeddings of a countable base ring in the field
  and in ℂ.
* `New.Variety.exists_generic_member`: if `X` is locally of finite type over a countable ring and
  `φ` is a holomorphic family of complex points of `X` on a connected open set `U`, some `φ b`
  specialises, in the Zariski topology, to every `φ c`.
* `New.Variety.ReducedClosure`: the reduced closure in a finite product of schemes over `S` of a
  family of complex points; `New.Variety.ReducedClosure.exists_lift` constructs maps between two
  such closures.
* `New.Variety.isGaloisCovering_of_complex_points`: over a countable domain whose maps to fields of
  characteristic 0 are injective, a surjective map from a proper to a separated scheme, with a
  finite group acting simply transitively on its fibres of complex points, is a Galois covering.
* `New.Variety.IsGaloisCovering.smoothOfRelativeDimension_baseChange`: for a Galois covering
  `W → Z` over a domain `R`, with `W` proper and reduced and `Z` separated and smooth, the base
  change of `W` to a field of characteristic 0 containing `R` is smooth.

Notions from other files:
* `New.Variety.IsGaloisCovering`: Δ is a finite group of automorphisms of W over c : W → Z, c is
  surjective, and Δ acts simply transitively on the fibres of c on points with values in fields of
  characteristic 0.
* `New.LandsIn t U`: the morphism t lands in the open U, that is, the preimage of U is everything.
* `New.HolomorphicAt φ w`: for every function regular on an open set containing φ w, the nearby
  members of the family φ land in that open set and the function pulls back to one analytic at w.
  The parameter space is a finite-dimensional complex normed space (`FinComplexSpace`).
* `New.IsSeparatingFamily ξ`: the scheme is reduced and the complex points ξ z are dense in it.

## Relation to the literature

The isomorphisms of fields come from Steinitz's theorem, and the étaleness criterion is that of
Chase–Harrison–Rosenberg.
-/

noncomputable section

/-! ## Steinitz's theorem relative to a countable ring -/

/-! ## Extension of embeddings of a countable ring into ℂ -/

/-!
## A faithful character of the units of the algebraic closure of a finite field

`New.faithfulChar k` is chosen among the injective multiplicative characters from the algebraic
closure of the finite field `k` to `ℂ`. `New.exists_injective_mulChar` shows that such a character
exists, using Teichmüller lifts to Witt vectors, so the chosen character is injective
(`New.faithfulChar_injective`).
-/

namespace New.Variety

/-!
## Zariski generic members of holomorphic families of complex points

Idea: over a countable base, an affine open of finite type has countably many functions, so Baire's
theorem and the identity theorem give a `b` at which no function vanishes unless it vanishes along
all of `φ` nearby.
-/

section GenericPoint

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.IsLocalRing _root_.GRHReadable.New.PointFn _root_.Algebra _root_.CategoryTheory.Algebra _root_.AlgebraicGeometry.Spec

/-- If `X` is locally of finite type over a countable ring, the ring of sections of `X` over an
affine open `W` is countable. -/
lemma countable_sections {X : Scheme} {R : CommRingCat} (s : X ⟶ Spec R) [Countable R]
    [LocallyOfFiniteType s] {W : X.Opens} (h : IsAffineOpen W) : Countable Γ(X, W) := by
  -- The ring of sections is of finite type over `R`, so a quotient of a polynomial ring in finitely
  -- many variables, whose elements are finitely supported families of coefficients.
  have h_ring : (preimage (h.fromSpec ≫ s)).hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), map_preimage]
    infer_instance
  algebraize [(preimage (h.fromSpec ≫ s)).hom]
  obtain ⟨n, f, hf⟩ := FiniteType.iff_quotient_mvPolynomial''.1 h_ring
  have := (MvPolynomial.basisMonomials (Fin n) R).repr.injective.countable
  exact hf.countable

/-- For countably many analytic functions on a connected open set `N` and an open set `V` meeting
`N`, some point of `N ∩ V` is a zero only of those functions that vanish on all of `N`. -/
lemma exists_mem_forall_ne_zero_of_analyticOnNhd {P : Type} [FinComplexSpace P] {ι : Type*}
    [Countable ι] (g : ι → P → ℂ) {N V : Set P} (hN_open : IsOpen N) (hN_conn : IsPreconnected N)
    (hg : ∀ i : ι, AnalyticOnNhd ℂ (g i) N) (hV : IsOpen V) (h_nonempty : (N ∩ V).Nonempty) :
    ∃ b ∈ N, b ∈ V ∧ ∀ i : ι, ∀ e ∈ N, g i e ≠ 0 → g i b ≠ 0 := by
  -- Each non-vanishing set `Z i` is open, so agrees with its closure on a residual set.
  let Z (i : ι) : Set P := N ∩ g i ⁻¹' {x : ℂ | x ≠ 0}
  have hZ (i : ι) : closure (Z i) =ᶠ[residual P] Z i := closure_residualEq
    ((hg i).continuousOn.isOpen_inter_preimage hN_open isOpen_ne).isLocallyClosed
  -- Baire: there are countably many `i`, so some `b ∈ N ∩ V` is good for all of them.
  have h_dense : Dense {e : P | ∀ i : ι, (e ∈ closure (Z i)) = (e ∈ Z i)} :=
    dense_of_mem_residual (eventually_countable_forall.2 hZ)
  obtain ⟨b, hb_gen, hbN, hbV⟩ := h_dense.exists_mem_open (hN_open.inter hV) h_nonempty
  refine ⟨b, hbN, hbV, fun i e he hne ↦ ?_⟩
  -- By the identity theorem `g i` is non-zero arbitrarily near `b`, hence at `b`.
  have h_freq : ∃ᶠ x in nhds b, g i x ≠ 0 := Filter.not_eventually.1 fun h_zero ↦
    hne ((hg i).eqOn_zero_of_preconnected_of_eventuallyEq_zero hN_conn hbN h_zero he)
  exact ((hb_gen i).mp (hN_open.inter_closure ⟨hbN, h_freq.mem_closure⟩ : b ∈ closure (Z i))).2

/-- Let `X` be locally of finite type over a countable ring and `φ` a family of complex points of
`X`, parametrised by a finite-dimensional complex space and holomorphic on the open set `U`
(`HolomorphicAt`: regular functions pull back to analytic ones). If `c ∈ U` lies in the closure of
an open set `V`, there is `b ∈ V` such that the image point of `φ b` specialises to that of `φ e`
for all `e` near `c`. -/
lemma exists_mem_eventually_specializes {P : Type} [FinComplexSpace P] {U : Set P} {X : Scheme}
    {R : CommRingCat} (s : X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} (hU : IsOpen U) (hφ : ∀ b ∈ U, HolomorphicAt φ b)
    {V : Set P} (hV : IsOpen V) {c : P} (hcV : c ∈ closure V) (hcU : c ∈ U) :
    ∃ b ∈ V, ∀ᶠ e in nhds c, φ b (closedPoint ℂ) ⤳ φ e (closedPoint ℂ) := by
  -- Baire's theorem gives a `b` at which no section over an affine open around `φ c` vanishes,
  -- unless it vanishes identically along `φ` near `c`.
  obtain ⟨W, hW, hcW⟩ := exists_isAffineOpen_landsIn (φ c)
  have : Countable Γ(X, W) := countable_sections s hW
  let val (f : Γ(X, W)) (e : P) : ℂ := PointFn.ofSection f _ (φ e)
  -- A connected open neighbourhood `N ⊆ U` of `c` that `φ` maps into the affine open `W`.
  obtain ⟨N, ⟨hN_open, hcN, hN_conn⟩, hN⟩ : ∃ N : Set P,
      (IsOpen N ∧ c ∈ N ∧ _root_.IsConnected N) ∧ ∀ e ∈ N, e ∈ U ∧ LandsIn (φ e) W :=
    -- holomorphy, applied to any section over `W`, says that `φ e` lands in `W` for `e` near `c`
    (LocallyConnectedSpace.open_connected_basis c).mem_iff.1
      ((hU.eventually_mem hcU).and (hφ c hcU (isRegularOn_ofSection 0) hcW).1)
  have h_an (f : Γ(X, W)) : AnalyticOnNhd ℂ (val f) N := fun e he ↦ by
    obtain ⟨heU, heW⟩ := hN e he
    exact (hφ e heU (isRegularOn_ofSection f) heW).2
  obtain ⟨b, hbN, hbV, h_ne⟩ : ∃ b ∈ N,
      b ∈ V ∧ ∀ f : Γ(X, W), ∀ e ∈ N, val f e ≠ 0 → val f b ≠ 0 :=
    exists_mem_forall_ne_zero_of_analyticOnNhd val hN_open hN_conn.isPreconnected h_an hV
      (mem_closure_iff.1 hcV N hN_open hcN)
  -- Test the specialisation on basic opens of `W`: a point lies in the basic open of `f` exactly
  -- when the value of `f` there is a unit (`landsIn_basicOpen`).
  refine ⟨b, hbV, (hN_open.eventually_mem hcN).mono fun e he ↦
    specializes_iff_forall_open.2 fun O hO heO ↦ ?_⟩
  obtain ⟨-, heW⟩ := hN e he
  obtain ⟨f, hfO, hef⟩ := hW.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨_, heO⟩ (landsIn_iff_mem.1 heW)
  have hfe : val f e ≠ 0 := ((landsIn_basicOpen heW f).1 (landsIn_iff_mem.2 hef)).ne_zero
  have hb_lands : LandsIn (φ b) (X.basicOpen f) :=
    (landsIn_basicOpen (hN b hbN).2 f).2 (h_ne f e he hfe).isUnit
  exact hfO (landsIn_iff_mem.1 hb_lands)

/-- Let `X` be locally of finite type over a countable ring and `φ` a family of complex points of
`X`, parametrised by a finite-dimensional complex space and holomorphic (regular functions pull back
to analytic ones) on a connected open set `U`. There is `b ∈ U` such that the image point of
`φ b` specialises to the image point of `φ c` for every `c ∈ U`. -/
lemma exists_generic_member {P : Type} [FinComplexSpace P] {U : Set P} {X : Scheme}
    {R : CommRingCat} (s : X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} (hU : IsOpen U)
    (h_conn : IsConnected U) (hφ : ∀ b ∈ U, HolomorphicAt φ b) :
    ∃ b ∈ U, ∀ c ∈ U, φ b (closedPoint ℂ) ⤳ φ c (closedPoint ℂ) := by
  -- Locally there is a `b` such that `φ b` specialises to all nearby `φ e`
  -- (`exists_mem_eventually_specializes`). Connectedness spreads this over `U`.
  obtain ⟨c, hc⟩ := h_conn.nonempty
  obtain ⟨b, hb, hbc⟩ := exists_mem_eventually_specializes s hU hφ hU (subset_closure hc) hc
  -- The set of points near which `φ b` specialises to `φ e` is open, and closed in `U`.
  let G : Set P := {x : P | ∀ᶠ e in nhds x, φ b (closedPoint ℂ) ⤳ φ e (closedPoint ℂ)}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have h_all : U ⊆ G := by
    refine h_conn.isPreconnected.subset_of_closure_inter_subset hG ⟨c, hc, hbc⟩ fun x hx ↦ ?_
    obtain ⟨d, hdG, hdx⟩ := exists_mem_eventually_specializes s hU hφ hG hx.1 hx.2
    exact hdx.mono fun e hde ↦ hdG.self_of_nhds.trans hde
  exact ⟨b, hb, fun e he ↦ (h_all he).self_of_nhds⟩

end GenericPoint

/-! ## Reduced closures in products and Galois coverings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaGroup
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lifts of morphisms to sections of line bundles, and theta structures on abelian schemes

A morphism `f : X' → X` and an isomorphism `f^* L ≅ L'` induce a map on global sections
`Φ : H⁰(L) → H⁰(L')`. Over a local ring `R`, these maps let translations of an abelian scheme act on
sections of a line bundle. For a theta structure on `N` indexed by a group `H`, it also gives a
bound on the exponent of `K([N])`, under further hypotheses.

## Main definitions and results

* `New.Variety.IsSectionLift`: `Φ` comes from some isomorphism `f^* L ≅ L'`;
  `New.Variety.IsTranslationLift` is the case of a translation; `New.Variety.coordSection` is the
  `j`-th coordinate section of a linear system.
* `New.Variety.exists_isSectionLift`, `New.Variety.IsSectionLift.picClass_eq`: a lift exists when
  `[L'] = f^* [L]`, and only then.
* `New.Variety.IsTranslationLift.mul`, `New.Variety.IsTranslationLift.pow`,
  `New.Variety.exists_isTranslationLift_iff`: lifts of translations multiply, and the translation by
  `z` lifts to `L`, over a local ring `R`, exactly when the pairing `New.Pic.pairing` of `[L]`
  vanishes on `z` and the identity, that is, when `z` lies in the kernel `K([L])`.
* `New.Variety.IsThetaStructure`: a linear system with coordinates indexed by a group `H`, permuted
  up to a cocycle by lifts of the maps `y ↦ ± y + η s`.
* `New.Variety.IsThetaStructure.pull_eq_of_picClass_eq`: rigidity of theta structures along a
  homomorphism.
* `New.Variety.IsThetaStructure.card_nsmul_eq_zero_of_isTranslationLift`: the order of `H` kills
  every section whose translation lifts to `N`, when `N` is a projective embedding; over a local
  ring these are the sections in `K([N])`.

Notions from other files:
* `New.LineBundle.pull`: the pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover
  p⁻¹U_i and transition functions p*g_ij.
* `New.LineBundle.IsLinearSystem`: L is a linear system, the model being g_ij = s_j / s_i on
  U_i = {s_i ≠ 0} for sections s_i without common zero.
* `New.HasConstFunctions`: for s : X → S, a function regular on all of X takes equal values at two
  ring-valued points with the same image under s.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.UniversalFamily` for sources.
-/

namespace New.Variety

/-!
## Lifts of a morphism to global sections

A line bundle `New.LineBundle` is a cover `U i` with a cocycle `g i j` of functions on ring-valued
points (`New.PointFn`); a section `s` (`IsSection`) has each `s i` regular on `U i` (`IsRegularOn`),
with `s i = g i j * s j` on `U i ∩ U j`; it lies in `H0` if also `s i = 0` off `U i`; an isomorphism
`M ≅ L` is a frame (`New.LineBundle.IsFrame`) of `L.mul M.inv`.
-/

section SectionLifts

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.AddMonObj

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {X : Over (Spec (CommRingCat.of R))} {X' : Over (Spec (CommRingCat.of R'))} {ι κ : Type}
  (L' : LineBundle X'.left κ) (L : LineBundle X.left ι) (f : X'.left ⟶ X.left)
  (Φ : L.H0 R → L'.H0 R') {Y : Over (Spec (CommRingCat.of R))} (F : Y ⟶ X) (h : L.IsLinearSystem)
  {N : LineBundle Y.1 κ} (φ : R →+* R') (hf : f ≫ X.hom = X'.hom ≫ Spec.map (CommRingCat.ofHom φ))
  {M : LineBundle X'.left ι} (e : M = L.pull f)

variable {L' L f Φ}

/-! ### Construction of lifts -/

attribute [local simp] _root_.GRHReadable.New.Variety.H0_smul
/-- Let `L` be a linear system on `X`, `F : Y ⟶ X`, and `s j` sections of `N` indexed like the
coordinates of `L`. Suppose that at each point in `N.opens i` whose image lies in `L.opens a`, (a)
some `s j` is a unit and (b) `s j = s a * F^* (L.transition a j)`. Then there is an `R`-linear lift
`Φ` of `F` that sends the `j`-th coordinate of `L` to `s j`. -/
lemma exists_isSectionLift_coordSection {s : ι → N.H0 R}
    (hs : ∀ (i : κ) (a : ι) (B : CommRingCat) (t : Spec B ⟶ Y.left), LandsIn t (N.opens i) →
      LandsIn (t ≫ F.left) (L.opens a) →
      (∃ j : ι, IsUnit ((s j).val i B t)) ∧
      ∀ j : ι, (s j).val i B t = (s a).val i B t * L.transition a j B (t ≫ F.left)) :
    ∃ Φ : L.H0 R →ₗ[R] N.H0 R,
      IsSectionLift N L F.left Φ ∧ ∀ j : ι, Φ (coordSection h j) = s j := by
  -- the components `(s a).val i` form a frame of `N ⊗ (F^* L)⁻¹`: by `hs` they transform
  -- correctly, and `(s a).val i` divides the unit `(s j).val i`
  have h_frame : (N.mul (L.pull F.left).inv).IsFrame fun (i, a) ↦ (s a).val i := by
    have h_sec (j : ι) : N.IsSection (s j).val := isSection_val (s j)
    simp_all [IsSection, IsRegularOn, IsFrame]
    grind
  obtain ⟨Φ, hΦ_frame, hΦ_eq⟩ := exists_isPullbackVia F (fun (i, a) ↦ (s a).val i) h_frame
  refine ⟨Φ, ⟨fun (i, a) ↦ (s a).val i, hΦ_frame, hΦ_eq⟩, fun j ↦ H0_ext fun {i} h₁ h₂ ↦
    h₁.ext_of_dominant (𝟙 _) h₂ (L.pull F.left) ?_⟩
  -- remove the identity and read the charts of `L.pull F.left` on `L`; then compare with `hs`
  simp
  intro a B t ht hta
  rw [hΦ_eq (coordSection h j) i a B t ht hta, coordSection_val, ((hs i a B t ht hta).2 j).symm]

/-! ### Composition, uniqueness and injectivity -/

end SectionLifts

/-!
## Lifts of translations and theta structures

Rigidity and the bound on `K([N])` reduce to `New.Variety.IsThetaStructure.pull_eq_of_intertwines`.
-/

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.SerreTheorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings

A line bundle (`New.LineBundle`) is an open cover `U i` with a cocycle `g i j`, and `L.picClass` is
its class in the additively written Picard group. `New.LineBundle.IsLinearSystem` says that the
transition functions behave like the affine coordinates `s j / s i` of a map to a projective space.
The file shows that the absolute `l ^ f`-Frobenius multiplies the class of a linear system by
`l ^ f`.

## Main definitions and results

* `New.Variety.absFrobenius f X`: the absolute `l ^ f`-Frobenius of a scheme `X` over a field of
  characteristic `l`. It acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`
  (`New.Variety.comp_absFrobenius`), commutes with all morphisms and fixes the underlying space.
* `New.Variety.eventually_span_coordSection`: let `N` be a projective embedding of an integral
  scheme over a field and `p` a base change to a noetherian ring. For large `m` the monomials of
  degree `m` in the coordinates span the sections of `(p^* N) ^ m`.
* The instance `New.isProper_pi`: the product in `Over S` of a finite family of proper schemes over
  `S` is proper over `S`.
* `New.Variety.HasProjEmbedding.of_isClosedImmersion_pi`: if finitely many `S`-schemes have
  projective embeddings over `S`, so does every closed subscheme of their fibre product.

Notions from other files:
* `New.LineBundle.pull`, `New.LineBundle.pow`: the pull-back of a line bundle along a morphism, and
  its `m`-th tensor power, whose charts are indexed by `m`-tuples of indices.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper scheme whose affine coordinates
  `g i j` separate the ring-valued points of each chart `U i` over the base.
* `New.Variety.coordSection`: the `j`-th coordinate `s j` of a linear system as a global section.
* `New.ThetaTori.formSpan R x m`: the values at a family `x` of the forms of degree `m` over `R`.

## Relation to the literature

Known result: a case of the surjectivity half of Serre's theorem on sections of powers of a
projective embedding.
-/

universe u v

namespace New.Variety

/-! ## The absolute Frobenius and classes of linear systems -/

/-! ## Saturation and Serre's theorem on sections of powers -/

section SerreSaturation

open _root_.MvPolynomial _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.Submodule _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.LineBundle _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.CategoryTheory.Limits.pullback

/-- Multiplying the value at `x` of a form of degree `m` by a member of the family `x` gives the
value of a form of degree `m + 1`. -/
lemma mul_mem_formSpan_succ {k F : Type*} {ι : Type} [CommRing k] [CommRing F] [Algebra k F]
    {x : ι → F} (j : ι) {m : ℕ} {f : F} (hf : f ∈ formSpan k x m) :
    f * x j ∈ formSpan k x (m + 1) :=
  mul_mem_mul hf (subset_span ⟨j, rfl⟩)

/-- Cancellation: let `k` be a noetherian ring, `F` a commutative `k`-algebra and `x` a finite
family in `F` with `x r = 1`. For all large `D`: if every `f * x j` is the value at `x` of a form of
degree `D + 1`, then `f` is the value at `x` of a form of degree `D`. -/
lemma eventually_mem_formSpan_of_mul {k F : Type*} {ι : Type} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ j : ι, f * x j ∈ formSpan k x (D + 1)) → f ∈ formSpan k x D := by
  -- Idea: the ideals `I c` of the polynomial ring defined below increase with `c`, hence stabilise
  -- at some `c`. For `D ≥ c`, `f = f * x r` is the value of a homogeneous `p ∈ I (D + 1) = I c`.
  let T : ℕ → Submodule k F := formSpan k x
  -- The `n`-th coefficient of `φ p = p(X · x)` is the value at `x` of the degree `n` part of `p`.
  let φ : MvPolynomial ι k →ₐ[k] Polynomial F := aeval fun i ↦ Polynomial.X * .C (x i)
  have φ_mul_X (p : MvPolynomial ι k) (j : ι) : φ (p * X j) = φ p * Polynomial.X * .C (x j) := by
    simp [φ, mul_assoc]
  -- `p ∈ I c`: for each `n`, this value `g` has all `g * x i` in `T n`, and `g` itself lies in
  -- `T (n - 1)` if `c < n`.
  let I (c : ℕ) : Ideal (MvPolynomial ι k) :=
    { carrier := {p | ∀ n : ℕ,
        (∀ i : ι, (φ p).coeff n * x i ∈ T n) ∧ (c < n → (φ p).coeff n ∈ T (n - 1))}
      add_mem' := by simp_all [add_mul, add_mem]
      zero_mem' := by simp
      smul_mem' q p hp := by
        induction q using MvPolynomial.induction_on with
        | C a => simp_all [smul_mem, p.C_mul']
        | add q q' hq hq' => simp_all [add_mul, add_mem]
        | mul_X q j hq =>
          -- Multiplying by a variable shifts the coefficients: the new one in degree `n + 1` is
          -- the old one in degree `n` times `x j`.
          intro n
          rw [smul_eq_mul, mul_right_comm, φ_mul_X, Polynomial.coeff_mul_C]
          rcases n with _ | n
          · simp
          · rw [Polynomial.coeff_mul_X]
            exact ⟨fun i ↦ mul_mem_formSpan_succ i ((hq n).1 j), fun _ ↦ (hq n).1 j⟩ }
  have I_mono : Monotone I := fun c c' hcc' p hp n ↦
    ⟨(hp n).1, fun hn ↦ (hp n).2 (hcc'.trans_lt hn)⟩
  obtain ⟨c, hc : ∀ m, c ≤ m → I c = I m⟩ := WellFoundedGT.monotone_chain_condition ⟨I, I_mono⟩
  filter_upwards [eventually_ge_atTop c] with D hD f hf
  obtain ⟨p, hp_homog, hp_val⟩ : ∃ p : MvPolynomial ι k, p.IsHomogeneous (D + 1) ∧ p.aeval x = f :=
    (map_homogeneousSubmodule_eq_formSpan k x (D + 1)).ge (by simpa [hr] using hf r)
  have hp : φ p = .X ^ (D + 1) * algebraMap F (Polynomial F) f := by
    rw [← hp_val, ← p.aeval_algebraMap_apply (Polynomial F)]
    exact eval₂_mul_of_isHomogeneous hp_homog ..
  have hp_mem : p ∈ I (D + 1) := fun n ↦ by
    obtain rfl | hn := eq_or_ne n (D + 1) <;> simp [*, T]
  rw [← hc (D + 1) (by lia)] at hp_mem
  simpa [hp] using (hp_mem (D + 1)).2 (by lia)

/-- Saturation: let `k` be a noetherian ring, `F` a commutative `k`-algebra and `x` a finite family
in `F` with `x r = 1`. For all large `D`: if for each `i` some `f * x i ^ N` is the value at
`x` of a form of degree `D + N`, then `f` is the value at `x` of a form of degree `D`. -/
lemma eventually_mem_formSpan_of_mul_pow {k F : Type*} {ι : Type} [CommRing k]
    [IsNoetherianRing k] [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ i : ι, ∃ N : ℕ, f * x i ^ N ∈ formSpan k x (D + N)) → f ∈ formSpan k x D := by
  classical
  -- Induction on the exponents `N i` reduces to the case where all of them are `1`.
  obtain ⟨c, cancel⟩ : ∃ c : ℕ, ∀ D ≥ c, ∀ f : F,
      (∀ j : ι, f * x j ∈ formSpan k x (D + 1)) → f ∈ formSpan k x D :=
    eventually_atTop.1 (eventually_mem_formSpan_of_mul x hr)
  refine eventually_atTop.2 ⟨c, fun D hD f hf ↦ ?_⟩
  -- Choose exponents `N i` with `f * x i ^ N i` a form.
  choose N hN using hf
  induction N using WellFoundedLT.induction generalizing D f with | ind N ih
  refine cancel D hD f fun j ↦ ?_
  rcases h_exp : N j with _ | n
  · simpa [h_exp] using mul_mem_formSpan_succ j (hN j)
  · -- Apply the induction hypothesis to `f * x j`, with `N j` lowered by one.
    refine ih (Function.update N j n) (update_lt_self_iff.2 (by lia)) (D + 1) (by lia) (f * x j)
      fun i ↦ ?_
    obtain rfl | hij := eq_or_ne i j
    · rw [Function.update_self, mul_assoc, ← pow_succ', add_right_comm, add_assoc, ← h_exp]
      exact hN i
    · rw [Function.update_of_ne hij, mul_right_comm, add_right_comm]
      exact mul_mem_formSpan_succ j (hN i)

/-- The transition functions of the `m`-th power of `L` are products of `m` transition functions
of `L`. -/
lemma pow_transition_apply {X : Scheme} {ι : Type} (L : LineBundle X ι) {m : ℕ} (c d : Fin m → ι)
    {B : CommRingCat} (ξ : Spec B ⟶ X) :
    (L.pow m).transition c d B ξ = ∏ a : Fin m, L.transition (c a) (d a) B ξ := by
  simp [LineBundle.pow]

/-- Let `L` be a projective embedding (finitely many coordinates) of a scheme `X` over a ring `k`,
let `t` be a section of `L ^ m`, given as a value `t c` at `B`-valued points in each chart `c` (an
`m`-tuple of indices), regular and compatible with the transition functions (`IsSection`), and let
`ξ` be a `B`-valued point over `k` in the charts `i` and `j`, with affine coordinates
`x l = L.transition i l (ξ)`. Then for some `N`, the value of `t` at `ξ` in the chart `i` times
`x j ^ N` is the value at `x` of a form of degree `m + N`. -/
lemma exists_mul_pow_mem_formSpan_of_isSection {k ι : Type} [CommRing k] [Finite ι]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} (hL : L.IsProjEmbedding X.hom)
    {m : ℕ} {t : (Fin m → ι) → PointFn X.left} (ht : (L.pow m).IsSection t)
    {B : CommRingCat} [Algebra k B] {ξ : Spec B ⟶ X.left}
    (h_alg : algebraMap k B = (Spec.preimage (ξ ≫ X.hom)).hom) {i j : ι}
    (hi : LandsIn ξ (L.opens i)) (hj : LandsIn ξ (L.opens j)) :
    ∃ N : ℕ, t (fun _ ↦ i) B ξ * L.transition i j B ξ ^ N ∈
      formSpan k (fun l : ι ↦ L.transition i l B ξ) (m + N) := by
  obtain ⟨t_reg, t_glue⟩ := ht
  let x : ι → B := fun l ↦ L.transition i l B ξ
  let y : ι → B := fun l ↦ L.transition j l B ξ
  -- The chart `j` is affine and its sections are the polynomials `ψ P` in the coordinates
  -- `transition j l`, whose values at `ξ` are the `y l`.
  obtain ⟨-, ψ, ψ_surj, -, ψ_ev⟩ := hL.exists_affine_chart j
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial ι k, ∀ (C : CommRingCat) (u : Spec C ⟶ X.left),
      LandsIn u (L.opens j) → PointFn.ofSection (ψ P) C u = t (fun _ ↦ j) C u :=
    ψ_surj.exists.1 ((t_reg fun _ ↦ j).mono le_iInf_const).exists_ofSection
  -- The value of `t` in the chart `i` is `x j ^ m` times its value in the chart `j`.
  have ht_i : t (fun _ ↦ i) B ξ = x j ^ m * aeval y P := by
    rw [t_glue _ (fun _ ↦ j) B ξ ((landsIn_iInf ξ).2 fun _ ↦ hi) ((landsIn_iInf ξ).2 fun _ ↦ hj),
      ← hP B ξ hj, ψ_ev hj P, aeval_def, h_alg, pow_transition_apply, Fin.prod_const, coe_eval₂Hom]
  -- The `l`-th coordinate is a section: compare its values in the charts `i` and `j`.
  have h_cocycle : x = fun l ↦ x j * y l :=
    funext fun l ↦ (hL.isLinearSystem.isSection l).right i j B ξ hi hj
  -- Homogenise `P` to a form `Q` of degree `D = m + deg P`; then `Q(x) = x j ^ D * P(y)`.
  obtain ⟨Q, hQ, hQP⟩ :=
    exists_homogenization (N := m + P.totalDegree) (isHomogeneous_X k j) P le_add_self
  have hQ_val : aeval x Q = t (fun _ ↦ i) B ξ * x j ^ P.totalDegree :=
    calc aeval x Q = aeval (fun l ↦ x j * y l) Q := by rw [← h_cocycle]
      _ = x j ^ (m + P.totalDegree) * aeval y Q := eval₂_mul_of_isHomogeneous hQ _ (x j) y
      _ = t (fun _ ↦ i) B ξ * x j ^ P.totalDegree := by
        rw [hQP (aeval y) (by simp [y, transition_self _ _ _ _ hj]), ht_i, pow_add, mul_right_comm]
  exact ⟨P.totalDegree, (map_homogeneousSubmodule_eq_formSpan k x _).le ⟨Q, hQ, hQ_val⟩⟩

/-- Let `ξ` be a quasi-compact scheme-theoretically dominant ring-valued point of `X` in the chart
`i` of a line bundle `L`. A global section of `L` whose value at `ξ` in this chart is zero is
zero. -/
lemma eq_zero_of_apply_eq_zero_of_dominant {k ι : Type} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} {B : CommRingCat}
    (ξ : Spec B ⟶ X.left) [IsSchemeTheoreticallyDominant ξ] [QuasiCompact ξ] {i : ι}
    (hi : LandsIn ξ (L.opens i)) (s : L.H0 k) (hs : (s : ι → PointFn X.left) i B ξ = 0) :
    s = 0 := by
  obtain ⟨s, ⟨s_reg, s_glue⟩, _⟩ := s
  refine H0_ext fun {c} h_reg h_zero ↦
    h_reg.ext_of_dominant_of_isOpenCover ξ h_zero isOpenCover_top fun _ C u hu _ ↦ ?_
  -- Over `ξ` the section vanishes in the chart `i`, hence in every chart.
  obtain ⟨χ, rfl⟩ := map_surjective u
  change s c C (Spec.map χ ≫ ξ) = 0
  rw [s_glue c i C _ hu (hi.comp _), s_reg _ χ ξ hi, show s i B ξ = 0 from hs, map_zero, mul_zero]

/-- A case of Serre's theorem, surjectivity half. Let `N` be a projective embedding (finitely many
coordinates) of an integral scheme `A` over a field `F`, and `p : A' ⟶ A` the base change along
`b : Spec k ⟶ Spec F`, with `k` noetherian. For all large `m`, the global sections of `(p^* N) ^ m`
are spanned over `k` by its coordinates `coordSection h`, where `h` is any proof that it is a linear
system. These coordinates are indexed by `m`-tuples of indices, each giving a monomial of degree `m`
in the coordinates of `p^* N`. -/
lemma eventually_span_coordSection {k F ι : Type} [CommRing k] [IsNoetherianRing k] [Finite ι]
    [Field F] {A : Over (Spec (CommRingCat.of F))} [IsIntegral A.left] {N : LineBundle A.left ι}
    (A' : Over (Spec (CommRingCat.of k))) (hN : N.IsProjEmbedding A.hom) {p : A'.left ⟶ A.left}
    {b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)} (h_pb : IsPullback p A'.hom A.hom b) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ((N.pull p).pow m).IsLinearSystem,
      span k (range (coordSection h)) = ⊤ := by
  -- Let `ξ : Spec B ⟶ A'` be the base change of the generic point `ζ` of `A`, in the chart `i`.
  -- Evaluation at `ξ` embeds `H⁰` in `B`, and the values of the coordinates span the forms of
  -- degree `m` in the `x j = transition i j (ξ)`. A section times a power of any `x j` is a form,
  -- so by `eventually_mem_formSpan_of_mul_pow` the section itself is one.
  let η : A.left := genericPoint A.left
  let ζ : Spec (A.left.residueField η) ⟶ A.left := A.left.fromSpecResidueField η
  have : IsDominant ζ :=
    ⟨by simp [DenseRange, ζ, η, dense_iff_closure_eq, range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  have : IsAffineHom p := of_isPullback h_pb.flip inferInstance
  have : Flat p := of_isPullback h_pb.flip inferInstance
  obtain ⟨B, φ, ξ, hξ : IsPullback ξ (Spec.map φ) p ζ⟩ := exists_isPullback_SpecMap p ζ
  -- `ξ` is scheme-theoretically dominant by flat base change.
  have : IsSchemeTheoreticallyDominant ξ := by
    rw [← hξ.isoPullback_hom_fst]
    infer_instance
  have : QuasiCompact ξ := of_isPullback hξ.flip inferInstance
  obtain ⟨i, hζi⟩ := N.exists_landsIn ζ
  have hi : LandsIn ξ ((N.pull p).opens i) := by
    change LandsIn (ξ ≫ p) (N.opens i)
    simpa only [hξ.w] using hζi.comp _
  let : Algebra k B := (Spec.preimage (ξ ≫ A'.hom)).hom.toAlgebra
  -- `x` gives the affine coordinates of `ξ` in the chart `i`.
  let x (j : ι) : B := (N.pull p).transition i j B ξ
  have hx (j : ι) : x j = φ (N.transition i j _ ζ) := (congrArg (N.transition i j B) hξ.w).trans
    (hN.isLinearSystem.isRegularOn_transition i j φ ζ hζi)
  have hN' : (N.pull p).IsProjEmbedding A'.hom := hN.of_isPullback h_pb
  filter_upwards [eventually_mem_formSpan_of_mul_pow (k := k) x (transition_self _ _ _ _ hi)] with
    m h_sat h
  -- `ev` is evaluation at `ξ` in the chart `i`.
  let ev : ((N.pull p).pow m).H0 k →ₗ[k] B :=
    { toFun s := (s : (Fin m → ι) → PointFn A'.left) (fun _ ↦ i) B ξ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- Since `ξ` is scheme-theoretically dominant, a section vanishing at `ξ` is zero.
  have ev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).2
    (eq_zero_of_apply_eq_zero_of_dominant ξ ((landsIn_iInf ξ).2 fun _ ↦ hi))
  -- The coordinate indexed by an `m`-tuple evaluates to the corresponding monomial in `x`.
  have h_forms : formSpan k x m ≤ span k (ev '' range (coordSection h)) := by
    refine (span_pow ..).le.trans (span_mono fun y hy ↦ ?_)
    obtain ⟨g, hg, rfl⟩ := mem_pow_iff_prod.1 hy
    choose c hc using hg
    have h_monomial : ev (coordSection h c) = ∏ a : Fin m, x (c a) := pow_transition_apply _ _ c ξ
    exact ⟨coordSection h c, mem_range_self c, by simp [h_monomial, hc]⟩
  refine eq_top_iff'.2 fun ⟨t, ht, _⟩ ↦ ?_
  suffices h_form : t (fun _ ↦ i) B ξ ∈ formSpan k x m from
    (apply_mem_span_image_iff_mem_span ev_inj).1 (h_forms h_form)
  -- By saturation it is enough that for each `j` some `t(ξ) * x j ^ N` is a form.
  refine h_sat _ fun j ↦ ?_
  by_cases h_zero : N.transition i j _ ζ = 0
  · -- At such `j` we have `x j = 0`.
    exact ⟨1, by simp [hx, h_zero]⟩
  -- Otherwise `x j` is a unit, so `ξ` lies in the chart `j` as well.
  have hx_unit : IsUnit (x j) := by simpa only [hx] using (Ne.isUnit h_zero).map φ.hom
  have hj : LandsIn ξ ((N.pull p).opens j) :=
    ((hN'.isLinearSystem.isHomogeneousCoords_transition hi).landsIn_iff_isUnit j).mpr hx_unit
  exact exists_mul_pow_mem_formSpan_of_isSection hN' ht rfl hi hj

end SerreSaturation

end New.Variety

/-! ## Finite products of proper schemes -/

/-!
## Projective embeddings of composites and products

The property `New.Variety.HasProjEmbedding` (proper, with a finite linear system that separates
points over the base) passes to composites.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.SmoothnessCriterion
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Smoothness near an arc from an immersive generic family and a bound on the tangent space

A criterion for smoothness of a scheme `X` over a normal domain `R` near an arc `Spec V ⟶ X`, where
`V` is a valuation subring of `ℂ`.

* `New.Variety.exists_landsIn_smoothOfRelativeDimension`: the criterion.

Idea: by the tangent bound, `d` functions map `X` to affine `d`-space over `R`, unramified at the
closed point of the arc. The holomorphic family makes this map dominant, so it is étale there.

Notions from other files:
* `New.LandsIn`: The morphism t: Y → X lands in the open U, that is, t⁻¹U is all of Y.
* `New.IsHolomorphicImmersionAt`: A family of complex points is holomorphic at a parameter and
  constant to first order only in the direction 0.
* `New.specMap`: The morphism of spectra given by a ring homomorphism.
* `New.Variety.sqZeroReduction`: The morphism from Spec R to Spec (R ⊕ M) given by the projection
  of the trivial square-zero extension.
* `New.PointFn.ofSection`: The function on ring-valued points given by a section s over U: its value
  at t is t*s if t lands in U, and 0 otherwise.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Spec _root_.GRHReadable.Set _root_.Set _root_.IsLocalRing _root_.CommRingCat _root_.TrivSqZeroExt _root_.Algebra _root_.CategoryTheory.Algebra _root_.Module _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.MvPolynomial _root_.KaehlerDifferential _root_.CommRingCat.KaehlerDifferential _root_.IsLocalization.Away _root_.Localization _root_.CategoryTheory.Localization _root_.LinearMap _root_.RingHom _root_.Algebra.RingHom _root_.Cardinal _root_.GRHReadable.New.PointFn _root_.AlgebraicGeometry.HasRingHomProperty _root_.Algebra.IsStandardSmoothOfRelativeDimension _root_.RingHom.IsStandardSmoothOfRelativeDimension

/-- Let `Q` be a polynomial over a ring embedded in `ℂ` by `u`, and `Z` a map that is strictly
differentiable with surjective derivative at `b`. If `Q(Z w) = 0` for `w` near `b`, then
`Q = 0`. -/
lemma New.Variety.eq_zero_of_eventually_eval_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    {Z : (Fin d → ℂ) → Fin d → ℂ} {Z' : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} {b : Fin d → ℂ} {u : R →+* ℂ}
    (hu : Function.Injective u) (hZ : HasStrictFDerivAt Z Z' b) (hZ' : Z'.range = ⊤)
    {Q : MvPolynomial (Fin d) R}
    (hQ : ∀ᶠ w : Fin d → ℂ in nhds b, MvPolynomial.eval (Z w) (Q.map u) = 0) : Q = 0 := by
  have poly_zero : ∀ y : Fin d → ℂ, MvPolynomial.eval y (Q.map u) = 0 :=
    eq_zero_of_submersion (.eval_mvPolynomial _) hZ hZ' hQ
  exact MvPolynomial.map_injective _ hu (MvPolynomial.funext (by simpa using poly_zero))

/-- If a section over `U` vanishes at a complex point `x` in `U`, it vanishes at every complex
point in `U` to which `x` specialises. -/
lemma New.Variety.ofSection_eq_zero_of_specializes {X : Scheme} {U : X.Opens} {q : Γ(X, U)}
    {x y : Spec (of ℂ) ⟶ X} (hx : LandsIn x U) (hy : LandsIn y U)
    (hxy : x (closedPoint ℂ) ⤳ y (closedPoint ℂ))
    (hq : PointFn.ofSection q (of ℂ) x = 0) : PointFn.ofSection q (of ℂ) y = 0 := by
  have generise : LandsIn y (X.basicOpen q) → LandsIn x (X.basicOpen q) := by
    simpa [landsIn_iff_mem] using hxy.mem_open (X.basicOpen q).2
  simpa [landsIn_basicOpen, hx, hy, hq] using generise
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.SUnitsAndClassNumber
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Principal ideal powers, S-units and a class number bound

For every ideal `I` of a ring of integers of a number field some power `I ^ n` with `n ≠ 0` is
principal. For ideals of norm greater than 1 the generators can be chosen large at every complex
embedding.

## Main definitions and results

* `New.ThetaTori.exists_pow_eq_span_inv_lt`: for an ideal of norm greater than 1, some power is
  principal with a non-unit generator of arbitrarily large absolute value at every complex
  embedding.
* `New.SUnit.dirichlet_unit_theorem`: for a finite set `S` of finite places of a number field `K`,
  the `S`-units are finitely generated of rank `#S + #(infinite places) - 1`. This follows from
  Mathlib's unit theorem and the finiteness of the class number, in the form
  `New.exists_valuation_eq_exp_mul`. Valuations are multiplicative, with values in `ℤᵐ⁰`, and a
  uniformiser has valuation `exp (-1)`.
* `New.eq_zero_of_forall_norm_lt_one`: an algebraic integer of absolute value below `1` at every
  infinite place is `0`. Here `Φ v`, from an instance of `New.PlaceEmbedding`, is a chosen complex
  embedding that induces the infinite place `v`.
* `New.classNumber_le`: a number field of degree `n` and discriminant `d` has class number at most
  `(2 ^ n * |d|) ^ (n + 1)`.

Minkowski's bound is at most `2 ^ n * |d|` (`New.minkowski_bound_le_two_pow_mul_discr`), so each
class has an integral ideal of norm `k ≤ 2 ^ n * |d|` as a member. Such an ideal is generated by
`k` and one more element, and the proof counts the possible pairs.

* `New.conj_mem_quadInt`: for a prime `d ≡ 7` mod `8`, the ring `New.quadInt d`, the image of the
  ring of integers of ℚ(√−d) in ℂ, is stable under complex conjugation.

## Relation to the literature

Dirichlet's `S`-unit theorem is deduced from the unit theorem in Mathlib, and the class number bound
is a crude explicit form of the finiteness of the class number, deduced from Minkowski's bound in
Mathlib.
-/

/-! ## Principal powers of ideals of a ring of integers -/

/-! ## Generators of ideal powers large at every complex embedding -/

open _root_.NumberField _root_.NumberField.mixedEmbedding _root_.NumberField.mixedEmbedding.fundamentalCone _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Algebra _root_.Ideal.Algebra in

/-- If `I` is an ideal of norm greater than 1 in the ring of integers of a number field `K` and
`r > 0`, some power of `I` is generated by a non-unit `a` with `‖σ a‖⁻¹ < r` for every complex
embedding `σ` of `K`. -/
lemma New.ThetaTori.exists_pow_eq_span_inv_lt {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {r : ℝ} (hI : 1 < absNorm I) (hr : 0 < r) :
    ∃ a : 𝓞 K, (∃ k : ℕ, I ^ k = span {a}) ∧ ¬IsUnit a ∧ ∀ σ : K →+* ℂ, ‖σ a‖⁻¹ < r := by
  classical
  -- The points of norm at most `1` in the fundamental cone are bounded by some `C`. Take a
  -- generator `a` of a power of `I` with norm above `(C / r) ^ [K : ℚ]`, move `a⁻¹` into the cone
  -- by a unit `u` and scale it by `C / r`: the result has norm at most `1`.
  obtain ⟨C, hC_pos, hC⟩ :
      ∃ C > (0 : ℝ), ∀ x ∈ normLeOne K, ∀ v : InfinitePlace K, normAtPlace v x < C := by
    simpa only [norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff, Finset.mem_univ, true_imp_iff]
      using (isBounded_normLeOne K).exists_pos_norm_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ⌈|C / r| ^ Module.finrank ℚ K⌉₊ hI
  obtain ⟨k, hk, a, ha⟩ := exists_ideal_pow_eq_span_singleton (I ^ m)
  have h_big : ⌈|C / r| ^ Module.finrank ℚ K⌉₊ < absNorm (span {a}) := by
    grw [hm, ← ha, map_pow, map_pow, ← Nat.le_self_pow hk]
  have ha_ne : a ≠ 0 := fun ha_zero ↦ by simp [ha_zero] at h_big
  obtain ⟨u, hu⟩ := exists_unit_smul_mem (x := mixedEmbedding K (a : K)⁻¹) (by simpa)
  have h_norm : mixedEmbedding.norm ((C / r) • u • mixedEmbedding K (a : K)⁻¹) ≤ 1 := calc
    _ = |C / r| ^ Module.finrank ℚ K / absNorm (span {a}) := by
      simp [div_eq_mul_inv, ← coe_norm_int a, Algebra.norm_inv, mixedEmbedding.norm_smul]
    _ ≤ 1 := div_le_one_of_le₀ (Nat.ceil_le.1 h_big.le) (by positivity)
  refine ⟨↑u⁻¹ * a, ⟨m * k, ?_⟩, fun h_unit ↦ h_big.not_ge ?_, fun σ ↦ ?_⟩
  · rw [pow_mul, ha, span_singleton_mul_left_unit u⁻¹.isUnit]
  · -- a unit has norm `1`, while the ceiling is positive
    rw [span_singleton_eq_top.2 (IsUnit.mul_iff.mp h_unit).2, absNorm_top, Nat.one_le_ceil_iff]
    positivity
  · have h_lt : normAtPlace (.mk σ) ((C / r) • u • mixedEmbedding K (a : K)⁻¹) < C :=
      hC _ ⟨smul_mem_of_mem hu (div_pos hC_pos hr).ne', h_norm⟩ _
    -- this reads `C / r * ‖σ (u * a⁻¹)‖ < C`, and `u * a⁻¹` is the inverse of `u⁻¹ * a`
    simpa [normAtPlace_smul, hC_pos, hr, ha_ne, abs_of_pos, mul_comm, field] using h_lt

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

/-! ## Dirichlet's S-unit theorem -/

/-! ## Nonzero algebraic integers are large at some infinite place -/

/-! ## A crude upper bound for the class number -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ArcExtension
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniformisations over an arc: theta coordinates, Weil pairing and extension of maps

Let `A` be an abelian scheme over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction
field `ℂ`). Let `u : V / Λ ≅ A(O)` be a uniformisation (`New.Uniformisation`) with `Λ = u.lattice`,
and let `L` be a linear system whose coordinates are theta functions (`New.HasThetaCoords`).
Sections of `L` are read as functions on `V`. Lifts of translations then act by twisted
translations, and their commutators are given by the Weil pairing. With these tools, an additive map
`s' : V → A'(O)` that kills `Λ` and has theta coordinates is shown to come from a morphism `A ⟶ A'`
over `O`, not only over `ℂ`.

## Main definitions and results

* `New.Variety.isSeparatingFamily_atGeneric_of_surjective`: the complex points `New.atGeneric` of
  the sections are dense in `A`.
* `New.Variety.thetaEval`, `New.Variety.exists_theta_evaluation`: `H⁰(L)` embeds in the
  functions on `V`, and lifts of translations (`New.Variety.IsTranslationLift`) act by multiples
  of the twisted translations `New.RealComplexForm.thetaShift`.
* `New.Variety.lift_commutator_iff_weil_pairing`: the commutator of two lifts is given by the
  Riemann phase `New.RealComplexForm.riemannPhase`.
* `New.Variety.exists_sections_of_translation_stable`: one scalar puts a finite family of theta
  functions in a stable `O`-module. No orbit of the dual lattice consists only of common zeros.
* `New.Variety.exists_section_of_hasThetaCoords`: a section of `π : A' ⟶ A` through the points
  `s' z`.
* `New.Variety.exists_hom_of_hasThetaCoords`: a homomorphism `A ⟶ A'`, obtained from its graph in
  `A × A'`.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.H0`: The R-module of global sections of L, for a scheme X over R; a section `r`
  has a component `r.val i` (a `New.PointFn`) in each chart `i`.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Variety.IsTranslationLift`: The R-linear endomorphism Φ of H⁰(L) is pull-back along the
  translation t_z by the section z followed by some isomorphism t_z^*L ≅ L.

## Relation to the literature

Known result: Homomorphisms and line bundles of abelian schemes extend from the generic fibre. Here
only maps of complex tori that multiply a theta polarisation by an integer are treated, where the
kernel of the polarisation is killed by a unit of the ring, over any valuation ring of the complex
numbers (not noetherian, any rank). The map and the identity of line bundle classes extend together,
and points extend by properness. Source: S. Bosch, W. Lütkebohmert, M. Raynaud, Néron Models (1990),
1.2/8 and 4.4/1; G. Faltings, C.-L. Chai, Degeneration of Abelian Varieties (1990), I.2.7; L.
Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), II.3.5.

See also `Lib.Shimura.IntegralModel.UniversalFamily` and `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

namespace New.Variety

section SectionComponents

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {L : LineBundle X ι} {R : Type} [CommRing R]
  [X.Over (Spec ⟨R⟩)]

/-- A frame of `L` is a unit at every point that lands in the chart `i`. -/
lemma _root_.GRHReadable.New.LineBundle.IsFrame.isUnit_apply {s : ι → PointFn X} (hs : L.IsFrame s)
    (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t (L.opens i)) : IsUnit (s i A t) :=
  hs.right i A t ht

end SectionComponents

/-! ## Sections along a uniformisation as theta functions -/

/-!
## Extension of linear maps to sections and homomorphisms over an arc

`New.HasThetaCoords` says that the coordinates of a linear system at the complex points
`New.atGeneric` are theta functions of type `(B, χ)`. Standing hypotheses: `N` has such coordinates
along `u.expMap`, and the Riemann form of `B` is positive (an instance `IsPosRiemann B`). Further,
`n` is a unit of `O`, and every `a` in the dual lattice of `B` has `n • a ∈ u.lattice`, and the
translation by `u.expMap a` lifts to `N`. Also `s'` kills `u.lattice`, `A'` is proper over `O`, and
`M` is a projective embedding of `A'`.
-/

section ArcExtension

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn

variable {V ι κ O : Type}
  [FinComplexSpace V]
  [CommRing O]
  [ValuativeArc O]
  {A A' : Over (Spec ⟨O⟩)}
  [AddObj A']
  {s' : V →+ (MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ A')}
  [Finite κ]
  [IsAbelianScheme A]
  [Finite ι]
  (u : Uniformisation A V)
  {N : LineBundle A.left ι}
  {B : ThetaTori.LatticeForm u.lattice}
  {χ : V → ℂ}
  {θ : V → ι → ℂ}
  [IsPosRiemann B]
  (hs' : ∀ l ∈ u.lattice, s' l = 0)
  {n : ℕ}
  (hn : IsUnit (n : O))
  (h_tors_lift : ∀ a ∈ B.dualLattice,
    n • a ∈ u.lattice ∧ ∃ Φ : Module.End O ↥(N.H0 O), IsTranslationLift N (u.expMap a) Φ)
  [IsProper A'.hom]
  {M : LineBundle A'.left κ}
  (hM : M.IsProjEmbedding A'.hom)

include hs' hn h_tors_lift hM

omit hs' hn hM [IsPosRiemann B] [Finite ι] in
/-- The lift of a translation by a point of the dual lattice preserves the module of all
sections. -/
lemma exists_isTranslationLift_top_of_dualLattice :
    ∀ a ∈ B.dualLattice, ∃ Φ : Module.End O ↥(N.H0 O),
      IsTranslationLift N (u.expMap a) Φ ∧
        (⊤ : Submodule O (N.H0 O)) ≤ (⊤ : Submodule O (N.H0 O)).comap Φ :=
  fun a ha ↦ (h_tors_lift a ha).right.imp fun _ hΦ ↦ ⟨hΦ, le_top⟩

omit hn h_tors_lift hM [IsProper A'.hom] in
/-- If `n • z₀` lies in the lattice `u.lattice`, which `s'` kills, then the translation of `A'` by
`s' z₀` followed by `ν`, multiplication by `n`, is `ν`. -/
lemma translation_comp_eq_of_nsmul_mem {ν : A'.left ⟶ A'.left}
    (hν_def : (n • 𝟙 A').left = ν) {z₀ : V} (h_mem : n • z₀ ∈ u.lattice) :
    (translation (s' z₀)).left ≫ ν = ν := by
  simp [← hν_def, ← comp_nsmul _, ← map_nsmul, hs' _ h_mem, ← comp_left, comp_nsmul]

omit hs' hn h_tors_lift hM [IsProper A'.hom] in
/-- The translation of `A'` by `s' z₀` moves the complex point `atGeneric s' x` to
`atGeneric s' (x + z₀)`. -/
lemma atGeneric_comp_translation (x z₀ : V) :
    atGeneric s' x ≫ (translation (s' z₀)).left = atGeneric s' (x + z₀) := by
  simp [atGeneric, ← comp_left, comp_add]

omit hs' hn h_tors_lift hM [IsProper A'.hom] in
/-- If the homomorphism `π : A' ⟶ A` sends `s' z` to `u.expMap z`, it carries the translation of
`A'` by `s' z₀` to the translation of `A` by `u.expMap z₀`. -/
lemma comp_translation_eq_translation_comp (π : A' ⟶ A) [IsAdditive π]
    (h_lift : ∀ z : V, s' z ≫ π = u.expMap z) (z₀ : V) :
    π.left ≫ (translation (u.expMap z₀)).left = (translation (s' z₀)).left ≫ π.left := by
  simp [h_lift, ← comp_left, comp_add, add_comp]

end ArcExtension

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.GoodReduction.GaussSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hermitian tori with multiplications, Gauss sums and unfolding of the Poincaré kernel

Let `V / L` be a complex torus with multiplications `F` by a ring `R` with involution and a
polarising hermitian form `B`. The hypothesis `New.ThetaTori.IsHermitianAction` gives the
compatibilities between these data.

## Main definitions and results

* `New.ThetaTori.IsHermitianAction`: `B` is positive hermitian, its Riemann form is integral on `L`,
  `F (star a)` is adjoint to `F a`, and `star β = 1 - β`.
* `New.ThetaTori.IsHermitianAction.isAppellHumbert`: the canonical multiplier
  `New.ThetaTori.IsHermitianAction.multiplier` of `F β` gives Appell–Humbert data.
* `New.ThetaTori.IsHermitianAction.MulKernel`, `New.ThetaTori.IsHermitianAction.card_mulKernel`: the
  kernel `a⁻¹ L / L` of `a ≠ 0` on the torus has order `|det (F a)|²`.
* `New.ThetaTori.IsHermitianAction.normShift_sum_eq_char_smul`: averaging normalised translates over
  this kernel against a character gives an eigenvector.
* `New.ThetaTori.IsHermitianAction.sum_conj_pow_four_eq_sum_pow_four`: a quadratic Gauss sum over
  `κ⁻¹ L / L` has a real fourth power.
* `New.ThetaTori.IsHermitianAction.isSelfAdjoint_quotMean_pow`: the mean of `x ↦ K(c̄ x, c x)` times
  `conj (det c̄)` has a real fourth power; unfolding writes the mean as a Gauss sum times a Gaussian
  integral.

Notions from other files:
* `New.RealComplexForm.riemannForm`: The Riemann form of B: the alternating real form
  E(u, v) = Im(B(u,v) − B(v,u))/(2π).
* `New.ThetaTori.normalizedShift`: The twisted translation `New.RealComplexForm.thetaShift`,
  f ↦ (z ↦ exp(−B(x, z) − B(x, x)/2) f(z + x)), divided by the canonical multiplier at x.
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.IsAppellHumbert.poincareSeries`:
  K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l), the sum of the terms
  `New.IsAppellHumbert.poincareTerm`.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

noncomputable section

section HermitianAction

open _root_.Complex _root_.ComplexConjugate _root_.QuotientAddGroup _root_.LinearMap _root_.LinearEquiv _root_.NeZero _root_.Algebra.IsAlgebraic

namespace New.ThetaTori

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  (L : Submodule ℤ V) (B : LatticeForm L) (F : R →+* V →L[ℂ] V)
  (β : R) [IsDomain R] [Module.Finite ℤ R]

/-! ### Hermitian data and invertibility of multiplications -/

variable {L B F β} {x y : V} {f : V → ℂ} (h : IsHermitianAction L B F β) (a : R) [NeZero a]

/-- `star a` is nonzero when `a` is. -/
instance instNeZeroStar_solutions : NeZero (star a) := ⟨by simp [NeZero.ne a]⟩

namespace IsHermitianAction

/-! ### Multiplier, normalised translations and kernels -/

/-- The kernel a⁻¹L / L of multiplication by a on the torus V/L. -/
abbrev MulKernel : Type := h.divLattice a ⧸ L.toAddSubgroup.addSubgroupOf (h.divLattice a)

omit [IsDomain R] [Module.Finite ℤ R] [NeZero a] in
/-- The chosen representative of a class in a⁻¹L / L lies in L only for the zero class. -/
lemma out_mem_iff_eq_zero (z : h.MulKernel a) : z.out.val ∈ L ↔ z = 0 := by
  conv_rhs => rw [← out_eq' z, eq_zero_iff]
  rfl

section

omit [IsDomain R] [Module.Finite ℤ R]

/-- For hermitian data `h` and the Riemann form `E` of `B`: `E(β u, w) = E(u, w) - E(u, β w)`, so
that `F β` behaves as one half of the identity. -/
lemma riemannForm_apply_beta_eq_sub (h : IsHermitianAction L B F β) (u w : V) :
    B.riemannForm (F β u) w = B.riemannForm u w - B.riemannForm u (F β w) := by
  -- Move `F β` across the form by adjointness, and use `star β = 1 - β`.
  simp [riemannForm, h.adjoint, h.star_eq_one_sub]
  ring

/-- For hermitian data `h`, the canonical multiplier of `F β` (`h.multiplier`) and `B` are
Appell–Humbert data (`New.IsAppellHumbert`). -/
lemma isAppellHumbert (h : IsHermitianAction L B F β) : IsAppellHumbert B h.multiplier := by
  grind [isAppellHumbert_canonicalMultiplier, riemannForm_apply_beta_eq_sub, IsHermitianAction,
    conj_re]

/-- Let `x` lie in the dual lattice of `B` (`E(x, l)` is an integer for `l ∈ L`, `E` the Riemann
form) and let `F (star a) y ∈ L`. Then the phase `exp (2πi E(F a x, y))` is `1`. -/
lemma riemannPhase_eq_one (h : IsHermitianAction L B F β) {a : R} (hx : x ∈ B.dualLattice)
    (hy : F (star a) y ∈ L) :
    B.riemannPhase (F a x) y = 1 := by
  -- By adjointness the exponent is `2πi` times the integer `B.riemannForm x (F (star a) y)`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, B.riemannForm x (F (star a) y) = n := hx _ hy
  have h_adj : B.riemannForm (F a x) y = n := by grind [riemannForm_def, h.adjoint, star_star]
  simp [h_adj, mul_comm _ (n : ℂ)]

/-- For `u, w ∈ L` the normalised translations by `u` and `w` compose to that by `u + w`: on `L`
the phase in their composition law is `1`. -/
lemma normShift_normShift_of_mem (h : IsHermitianAction L B F β) {u w : V} (hu : u ∈ L)
    (hw : w ∈ L) (g : V → ℂ) : h.normShift u (h.normShift w g) = h.normShift (u + w) g := by
  rw [h.isAppellHumbert.normalizedShift_normalizedShift h.riemannForm_apply_beta_eq_sub,
    h.riemannPhase_eq_one (h.riemannForm_integral u hu) (h.map_mem _ w hw), one_smul]

/-- Let `f` be fixed by the normalised translations by `a l`, `l ∈ L`. For `z ∈ a⁻¹ L`, the chosen
representative of the class of `z` in `a⁻¹ L / L` gives the same translate of `f` as `z`. -/
lemma normShift_map_out (h : IsHermitianAction L B F β) {a : R}
    (hf : ∀ l ∈ L, h.normShift (F a l) f = f) (z : h.divLattice a) :
    h.normShift (F a ((z : h.MulKernel a).out : V)) f = h.normShift (F a (z : V)) f := by
  -- the representative is `z + l` with `l ∈ L`, and the translation by `a l` fixes `f`
  obtain ⟨l, hl⟩ : ∃ l : L.toAddSubgroup.addSubgroupOf (h.divLattice a),
      (z : h.MulKernel a).out = z + l := mk_out_eq_add (L.toAddSubgroup.addSubgroupOf _) z
  have hz_mem : F a (z : V) ∈ L := z.property
  have hl_mem : ((l : h.divLattice a) : V) ∈ L := l.property
  rw [hl, AddSubgroup.coe_add, map_add,
    ← normShift_normShift_of_mem h hz_mem (h.map_mem a _ hl_mem), hf _ hl_mem]

/-- The canonical multiplier written with `B` and `F (star β)`, without the Riemann form: it equals
`exp (B x (F (star β) x) - B x x / 2)`. -/
lemma multiplier_eq_exp (h : IsHermitianAction L B F β) :
    h.multiplier x = exp (B x (F (star β) x) - B x x / 2) := by
  grind [canonicalMultiplier, h.isAppellHumbert.sub_eq_riemannForm, h.star_eq_one_sub, h.adjoint]

/-- Hermitian data stay hermitian data when `B` is multiplied by a positive integer `m`. -/
lemma nsmul (h : IsHermitianAction L B F β) {m : ℕ} (hm : m ≠ 0) :
    IsHermitianAction L (m • B) F β := by
  refine ⟨h.map_mem, fun x y ↦ ?_, fun x hx ↦ ?_, fun a x y ↦ ?_,
    (h.isAppellHumbert.nsmul m).le_dualLattice, h.star_eq_one_sub⟩
  · -- `m • B` is hermitian
    simp [← h.conj_symm]
  · -- `m • B` is positive definite
    simp [hm.pos, h.pos x hx]
  · -- `F (star a)` is adjoint to `F a` for `m • B`
    simp [h.adjoint]

end

/-! ### Finite kernels and their eigenvectors -/

end IsHermitianAction

end New.ThetaTori

end HermitianAction

/-!
## Gauss sums and the mean of the Poincaré kernel

Here `K = h.isAppellHumbert.poincareSeries` is the Poincaré kernel for the multiplier
`h.multiplier`, and `New.quotMean` is the mean over `V / L` (total mass one).
-/

namespace New.ThetaTori.IsHermitianAction

open _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexOrder _root_.QuotientAddGroup _root_.Fintype _root_.GRHReadable.New.Fock

variable {V R : Type} [FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
  (h : IsHermitianAction L B F β) {x y : V}

include h

/-- For hermitian data `h` and `x, y ∈ L`, the number `B x y - B y x` lies in `2 π i ℤ`, so adding
it does not change an exponential: `s = t + B x y - B y x` gives `exp s = exp t`. -/
lemma exp_eq_of_mem_lattice {s t : ℂ} (hx : x ∈ L) (hy : y ∈ L) (hst : s = t + B x y - B y x) :
    exp s = exp t := by
  grind [exp_eq_exp_iff_exists_int, h.riemannForm_integral, h.isAppellHumbert.sub_eq_riemannForm,
    ofReal_intCast]

/-- For hermitian data `h`, the Poincaré kernel `K` (`h.isAppellHumbert.poincareSeries`) under
translation of its first argument by a lattice vector `l`:
`K(x + l, y) = χ(l)⁻¹ exp (-(B l x + B l l / 2)) K(x, y)`, with `χ = h.multiplier`. -/
lemma poincareSeries_add (l : V) (hl : l ∈ L) :
    h.isAppellHumbert.poincareSeries (x + l) y =
      (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareSeries x y := by
  -- Shift the summation index by `l`; each term then changes by the same factor.
  calc
    _ = ∑' m : L, h.isAppellHumbert.poincareTerm (x + l) y (m + ⟨l, hl⟩) :=
      ((Equiv.addRight (⟨l, hl⟩ : L)).tsum_eq _).symm
    _ = ∑' m : L,
        (h.multiplier l)⁻¹ * exp (-(B l x + B l l / 2)) * h.isAppellHumbert.poincareTerm x y m := by
      refine tsum_congr fun m ↦ ?_
      simp [IsAppellHumbert.poincareTerm, h.isAppellHumbert.semicharacter, hl, ← exp_add, field]
      -- what remains is an identity of exponents, with `B u v - B v u` written by the Riemann form
      grind [h.isAppellHumbert.sub_eq_riemannForm]
    _ = _ := tsum_mul_left

/-- For hermitian data `h`, the function `x ↦ K(ā (x + w), a (x + w))` is continuous and
`L`-periodic, where `K` is the Poincaré kernel and `ā = star a`. -/
lemma isContPeriodic_poincareSeries [IsFullRankLattice L] (a : R) (w : V) :
    IsContPeriodic L.toAddSubgroup fun x : V ↦
      h.isAppellHumbert.poincareSeries (F (star a) (x + w)) (F a (x + w)) := by
  obtain ⟨-, h_cont, h_theta, -⟩ := h.isAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    h.pos
  refine ⟨by fun_prop, fun l hl x ↦ ?_⟩
  -- Both arguments move by lattice vectors: use `poincareSeries_add` in the first, the theta
  -- relation in the second. As `star a` is adjoint to `a`, the two factors of automorphy cancel.
  simp only [add_rotate l, map_add _ (x + w), h.poincareSeries_add, (h_theta _).2, h.map_mem _ l hl]
  simp [canonicalMultiplier, riemannForm, action_comm, h.adjoint, exp_neg, exp_add, field]

/-- For hermitian data `h` and `κ = c - star c`, let `α = star β * κ - c`. On `κ⁻¹ L` the number
`exp (B x (F (κ * α) x))` depends only on the class of `x` modulo `L`. -/
lemma exp_mul_sub_eq_of_sub_mem {c κ : R} (hκ : κ = c - star c) (x : h.divLattice κ)
    (y : V) (hxy : (x : V) - y ∈ L) :
    exp (B x (F (κ * (star β * κ - c)) x)) = exp (B y (F (κ * (star β * κ - c)) y)) := by
  -- the two exponents differ by `B u v - B v u` for two lattice vectors `u`, `v`
  have h_mem : F (star β * κ - c) (F κ x - F (β * κ) ((x : V) - y)) ∈ L :=
    h.map_mem _ _ (sub_mem x.property (h.map_mem (β * κ) _ hxy))
  refine h.exp_eq_of_mem_lattice hxy h_mem ?_
  simp [hκ, h.adjoint, action_comm, h.star_eq_one_sub]
  ring

end New.ThetaTori.IsHermitianAction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FlatClosure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flat families of ideals cut out by points and the flat closure of theta points

An ideal of polynomials is cut out by points in the chart `c` if it contains `X c - 1`, the forms of
degree `r ^ j` have prescribed ranks modulo the ideal, and its forms of degree `r ^ j` with `j ≤ i`
are those that vanish at given points. When the points are the images of the same `A`-valued points,
such ideals fit into a flat family over `A`, and a degree bound for monomial ideals shows that
finitely many degrees suffice.

## Main definitions and results

* `New.Variety.ThetaNull.IsCutDegree`, `New.Variety.ThetaNull.eventually_isCutDegree`: for every
  large enough `d`, a monomial ideal with at most `σ i` standard monomials of degree `r ^ i` for all
  `i ≤ d` has at most `σ i` of them in every degree `r ^ i`.
* `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`: let `I₀` and the `I n` be cut out by the
  images of the same `A`-valued points along a local map `φ` and jointly injective maps `ψ n` to one
  field `K`, with `r > 1` and `i` such a bound. Let `T` be the polynomials over `A` that map into
  every `I n`. Then `I₀` is the reduction of `T`, and the quotient by `T` is flat.
* `New.Variety.ThetaNull.IsCutOutAt`: at a field-valued point `t` of `S`, the vanishing ideals of a
  set `Z` in the affine charts are cut out (`New.Variety.ThetaNull.IsCutOut`) by the values at `t`
  of given maps `P a` from `S` to projective space.
* `New.Variety.ThetaNull.exists_isFlatClosure`: for points `θ n z` of projective space over complex
  points `η n` of a reduced `S`, cut out (`New.Variety.ThetaNull.IsCutOutAt`) at each `η n` by
  linear systems `P`, with `r > 1` and `i` a degree bound (`New.Variety.ThetaNull.IsCutDegree`),
  where every point of `S` specialises to a geometric point at which some set is cut out, the
  reduced closure of the points over a finite dense set of the `η n` is flat over `S`, and every
  point of `S` specialises to a geometric point with reduced fibre.

Notions from other files:
* `AddSemigroupIdeal (J →₀ ℕ)` (Mathlib): a set of exponents that is closed under adding any
  exponent, that is, a monomial ideal.
* `New.LineBundle` with `New.LineBundle.IsLinearSystem`: a map from a scheme to projective space,
  given by charts and the ratios of coordinates on them.
* `New.IsDenseFamily`: a family of complex points of a scheme whose images are dense.
* `New.Variety.AllSpecializeTo`: every point of a scheme S specialises to the image of some point
  over an algebraically closed field that satisfies a property Q of field-valued points.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

namespace New.Variety.ThetaNull

/-!
## Ideals cut out by points and a degree bound for monomial ideals

Commutative algebra for flat families of ideals cut out by points. Polynomials are in finitely many
variables `J`. Monomials are exponents `J →₀ ℕ`, and a monomial outside a monomial ideal is called
standard.

The idea: explicit determinants give forms in `T` with all needed leading monomials. Division by
them shows that the standard monomials span, and ranks give freeness.
-/

/-!
## The flat projective closure of a dense family of theta points

A map to projective space is a line bundle `New.LineBundle` with `New.LineBundle.IsLinearSystem`.
Its transition functions `transition i j` are the ratios of coordinates `s j / s i` on the chart
`opens i`. `New.LineBundle.IsHomogeneousCoords` gives the homogeneous coordinates of a point.
`New.IsSeparatingFamily ξ` adds to `New.IsDenseFamily ξ` that the scheme is reduced.
-/

section FlatClosure

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.GRHReadable.New.LineBundle _root_.MvPolynomial _root_.AlgebraicGeometry.Scheme _root_.RingHom _root_.AlgebraicGeometry.Flat _root_.RingHom.Flat _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.Over _root_.GRHReadable.New.PointFn

/-- `A` is a flat projective family over `S` spanned by points `e n z` over the complex points
`η n` of `S`, with homogeneous coordinates `θ n z` in the linear system `N`. -/
structure IsFlatClosure {J W κ : Type} {S : Scheme} {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    (θ : κ → W → J → ℂ) {A : Over S} (N : LineBundle A.left J)
    (e : ∀ n : κ, W → (Over.mk (η n) ⟶ A)) : Prop where
  /-- `A` is proper over `S`, and the linear system `N` separates points with the same image
  in `S`. -/
  isProjEmbedding : IsProjEmbedding N A.hom
  /-- `A` is flat over `S`. -/
  flat : Flat A.hom
  /-- The point `e n z` has homogeneous coordinates `θ n z`. -/
  isHomogeneousCoords (n : κ) (z : W) : IsHomogeneousCoords N (e n z).left (θ n z)
  /-- The fibre over `η n` is reduced, and the points `e n z` are dense in it. -/
  isSeparatingFamily_fibre (n : κ) :
    IsSeparatingFamily (X := pullback A.hom (η n)) fun z : W ↦
      pullback.lift (e n z).left (𝟙 (Spec (CommRingCat.of ℂ))) (e n z).w
  /-- Every point of `S` specialises to a geometric point over which the fibre is reduced. -/
  allSpecializeTo_isReduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t)
  /-- `A` is reduced, and all the points `e n z` together are dense in it. -/
  isSeparatingFamily : IsSeparatingFamily fun s : κ × W ↦ (e s.1 s.2).left

/-- Let `A` and `S` be reduced schemes with `z : A ⟶ S`, and let `u` present the chart `c` of the
pullback of the line bundle `N` to the base change of `A` to the local ring of `S` at `p`. Let the
complex points `x (a, v)` be dense in `A`, lie over the complex points `ξ a` of `S` (finitely many
`a`), and have homogeneous coordinates `θ a v` for `N`. Then a polynomial `f` over the local ring
lies in the kernel of `u` exactly when, for every `a` and every `ψ : stalk → ℂ` through which `ξ a`
factors, the image of `f` under `ψ` vanishes at every point `θ a v / (θ a v) c` with
`(θ a v) c ≠ 0`. -/
lemma IsChartPresentation.mem_ker_stalk_iff {J W ι : Type} [Finite ι] {A S : Scheme} [IsReduced A]
    [IsReduced S] {N : LineBundle A J} {z : A ⟶ S} {p : S} {c : J}
    {u : MvPolynomial J (S.presheaf.stalk p) →+*
      Γ(pullback z (S.fromSpecStalk p), (N.pull (fst z (S.fromSpecStalk p))).opens c)}
    (hu : IsChartPresentation (N.pull (fst z (S.fromSpecStalk p))) (snd z (S.fromSpecStalk p)) c u)
    {ξ : ι → (Spec (CommRingCat.of ℂ) ⟶ S)} {θ : ι → W → J → ℂ}
    {x : ι × W → (Spec (CommRingCat.of ℂ) ⟶ A)} (h_dense : IsDenseFamily x)
    (h_over : ∀ w : ι × W, x w ≫ z = ξ w.1)
    (h_coords : ∀ w : ι × W, N.IsHomogeneousCoords (x w) (θ w.1 w.2))
    (f : MvPolynomial J (S.presheaf.stalk p)) :
    f ∈ ker u ↔
      ∀ (a : ι) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ),
        Spec.map ψ ≫ S.fromSpecStalk p = ξ a →
        MvPolynomial.map ψ.hom f ∈
          ⨅ v ∈ {v ∈ Set.range (θ a) | v c ≠ 0}, ker (MvPolynomial.eval (v · / v c)) := by
  have h_finite : (Set.range (x · ≫ z)).Finite :=
    (Set.finite_range ξ).subset (Set.range_subset_iff.2 fun w ↦ ⟨w.1, (h_over w).symm⟩)
  -- The lifts of the `x w` to the base change separate functions.
  have h_vanish : f ∈ ker u ↔ ∀ (w : ι × W) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ)
      (hψ : Spec.map ψ ≫ S.fromSpecStalk p = x w ≫ z),
      LandsIn (lift (x w) (Spec.map ψ) hψ.symm) ((N.pull (fst z (S.fromSpecStalk p))).opens c) →
        ofSection (u f) (CommRingCat.of ℂ) (lift (x w) (Spec.map ψ) hψ.symm) = 0 := by
    constructor
    · intro hf w ψ hψ _
      simp [mem_ker.1 hf]
    · -- `u f` and `0` agree at the lifts, so they agree at the point `fromSpec` of the chart.
      intro h_pts
      have h_at_fromSpec :
          ofSection (u f) _ (Spec.map (𝟙 _) ≫ hu.isAffineOpen.fromSpec) = 0 :=
        (isSeparatingFamily_stalk h_dense h_finite p).pointFn_ext (g := 0) (isRegularOn_ofSection _)
          (by simp [IsRegularOn]) (fun ⟨w, ψ, hψ⟩ ↦ h_pts w ψ hψ) _ _ (landsIn_fromSpec _ _)
      rwa [ofSection_map_fromSpec] at h_at_fromSpec
  -- At a lift of `x w` in the chart, the value of `u f` is `eval (θ · / θ c)` of the image of `f`.
  have h_value (w : ι × W) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ)
      (hψ : Spec.map ψ ≫ S.fromSpecStalk p = x w ≫ z)
      (h_in : LandsIn (lift (x w) (Spec.map ψ) hψ.symm)
        ((N.pull (fst z (S.fromSpecStalk p))).opens c)) (h_ne : θ w.1 w.2 c ≠ 0) :
      ofSection (u f) (CommRingCat.of ℂ) (lift (x w) (Spec.map ψ) hψ.symm) =
        MvPolynomial.eval (θ w.1 w.2 · / θ w.1 w.2 c) (MvPolynomial.map ψ.hom f) := by
    simp [hu.ofSection_eq h_in]
    rw [pullback.lift_fst, pullback.lift_snd]
    simp [h_coords .., h_ne, div_eq_mul_inv]
  -- The lift of `x w` lies in the chart `c` exactly when the coordinate `θ w.1 w.2 c` is nonzero.
  have h_in_iff (w : ι × W) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ)
      (hψ : Spec.map ψ ≫ S.fromSpecStalk p = x w ≫ z) :
      LandsIn (lift (x w) (Spec.map ψ) hψ.symm) ((N.pull (fst z (S.fromSpecStalk p))).opens c) ↔
        θ w.1 w.2 c ≠ 0 := by
    simp only [pull_opens, landsIn_preimage]
    rw [pullback.lift_fst]
    simp [(h_coords w c).1]
  rw [h_vanish]
  simp only [Submodule.mem_iInf, Set.mem_ofPred_eq, and_imp, Set.forall_mem_range, mem_ker]
  constructor
  · intro h_pts a ψ hψ v hv
    have hψ' : Spec.map ψ ≫ S.fromSpecStalk p = x (a, v) ≫ z := hψ.trans (h_over (a, v)).symm
    have h_in := (h_in_iff (a, v) ψ hψ').mpr hv
    rw [← h_value (a, v) ψ hψ' h_in hv]
    exact h_pts (a, v) ψ hψ' h_in
  · intro h_pts w ψ hψ h_in
    have h_ne : θ w.1 w.2 c ≠ 0 := (h_in_iff w ψ hψ).mp h_in
    rw [h_value w ψ hψ h_in h_ne]
    exact h_pts w.1 ψ (hψ.trans (h_over w)) w.2 h_ne

/-- The main step towards `exists_isFlatClosure`. Let `S` be reduced, with finitely many dense
complex points `η (j a)`, and at every `η n` the ideals of the vectors `θ n v` are cut out by the
linear systems `P`, where `1 < r` and `i` is a degree bound for the ranks `σ`. Let `A` be reduced
over `S`, with dense complex points `x₀ (a, v)` over `η (j a)` with homogeneous coordinates
`θ (j a) v` for `N`, and let `u b c` present the chart `c` of the base change of `A` along each `b`.
At a field-valued point `t` of `S` where the ideals of `Z` are cut out by `P`: the base change of
`A` to the local ring of `S` at the image of `t` is flat, and in each chart `c` the ideal of the
fibre over `t` is the vanishing ideal of the `v ∈ Z` with `v c ≠ 0`, scaled to `v c = 1`. -/
lemma flat_snd_and_iInf_ker_eq_of_isCutOutAt {J W ι I κ : Type} {S : Scheme} {r i : ℕ}
    {σ : ℕ → ℕ} [Finite J] [Finite ι] [IsReduced S] {j : ι → κ}
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)} (hη_dense : IsDenseFamily fun a : ι ↦ η (j a))
    {P : I → LineBundle S J} (h_lin : ∀ a : I, (P a).IsLinearSystem) (hr : 1 < r)
    (h_deg : IsCutDegree J i r σ) {θ : κ → W → J → ℂ}
    (h_fib : ∀ n : κ, IsCutOutAt r i σ P (η n) (Set.range (θ n)))
    {A : Scheme} [IsReduced A] {z : A ⟶ S} {N : LineBundle A J}
    {x₀ : ι × W → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ w : ι × W, x₀ w ≫ z = η (j w.1))
    (h_coords : ∀ w : ι × W, N.IsHomogeneousCoords (x₀ w) (θ (j w.1) w.2))
    {u : ∀ {R : CommRingCat} (b : Spec R ⟶ S) (c : J),
      MvPolynomial J R →+* Γ(pullback z b, (N.pull (fst z b)).opens c)}
    (hu : ∀ {R : CommRingCat} (b : Spec R ⟶ S) (c : J),
      IsChartPresentation (N.pull (fst z b)) (snd z b) c (u b c))
    {k : Type} [Field k] {t : Spec (.of k) ⟶ S} {Z : Set (J → k)}
    (hZ : IsCutOutAt r i σ P t Z) :
    Flat (snd z (S.fromSpecStalk (t (IsLocalRing.closedPoint k)))) ∧
      ∀ c : J, ⨅ v ∈ {v ∈ Z | v c ≠ 0}, ker (eval (v · / v c)) = ker (u t c) := by
  -- In each chart, `eq_map_and_flat_of_isCutOut` over the local ring at `t` gives both claims.
  let p : S := t (IsLocalRing.closedPoint k)
  let s : Spec (S.presheaf.stalk p) ⟶ S := S.fromSpecStalk p
  have ht : Spec.map (stalkClosedPointTo t) ≫ s = t := Spec_stalkClosedPointTo_fromSpecStalk t
  choose l hl using fun a : I ↦ (P a).exists_landsIn s
  -- `ker (u s c)` is the intersection of the cut-out ideals at the `η (j a)` that factor through
  -- `s`, so it has a flat quotient and reduces at `t` to the ideal of `Z`.
  have h_map_eq_flat (c : J) : ⨅ v ∈ {v ∈ Z | v c ≠ 0}, ker (eval (v · / v c)) =
        (ker (u s c)).map (MvPolynomial.map (stalkClosedPointTo t).hom) ∧
      Module.Flat (S.presheaf.stalk p) (MvPolynomial J (S.presheaf.stalk p) ⧸ ker (u s c)) := by
    -- The other points are the complex points `ψ` of the local ring over some `η (j a)`; the ideal
    -- cut out there is that of the vectors `θ (j a) v`.
    let Pts : Type :=
      Σ' (a : ι) (ψ : S.presheaf.stalk p ⟶ CommRingCat.of ℂ), Spec.map ψ ≫ s = η (j a)
    let idealAt (n : Pts) : Ideal (MvPolynomial J ℂ) :=
      ⨅ v ∈ {v ∈ Set.range (θ (j n.fst)) | v c ≠ 0}, ker (eval (v · / v c))
    refine eq_map_and_flat_of_isCutOut (κ := Pts) (I := idealAt) (stalkClosedPointTo t).hom
      (ker (u s c)) (stalk_eq_zero_of_dense hη_dense) hr h_deg
        (isCutOut_of_isCutOutAt h_lin hl ht hZ c)
      (fun ⟨a, ψ, hψ⟩ ↦ isCutOut_of_isCutOutAt h_lin hl hψ (h_fib (j a)) c) fun f ↦ ?_
    rw [(hu s c).mem_ker_stalk_iff (ξ := fun a ↦ η (j a)) (θ := fun a ↦ θ (j a))
      hx₀_dense h_over h_coords f]
    exact ⟨fun h ⟨a, ψ, hψ⟩ ↦ h a ψ hψ, fun h a ψ hψ ↦ h ⟨a, ψ, hψ⟩⟩
  constructor
  · exact flat_of_isChartPresentation (hu s) fun c ↦ (h_map_eq_flat c).right
  · refine fun c ↦ (h_map_eq_flat c).left.trans (eq_of_forall_ge_iff fun 𝔞 ↦ ?_)
    -- The reduction of `ker (u s c)` is `ker (u t c)`: both lie in the same ideals `𝔞`.
    rw [← 𝔞.mk_ker, Ideal.map_le_iff_le_comap, comap_ker, (hu s c).ker_le_ker_iff,
      (hu t c).ker_le_ker_iff]
    simp [comp_assoc, ht, specMap]

/-- Let `S` be reduced, with complex points `η n` of which finitely many, the `η (j a)`, are dense.
Let nonzero vectors `θ n v` be given whose ideals are cut out at `η n` by linear systems `P a`
(`IsCutOutAt`: ranks `σ m` in every degree `r ^ m`, vanishing in the degrees `r ^ m` with `m ≤ i`),
where `r > 1` and `i` is a degree bound for the ranks `σ`. Let every point of `S` specialise to a
geometric point where some set has its ideals cut out by `P`. Then the `θ n v` are the coordinates
of points spanning a flat projective family over `S`. -/
lemma exists_isFlatClosure {J W ι I κ : Type} {S : Scheme} {r i : ℕ} {σ : ℕ → ℕ} [Finite J]
    [Finite ι] [IsReduced S] (j : ι → κ) {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}
    (hη_dense : IsDenseFamily fun a : ι ↦ η (j a)) {P : I → LineBundle S J}
    (h_lin : ∀ a : I, (P a).IsLinearSystem) (hr : 1 < r) (h_deg : IsCutDegree J i r σ)
    {θ : κ → W → J → ℂ} (hθ : ∀ (n : κ) (v : W), θ n v ≠ 0)
    (h_fib : ∀ n : κ, IsCutOutAt r i σ P (η n) (Set.range (θ n)))
    (h_specialize_cut : AllSpecializeTo S fun {k : Type} [Field k] (t : Spec (.of k) ⟶ S) ↦
      ∃ Z : Set (J → k), IsCutOutAt r i σ P t Z) :
    ∃ (A : Over S) (N : LineBundle A.left J) (e : ∀ n : κ, W → (Over.mk (η n) ⟶ A)),
      IsFlatClosure θ N e := by
  -- `A` is the reduced closure in `ℙ^J × S` of the points `θ (j a) v`. In each chart,
  -- `eq_map_and_flat_of_isCutOut` over the local ring at a point `t` with `IsCutOutAt` shows that
  -- `A` is flat there and that the fibre over `t` has the vanishing ideal of `Z`.
  obtain ⟨A, z, N, x₀, h_emb, ⟨hA_red, h_dense⟩, h_over, h_coords⟩ :
      ∃ (A : Scheme) (z : A ⟶ S) (N : LineBundle A J) (x₀ : ι × W → (Spec (.of ℂ) ⟶ A)),
        N.IsProjEmbedding z ∧ IsSeparatingFamily x₀ ∧ (∀ w : ι × W, x₀ w ≫ z = η (j w.1)) ∧
        ∀ w : ι × W, N.IsHomogeneousCoords (x₀ w) (θ (j w.1) w.2) :=
    exists_reduced_projective_closure (fun w : ι × W ↦ η (j w.1)) fun w ↦ hθ (j w.1) w.2
  -- After base change along `b`, the ring of the chart `c` is `MvPolynomial J R ⧸ ker (u b c)`.
  have h_chart {R : CommRingCat} (b : Spec R ⟶ S) (c : J) :
      ∃ u, IsChartPresentation (N.pull (fst z b)) (snd z b) c u := by
    obtain ⟨h_aff, u, h_surj, h_snd, h_ev⟩ :=
      (h_emb.of_isPullback (.of_hasPullback z b)).exists_affine_chart c
    exact ⟨u, h_aff, h_surj, h_snd, h_ev⟩
  -- (`@` keeps the ring `R` an implicit argument of `u`)
  choose u hu using @h_chart
  -- Main step, at a point `t` where the ideals of `Z` are cut out by `P`: flatness over the local
  -- ring at `t`, and the ideal of the fibre in each chart.
  have h_fibre {k : Type} [Field k] {t : Spec (.of k) ⟶ S} {Z : Set (J → k)}
      (hZ : IsCutOutAt r i σ P t Z) :
      Flat (snd z (S.fromSpecStalk (t (IsLocalRing.closedPoint k)))) ∧
      ∀ c : J, ⨅ v ∈ {v ∈ Z | v c ≠ 0}, ker (eval (v · / v c)) = ker (u t c) :=
    flat_snd_and_iInf_ker_eq_of_isCutOutAt hη_dense h_lin hr h_deg h_fib h_dense h_over h_coords hu
      hZ
  -- In each chart the ideal is an intersection of kernels of maps to a field, hence radical.
  have h_reduced {k : Type} [Field k] {t : Spec (.of k) ⟶ S} {Z : Set (J → k)}
      (hZ : IsCutOutAt r i σ P t Z) : IsReduced (pullback z t) := by
    obtain ⟨-, h_ker⟩ := h_fibre hZ
    refine isReduced_of_isChartPresentation (hu t) fun c ↦ ?_
    rw [← h_ker c]
    exact Ideal.isRadical_iInf _ fun v ↦ Ideal.isRadical_iInf _ fun _ ↦
      (ker_isPrime _).isRadical
  -- Every `θ n v` is a point of `A` over `η n`, as evaluation at it kills the ideal of the fibre.
  have h_point (n : κ) (v : W) : ∃ x : mk (η n) ⟶ mk z, N.IsHomogeneousCoords x.left (θ n v) := by
    obtain ⟨c, hc⟩ : ∃ c : J, θ n v c ≠ 0 := Function.ne_iff.1 (hθ n v)
    obtain ⟨-, h_ker⟩ := h_fibre (h_fib n)
    have h_le : ker (u (η n) c) ≤ RingHom.ker (eval (θ n v · / θ n v c)) :=
      (h_ker c).ge.trans (iInf₂_le _ ⟨⟨v, rfl⟩, hc⟩)
    exact exists_isHomogeneousCoords_of_ker_le_ker h_emb (hu (η n) c) hc h_le
  choose x hx using h_point
  -- Flatness at `a`: `z a` specialises to a point where ideals are cut out.
  have h_flat : Flat z := by
    refine .of_stalkMap _ fun a ↦ ?_
    obtain ⟨k, _, _, t, h_spec, Z, hZ⟩ := h_specialize_cut (z a)
    exact flat_stalkMap_of_flat_snd (h_fibre hZ).left h_spec
  -- Density in the fibre over `η n`, whose chart ideals are the vanishing ideals of the `θ n v`.
  have h_fibre_dense (n : κ) : IsDenseFamily fun v : W ↦
      pullback.lift (x n v).left (𝟙 (Spec (CommRingCat.of ℂ))) (x n v).w := by
    refine isDenseFamily_of_isChartPresentation (hu (η n))
      (fun v ↦ lift_snd (x n v).left (𝟙 (Spec (CommRingCat.of ℂ))) (x n v).w) (fun v ↦ ?_)
      fun c ↦ ((h_fibre (h_fib n)).right c).le
    have h_lift : pullback.lift (x n v).left (𝟙 (Spec (CommRingCat.of ℂ))) (x n v).w ≫ fst z (η n) =
        (x n v).left := lift_fst _ _ _
    rw [IsHomogeneousCoords.pull_iff, h_lift]
    exact hx n v
  -- Every `s` specialises to a point where ideals are cut out, and there the fibre is reduced.
  have h_specialize : AllSpecializeTo S fun t ↦ IsReduced (pullback z t) := fun s ↦
    let ⟨k, hk, hk', t, h_spec, _, hZ⟩ := h_specialize_cut s
    ⟨k, hk, hk', t, h_spec, h_reduced hZ⟩
  -- Finally, density in `A`: the points `x₀ w` are among the `x n v`, having the same coordinates.
  refine ⟨mk z, N, x,
    { isProjEmbedding := h_emb
      flat := h_flat
      isHomogeneousCoords := hx
      isSeparatingFamily_fibre := fun n ↦ ⟨h_reduced (h_fib n), h_fibre_dense n⟩
      allSpecializeTo_isReduced := h_specialize
      isSeparatingFamily := ⟨hA_red, h_dense.mono ?_⟩ }⟩
  have h_eq (a : ι) (v : W) : x₀ (a, v) = (x (j a) v).left :=
    h_emb.eq_of_isHomogeneousCoords ((h_over (a, v)).trans (x (j a) v).w.symm) (h_coords (a, v))
      (hx (j a) v) (LineBundle.exists_landsIn _ _)
  simp [Set.range_subset_iff, h_eq]

end FlatClosure

end New.Variety.ThetaNull

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AdelicFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic frames over a CM field, torsion classes, period lattices and period maps

This file develops the linear algebra over a CM field `E` used to count points. `New.CMBase E` fixes
a CM type `Φ` and a base infinite place `v₀`, where the signature condition is imposed.
`New.AdelicTorsion E n` is `(𝔸f E / Ô E)ⁿ`, an adelic model of `(E / 𝓞 E)ⁿ`. Here `𝔸f E` is the ring
of finite adeles and `Ô E` the ring of integral finite adeles. `New.Variety.torsionClass` is the
class map. Adelic frames give lattices of rational vectors in `(E ⊗ ℝ)ⁿ`, which are shown to be
discrete and full. A complex matrix gives a complex structure on this space.

## Main definitions and results

* `New.Variety.IsFrameFor β x`: `xᴴ β x` is a scalar matrix `ε • 1` with `ε` a unit of `Ẑ = Ô ℚ`.
* `New.Variety.IsSignedFrame x J`: `x` is a frame of some `β` that is positive definite at every
  infinite place other than `v₀`, with `β J` positive definite at `v₀`.
* `New.Variety.ModuliPoint`: points `(x, J, P)` at infinite level, with the action
  `New.Variety.ModuliPoint.act` and the isomorphisms `New.Variety.ModuliPoint.IsLevelIso` at a level
  `K`.
* `New.Variety.IsPeriodMap`: a map onto a complex vector space that carries the complex structure
  `i J` at `v₀` and `i` at the other infinite places to multiplication by `i`.
* `New.Variety.exists_matrix_torsionClass_eq`: an `𝓞 E`-linear map `Eⁿ → AdelicTorsion E n` is
  `y ↦ torsionClass (h y)` for an adelic matrix `h`, found by compactness of `Ô`.

Notions from other files:
* `𝔸f E`, `Ô E`: the finite adeles of `E` and the integral ones (the product of the completions of
  `𝓞 E`); `finAdeleIncl ℚ E` maps the finite adeles of `ℚ` into those of `E`.
* `New.CMType E`: a CM type, a complex embedding `Φ w` for every infinite place `w` of `E`;
  `FinComplexSpace V`: `V` is a finite-dimensional complex vector space with its topology.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.IntegralModel.TowerExistence`
for sources.
-/

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `New.Variety.GU`, `New.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `New.Variety.IsSignedFrame.mul`: `New.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open _root_.NumberField _root_.ConjAct _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.ComplexOrder _root_.Pointwise

namespace New

export CMBase (v₀)

end New

end Frames

/-!
## Torsion classes of adelic vectors

* `New.torsionClass_eq_iff`: two vectors have the same class exactly when their difference is
  integral at every entry.
-/

/-!
## Points at infinite level, period lattices and period maps

The dictionary between adelic data and complex tori.
-/

/-!
## Lattices of rational vectors with given torsion class

Rational vectors `y ∈ Eⁿ` have a torsion class `New.Variety.frameTorsionClass g y`, the class of
`g⁻¹ y` in `(𝔸_f / Ô)ⁿ`, and an image `New.Variety.toRealVectors y` in `(E ⊗ ℝ)ⁿ` by the CM type.
-/

/-!
## Period maps: dimension, conjugation and complex multiplication

Linear algebra of a period map `Q : (E ⊗ ℝ)ⁿ ≃ V`, a real isomorphism from
`New.Variety.RealVectors E n` onto a complex vector space.

* `New.Variety.IsPeriodMap.ratConj_eq`: a complex linear map induced by `z ∈ GL n E` conjugates the
  two complex structures.
-/

section PeriodMultiplication

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.Module _root_.Matrix.Module _root_.Fintype

namespace New.Variety

variable (E : Type _) (n : Type) [Field E] [CMBase E] [Fintype n]

variable {E n} [DecidableEq n] {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
  {ℓ : Matrix n n ℂ} {Q : RealVectors E n ≃L[ℝ] V}

omit [DecidableEq n] in
/-- If `(E ⊗ ℝ)ⁿ` is isomorphic over `ℝ` to the complex vector space `V`, the complex dimension of
`V` is `abelianDim E n`, the number of indices times the number of infinite places of `E`. -/
lemma finrank_eq_abelianDim (Q : RealVectors E n ≃L[ℝ] V) : finrank ℂ V = abelianDim E n := by
  -- Compare real dimensions: `2 dim_ℂ V` and `2` for each index and infinite place.
  have h_real : 2 * finrank ℂ V = card n * (card (InfinitePlace E) * 2) := by
    simpa [finrank_real_of_complex, finrank_pi_fintype] using Q.symm.finrank_eq
  rw [abelianDim]
  linarith

/-- `finrank_eq_abelianDim` for a period map `Q`, for dot notation; only the real isomorphism is
used. -/
lemma IsPeriodMap.finrank_eq_abelianDim (_hQ : IsPeriodMap ℓ Q) : finrank ℂ V = abelianDim E n :=
  New.Variety.finrank_eq_abelianDim Q

end New.Variety

end PeriodMultiplication

/-! ## Linear maps to the adelic torsion module -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.PELThetaTori
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.PEL end GRHReadable.New.PEL
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# PEL data, the adelic Riemann form and theta coordinates of polarised period maps

Let `E` be a CM field with ring of integers `𝓞 E`. The file sets up the PEL data for the moduli
problem of abelian schemes with an action of `𝓞 E`. It studies polarised period maps
`x : New.ThetaTori.PeriodMap` for such data `D`. With `T = D.dualTorsion` the kernel of the
polarisation, of odd order, and `L = D.lagrangian ≤ T` Lagrangian, the file constructs lattices over
groups of torsion classes and canonical theta coordinates `θ_t` for `t ∈ T`.

## Main definitions and results

* `New.PEL`: the data (rank, polarization type, level, theta structure) and their numerical
  conditions. `New.PEL.levelTorsion` is the torsion of the level.
* `New.PEL.HasClassLaws`: the laws required of the class of the embedding line bundle.
* `New.ThetaTori.PeriodMap`: a period map onto a complex vector space, with a polarisation whose
  Riemann form pulls back to `New.Variety.polarisationForm`.
* `New.Variety.fourierChar_polarisationForm`: if `gᴴ β g = a · 1`, its exponential is a value of
  `New.ψf` in the coordinates of `g`.
* `New.ThetaTori.PeriodMap.latticeOver`: the lattice in `V` over a group `S` of torsion classes.
  `New.ThetaTori.PeriodMap.periodLattice` is the lattice for `S = 0`, and its dual for the Riemann
  form is the lattice over `T` (`New.ThetaTori.PeriodMap.dualLattice_periodLattice`).
* `New.ThetaTori.PeriodMap.thetaCoord`: for `t ∈ T`, the normalised translate `θ_t` by a lift of `t`
  of the theta function `New.ThetaTori.PeriodMap.lagrangianTheta` for the
  lattice over `L`. That theta function is unique up to a scalar.
* `New.ThetaTori.PeriodMap.formSpan_eq_normBall`,
  `New.ThetaTori.PeriodMap.thetaCoord_vector_ne_zero`: at a valuation of good reduction, the forms
  of degree `r^j` in the `θ_t` fill a ball of theta functions. The `θ_t` have no common zero.

Notions from other files:
* `New.ψf`: the standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for
  any a in E with x − a integral.
* `New.Variety.toRealVectors`: the additive map E^n → (∏_v C)^n applying the CM-type embedding
  x ↦ (Φ_v(x))_v to each coordinate.
* `New.RealComplexForm.thetaSpace`: the entire functions f on V with
  f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L.
* `New.RealComplexForm.thetaShift`, `New.ThetaTori.normalizedShift`: the twisted translation
  f ↦ exp(−B(a,z) − B(a,a)/2)·f(z + a), and the same divided by the multiplier at a.
* `New.AdelicTorsion`, `New.Variety.frameTorsionClass`: the torsion O_E-module (𝔸_f / Ô)ⁿ of
  n-tuples of finite adeles of E modulo integral ones (an adelic model of (E / O_E)ⁿ), and the
  O_E-linear map sending y in Eⁿ to the class of the adelic vector g⁻¹y in it.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert`
and `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

noncomputable section

/-!
## PEL data, good primes and the class laws of a line bundle

* `New.PEL.IsGoodAt`: the ideals of `𝓞 E` at which the data are good.

`star` is complex conjugation, and `New.Pic` is written additively.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.New.Variety _root_.Submodule _root_.GRHReadable.New.Variety.ThetaNull

namespace PEL

end PEL

end New

/-!
## The Riemann form on rational vectors and its adelic character value

* `New.Variety.polarisationForm`: the form `(y, z) ↦ Σ_v 2 Re(Φ_v(ξ) z_vᴴ Φ_v(β) y_v)`.
-/

/-!
## Lattices of polarised period maps and the theta coordinates θ_t

* `New.ThetaTori.ThetaTorus`: period maps on which `𝓞 E` acts by the standard diagonal maps.

The multiplier `New.ThetaTori.PeriodMap.multiplier` is `χ(u) = exp (π i e(β₁ u, u))`, with `e` the
Riemann form of `x.automorphyForm` and `β₁ = D.rescaledBeta`, for which `β₁ + β̄₁ = 1`. The phase
`x.automorphyForm.riemannPhase u w` is exp(2πi·e(u, w)).
-/

namespace New

open _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Submodule _root_.GRHReadable.New.Variety _root_.Complex _root_.Function _root_.NumberField _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.thetaSpace _root_.GRHReadable.New.IsAppellHumbert _root_.GRHReadable.New.PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

/-- The `D.paddedNorm`-torsion subgroup of the torsion module indexed by `D.Index`: the classes `s`
with `D.paddedNorm • s = 0`. -/
def PEL.rTorsion : AddSubgroup (AdelicTorsion E D.Index) :=
  AddSubgroup.comap (nsmulAddMonoidHom D.paddedNorm) ⊥

namespace ThetaTori

namespace PeriodMap

/-! ### Lattices over groups of torsion classes and their duals -/

/-! ### The bicharacter on `T` and the theta coordinates -/

end PeriodMap

end ThetaTori

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.AppellHumbert
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence in Appell–Humbert: projective embeddings are given by theta functions

The existence half of the Appell–Humbert theorem, for a projective embedding N of a uniformised
group A(ℂ) = V/L whose class satisfies the parallelogram law.

* `New.Uniformisation.appell_humbert`: the coordinates of N are theta functions for some
  Appell–Humbert data (L, B, χ) with positive Riemann form.
* `New.exists_analyticAt_double_eq`, `New.exists_extension_double`, `New.induction_on_double`: the
  doubling equation near 0, and its continuation to the whole space by halving.

Idea: the parallelogram law gives a frame on A × A, and its values define a function c. After
multiplying c by exp q(z, z) for a suitable quadratic form q, the doubling equation
σ(2z) = σ(z)⁴c(z) is solved near 0 and continued to V by halving. Then σ trivialises the pullback of
N.

`New.Uniformisation` A V is a surjective homomorphism e = `u.expMap` : V → A(ℂ), holomorphic and
immersive, with kernel the lattice L = `u.lattice`. `New.HasThetaCoords` says that θ(z) gives
homogeneous coordinates of e(z), each θ_i a theta function of type (B, χ): entire, with
θ_i(z + l) = χ(l)·exp(B l z + B l l / 2)·θ_i(z) for l in L.

Notions from other files:
* `New.atGeneric`: For a family s of sections of A over Spec O, O a valuation ring of ℂ, the complex
  point of A given by s(z) at the generic point.
* `New.LineBundle.IsHomogeneousCoords`: v is a vector of homogeneous coordinates of the point t for
  L: t lands in U_j exactly when v_j is a unit, and then g_jk(t) = v_k/v_j.
* `New.IsAppellHumbert`: Re B is symmetric, and on L one has |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi
  E(m, l)), E the Riemann form of B.
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.Pic.ParallelogramLaw`: The parallelogram law for a class c in Pic A:
  (x+y)^*c + (x−y)^*c + 2·0^*c = 2(x^*c + y^*c) in Pic T for all T-points x, y of A and all
  S-schemes T.

## Relation to the literature

Known result: Appell–Humbert theorem, a step in the complex uniformisation of PEL abelian varieties.
For a given uniformisation, this file proves the existence half, for a very ample class obeying the
parallelogram law. Source: J. S. Milne, Introduction to Shimura Varieties (2005/2017), Theorem 8.17
and Lemma 5.12; R. Kottwitz, Points on some Shimura varieties over finite fields, J. AMS 5 (1992)
§8; G. Shimura, On analytic families of polarized abelian varieties and automorphic functions, Ann.
Math. 78 (1963); A. Borel, Some finiteness properties of adele groups over number fields, Publ. IHES
16 (1963); D. Mumford, Abelian Varieties §§1–2; L. Breen, Fonctions thêta et théorème du cube, LNM
980 (1983).
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.CartesianMonoidalCategory _root_.Complex _root_.CategoryTheory.Over _root_.GRHReadable.New _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.NormedAddGroup

/-- For `f` analytic at `0`, the equation `g (2z) = 4 g z + f z` has a solution analytic at `0`, up
to a quadratic form. -/
lemma New.exists_analyticAt_double_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (g : V → ℂ) (q : V →L[ℂ] V →L[ℂ] ℂ),
      AnalyticAt ℂ g 0 ∧ ∀ᶠ z : V in nhds 0, g (z + z) = 4 * g z + f z + q z z := by
  obtain ⟨P, hP⟩ : ∃ P : FormalMultilinearSeries ℂ V ℂ, HasFPowerSeriesAt f P 0 := hf
  -- In degree `n` the equation reads `(2 ^ n - 4) G n = P n`. For `n = 2` the factor vanishes, so
  -- `G 2 = 0` and `q` cancels `P 2`.
  let G : FormalMultilinearSeries ℂ V ℂ := fun n ↦ (2 ^ n - 4 : ℝ)⁻¹ • P n
  -- The inverse of an integer has absolute value at most `1`, so `G` converges where `P` does.
  have h_norm (n : ℕ) : ‖G n‖ ≤ ‖P n‖ := by
    simpa [G, norm_smul] using
      mul_le_of_le_one_left (norm_nonneg _) (2 ^ n - 4 : ℤ).natAbs.cast_inv_le_one
  have h_ball : ∀ᶠ z : V in nhds 0, z ∈ Metric.eball 0 G.radius :=
    Metric.eball_mem_nhds _ (hP.radius_pos.trans_le (G.radius_le_of_le h_norm))
  have h_ball₂ : ∀ᶠ z : V in nhds 0, z + z ∈ Metric.eball 0 G.radius :=
    ((continuous_id.add continuous_id).tendsto' 0 0 (add_zero 0)).eventually h_ball
  refine ⟨G.sum, -continuousMultilinearCurryFin1 ℂ V _ (P 2).curryRight,
    G.analyticOnNhd _ h_ball.self_of_nhds, ?_⟩
  filter_upwards [h_ball, h_ball₂, hP.eventually_hasSum] with z hz hz₂ hfz
  have h_term (n : ℕ) (hn : n ≠ 2) :
      (G n fun _ ↦ z + z) - (4 * (G n fun _ ↦ z) + P n fun _ ↦ z) = 0 := by
    -- The factor `2 ^ n - 4` is not zero, so it cancels against its inverse in `G n`.
    have h_ne : (2 : ℂ) ^ n ≠ 4 := mod_cast (Nat.pow_right_injective le_rfl).ne hn
    simp [← two_smul ℂ, (P _).map_smul_univ, G, fieldEq]
  -- Summing over `n`, only the term of degree `2` is left.
  have h_sum : G.sum (z + z) - (4 * G.sum z + f (0 + z)) =
      (G 2 fun _ ↦ z + z) - (4 * (G 2 fun _ ↦ z) + P 2 fun _ ↦ z) :=
    ((G.hasSum hz₂).sub (((G.hasSum hz).mul_left 4).add hfz)).unique (hasSum_single 2 h_term)
  -- The two-variable tuple `(z, z)` built by `Fin.snoc` is the constant tuple.
  have h_snoc : (Fin.snoc (Fin.snoc 0 z) z : Fin 2 → V) = fun _ ↦ z := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [eq_add_of_sub_eq h_sum]
  norm_num [G, h_snoc, add_comm]

/-- For `r > 0` and `‖z‖ ≥ r`, halving `z` lowers `⌊‖z‖ / r⌋₊`. -/
lemma New.floor_norm_half_div_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    (hr : 0 < r) {z : V} (hz : ¬‖z‖ < r) :
    ⌊‖(2⁻¹ : ℂ) • z‖ / r⌋₊ < ⌊‖z‖ / r⌋₊ := by
  -- Halving divides `‖z‖ / r ≥ 1` by two, which lowers its floor.
  grw [Nat.floor_lt, ← Nat.div_two_lt_floor]
  · simp [field, norm_smul]
  · simp [field, not_lt.mp hz]
  · positivity

/-- Induction by doubling: a property that holds on the ball of radius `r > 0` around `0` and
passes from `z` to `z + z` holds on the whole space. -/
lemma New.induction_on_double {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    (hr : 0 < r) {p : V → Prop} (h_small : ∀ z : V, ‖z‖ < r → p z)
    (h_double : ∀ z : V, p z → p (z + z)) (z : V) :
    p z := by
  induction z using (measure fun z : V ↦ ⌊‖z‖ / r⌋₊).wf.induction with
  | h z ih =>
    by_cases hz : ‖z‖ < r
    · exact h_small z hz
    · simpa [← two_smul ℂ, smul_smul] using h_double _ (ih _ (floor_norm_half_div_lt hr hz))

/-- A solution of `σ (2z) = σ z ^ 4 * c z` on a ball around `0` extends to the whole space. -/
lemma New.exists_extension_double {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    (hr : 0 < r) {σ₀ c : V → ℂ}
    (h₀ : ∀ z : V, ‖z‖ < r → ‖z + z‖ < r → σ₀ (z + z) = σ₀ z ^ 4 * c z) :
    ∃ σ : V → ℂ, (∀ z : V, ‖z‖ < r → σ z = σ₀ z) ∧ ∀ z : V, σ (z + z) = σ z ^ 4 * c z := by
  -- Outside the ball put `σ z = σ (z / 2) ^ 4 * c (z / 2)`, a recursion on `⌊‖z‖ / r⌋₊`.
  obtain ⟨σ, hσ⟩ : ∃ σ : V → ℂ, ∀ z : V,
      σ z = if ‖z‖ < r then σ₀ z else σ ((2⁻¹ : ℂ) • z) ^ 4 * c ((2⁻¹ : ℂ) • z) :=
    ⟨_, (measure fun z : V ↦ ⌊‖z‖ / r⌋₊).wf.fix_eq fun z F ↦ if hz : ‖z‖ < r then σ₀ z else
      F _ (floor_norm_half_div_lt hr hz) ^ 4 * c ((2⁻¹ : ℂ) • z)⟩
  refine ⟨σ, fun z hz ↦ by rw [hσ, ite_eq_left hz], fun z ↦ ?_⟩
  by_cases hz : ‖z + z‖ < r
  · have hz' : ‖z‖ < r := by bound [(SameRay.refl z).norm_add]
    rw [hσ (z + z), hσ z, ite_eq_left hz, ite_eq_left hz', h₀ z hz' hz]
  · rw [hσ (z + z), ite_eq_right hz]
    simp [← two_smul ℂ, smul_smul]

/-- Let `Φ z` have no zero near `z`, with `Φ 0 / Φ z` analytic at `z` and `Φ 0 0 = 1`. Let `c`
have no zero, with `c 0 = 1` and `x ↦ c x * Φ (2a) (2x) / Φ a x ^ 4` analytic at `a`.
Then the doubling equation `σ (2z) = σ z ^ 4 * exp (q z z) * c z` holds for some bilinear form `q`
and some `σ` without zero such that `σ * Φ z` is analytic at `z`. -/
lemma New.exists_analyticAt_mul_double_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Φ : V → V → ℂ} {c : V → ℂ} (Φ_zero : Φ 0 0 = 1)
    (Φ_ne : ∀ z : V, ∀ᶠ w : V in nhds z, Φ z w ≠ 0)
    (Φ_an : ∀ z : V, AnalyticAt ℂ (fun w : V ↦ Φ 0 w / Φ z w) z)
    (c_zero : c 0 = 1) (c_ne : ∀ z : V, c z ≠ 0)
    (c_an : ∀ a : V, AnalyticAt ℂ (fun x : V ↦ c x * Φ (a + a) (x + x) / Φ a x ^ 4) a) :
    ∃ (σ : V → ℂ) (q : V →L[ℂ] V →L[ℂ] ℂ),
      (∀ z : V, σ z ≠ 0) ∧
      (∀ z : V, AnalyticAt ℂ (σ * Φ z) z) ∧
      ∀ z : V, σ (z + z) = σ z ^ 4 * (exp (q z z) * c z) := by
  -- Near `0`, `σ` is `exp g / Φ 0`, with `g` solving the logarithm of the doubling equation.
  let f (z : V) : ℂ := log (c z * Φ 0 (z + z) / Φ 0 z ^ 4)
  have hf : AnalyticAt ℂ f 0 := by
    have h_an : AnalyticAt ℂ (fun z : V ↦ c z * Φ 0 (z + z) / Φ 0 z ^ 4) 0 := by
      simpa only [add_zero] using c_an 0
    exact h_an.clog (by simp [c_zero, Φ_zero])
  obtain ⟨g, q, hg, hg_double⟩ := exists_analyticAt_double_eq hf
  obtain ⟨r, hr, h_small⟩ : ∃ r > 0, ∀ ⦃z : V⦄, ‖z‖ < r →
      Φ 0 z ≠ 0 ∧ AnalyticAt ℂ g z ∧ g (z + z) = 4 * g z + f z + q z z :=
    nhds_zero_basis_norm_lt.eventually_iff.1 ((Φ_ne 0).and (hg.eventually_analyticAt.and hg_double))
  -- The doubling equation holds there, so `σ` extends to `V`.
  obtain ⟨σ, hσ, σ_double⟩ : ∃ σ : V → ℂ, (∀ z : V, ‖z‖ < r → σ z = exp (g z) / Φ 0 z) ∧
      ∀ z : V, σ (z + z) = σ z ^ 4 * (exp (q z z) * c z) := by
    refine exists_extension_double hr fun z hz hz₂ ↦ ?_
    obtain ⟨h_ne, -, h_double⟩ := h_small hz
    obtain ⟨h_ne₂, -⟩ := h_small hz₂
    rw [h_double]
    simp [f, exp_log, h_ne, h_ne₂, c_ne, exp_add, ← exp_nat_mul, fieldEq]
  suffices σ_spec : ∀ z : V, σ z ≠ 0 ∧ AnalyticAt ℂ (σ * Φ z) z from
    ⟨σ, q, fun z ↦ (σ_spec z).1, fun z ↦ (σ_spec z).2, σ_double⟩
  refine induction_on_double hr (fun z hz ↦ ?_) fun x ⟨h_ne, h_an⟩ ↦ ?_
  · -- Inside the ball `σ * Φ z` is `exp g` divided by the analytic function `Φ 0 / Φ z`.
    obtain ⟨h_ne, hg_an, -⟩ := h_small hz
    have h_an : AnalyticAt ℂ (fun y : V ↦ exp (g y) / (Φ 0 y / Φ z y)) z :=
      hg_an.cexp.div (Φ_an z) (div_ne_zero h_ne (Φ_ne z).self_of_nhds)
    refine ⟨by simp [hσ z hz, h_ne], h_an.congr ?_⟩
    filter_upwards [tendsto_norm (gt_mem_nhds hz)] with y (hy : ‖y‖ < r)
    rw [Pi.mul_apply, hσ y hy, div_div_eq_mul_div, div_mul_eq_mul_div]
  · -- By the doubling equation, `y ↦ (σ * Φ (2x)) (2y)` is a product of functions analytic at `x`.
    have q_an : AnalyticAt ℂ (fun y : V ↦ q y y) x :=
      (q.analyticAt_bilinear (x, x)).comp₂ analyticAt_id analyticAt_id
    have h_double : AnalyticAt ℂ (fun y : V ↦ (σ * Φ (x + x)) (y + y)) x := by
      refine (((h_an.pow 4).mul (c_an x)).mul q_an.cexp).congr ?_
      filter_upwards [Φ_ne x] with y hy
      simp [σ_double, fieldEq]
    -- Compose with the halving map.
    have h_half : AnalyticAt ℂ (fun y : V ↦ (2⁻¹ : ℂ) • y) (x + x) := by fun_prop
    refine ⟨by simp [σ_double, h_ne, c_ne], ?_⟩
    simpa [Function.comp_def, Pi.mul_def, ← two_smul ℂ, smul_smul] using
      h_double.comp_of_eq h_half (by simp [← two_smul ℂ, smul_smul])

/-- Let `W` be entire on `V × V` without zero, and let `y ↦ W (2x, 2y) / W (x, y) ^ 4` be periodic
for the lattice `L`. Then the logarithmic derivative of `W` in the second variable is linear. -/
lemma New.exists_linear_logDeriv_of_periodic {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {W : V × V → ℂ} (W_ne : ∀ u : V × V, W u ≠ 0)
    (W_an : ∀ u : V × V, AnalyticAt ℂ W u)
    (h_per : ∀ x y : V, ∀ l ∈ L,
      W (x + x, y + l + (y + l)) / W (x, y + l) ^ 4 = W (x + x, y + y) / W (x, y) ^ 4) :
    ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
  let P (u : V × V) : V →L[ℂ] ℂ := (W u)⁻¹ • fderiv ℂ W u ∘L .inr ℂ V V
  have hP (x y : V) : HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • P (x, y)) y := by
    rw [smul_inv_smul₀ (W_ne _)]
    exact (W_an _).differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have P_double : ∀ u : V × V, P (u + u) = P u + P u := by
    rintro ⟨x, y⟩
    -- `R` is a theta function for `B = 0` and `χ = 1` without zero, hence constant.
    let R (z : V) : ℂ := W (x + x, z + z) / W (x, z) ^ 4
    have W_diff : Differentiable ℂ W := fun u ↦ (W_an u).differentiableAt
    have R_diff : Differentiable ℂ R := by
      simp only [R, div_eq_mul_inv]
      fun_prop (disch := simp [W_ne])
    have R_mem : R ∈ RealComplexForm.thetaSpace (L := L) 1 0 :=
      ⟨R_diff, fun l hl z ↦ by simpa using h_per x z l hl⟩
    have h_data : IsAppellHumbert (L := L) 0 1 := by simp [isAppellHumbert_iff]
    obtain ⟨-, -, R_eq⟩ := h_data.eq_exp_of_ne_zero R_mem (by simp [R, W_ne])
    have h_const (z : V) : W (x + x, z + z) = R 0 * W (x, z) ^ 4 :=
      (div_eq_iff (pow_ne_zero 4 (W_ne _))).1 (by simpa using R_eq z)
    -- Differentiate both sides of `h_const` at `y`.
    have h_left : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • P (x + x, y + y)) y := by
      have h_add : HasFDerivAt (fun z : V ↦ z + z) (.id ℂ V + .id ℂ V : V →L[ℂ] V) y :=
        (hasFDerivAt_id y).add (hasFDerivAt_id y)
      refine ((hP (x + x) (y + y)).comp y (f := fun z : V ↦ z + z) h_add).congr_fderiv ?_
      ext v
      simp [two_mul, add_mul]
    have h_right : HasFDerivAt (fun z : V ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • (P (x, y) + P (x, y))) y := by
      simp only [h_const]
      refine (((hP x y).pow 4).const_mul (R 0)).congr_fderiv ?_
      ext v
      simp
      ring
    exact smul_right_injective _ (mul_ne_zero two_ne_zero (W_ne _)) (h_left.unique h_right)
  -- A map that is differentiable at `0` and commutes with doubling is linear.
  have P_lin : ∀ u : V × V, P u = fderiv ℂ P 0 u :=
    eq_fderiv_of_double P (by fun_prop (disch := simp [W_ne])) P_double
  exact ⟨fderiv ℂ P 0, fun x y ↦ by simpa only [← P_lin] using hP x y⟩

/-- Let `W` have no zero and a linear logarithmic derivative `T` in the second variable. A function
`g` without zero, differentiable at `0`, with
`g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)` has constant logarithmic derivative. -/
lemma New.exists_const_logDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : V × V → ℂ} {T : V × V →L[ℂ] V →L[ℂ] ℂ} {g : V → ℂ} {l : V} (W_ne : ∀ u : V × V, W u ≠ 0)
    (hT : ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y)
    (g_ne : ∀ z : V, g z ≠ 0) (g_diff : DifferentiableAt ℂ g 0)
    (h_eq : ∀ x y : V, g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)) :
    ∃ a : V →L[ℂ] ℂ, ∀ z : V, HasFDerivAt g (g z • a) z := by
  refine ⟨(g 0)⁻¹ • fderiv ℂ g 0 - T (l, 0), fun z ↦ ?_⟩
  -- Write `z = x + x` and differentiate `y ↦ g (x + y)` at `y = x`: the logarithmic derivative is
  -- `T (x, x) - T (l + x, x) + g' 0 / g 0`.
  obtain ⟨x, rfl⟩ : ∃ x : V, z = x + x := ⟨(2⁻¹ : ℂ) • z, by simp [← two_smul ℂ, smul_smul]⟩
  refine (hasFDerivAt_comp_add_left x).1 ?_
  have g_add (y : V) : g (x + y) = g x ^ 2 * (W (x, y) * (W (l + x, y) * g (x - y))⁻¹) := by
    field_simp [W_ne, g_ne]
    linear_combination h_eq x y
  have g_sub : HasFDerivAt (fun y : V ↦ g (x - y)) (-fderiv ℂ g 0) x := by
    have g_zero : HasFDerivAt g (fderiv ℂ g 0) (x - x) := by
      simpa only [sub_self] using g_diff.hasFDerivAt
    simpa [Function.comp_def] using g_zero.comp x ((hasFDerivAt_id x).const_sub x)
  have T_add : T (l + x, x) = T (l, 0) + T (x, x) := by simp [← map_add]
  have h_inv := (hasDerivAt_inv (mul_ne_zero (W_ne _) (g_ne _))).comp_hasFDerivAt x
    ((hT (l + x) x).mul g_sub)
  simp only [g_add]
  refine (((hT x x).mul h_inv).const_mul (g x ^ 2)).congr_fderiv ?_
  ext v
  simp [T_add]
  field [W_ne, g_ne]

/-- Let `σ` have no zero, satisfy `σ (2l) = σ l ^ 4 * exp (q l l)` on `L` for a bilinear form `q`,
and have the factor of automorphy `exp (B l z) * σ l / σ 0`, with `Re B` symmetric. Then `B` and
`l ↦ σ l / σ 0 / exp (B l l / 2)` are Appell–Humbert data. -/
lemma New.isAppellHumbert_of_double_eq {V : Type*} [FinComplexSpace V] {L : Submodule ℤ V}
    {σ : V → ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ} {B : RealComplexForm V} (σ_ne : ∀ z : V, σ z ≠ 0)
    (σ_double : ∀ l ∈ L, σ (l + l) = σ l ^ 4 * exp (q l l))
    (σ_add : ∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0)
    (hB_symm : ∀ u v : V, (B u v).re = (B v u).re) :
    IsAppellHumbert (L := L) B fun l : V ↦ σ l / σ 0 / exp (B l l / 2) := by
  have exp_half (z : ℂ) : exp z = exp (z / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  refine ⟨hB_symm, fun l hl ↦ ?_, fun l _ m hm ↦ ?_⟩
  · -- Compare the two formulas for `σ (2m)` at `m = 0`, `2l` and `l`, and eliminate `exp (q l l)`.
    have h_sq (m : V) (hm : m ∈ L) : σ m ^ 2 * σ 0 * exp (q m m) = exp (B m m) := by
      have h_two : σ m ^ 4 * exp (q m m) = σ m * exp (B m m) * σ m / σ 0 :=
        (σ_double m hm).symm.trans (σ_add m hm m)
      field_simp [σ_ne] at h_two
      linear_combination h_two
    have h_zero : σ 0 ^ 3 = 1 := by simpa [pow_succ] using h_sq 0 L.zero_mem
    have h_double : σ l ^ 8 * σ 0 * exp (q l l) ^ 6 = exp (B l l) ^ 4 := by
      have h_sq_double := h_sq (l + l) (L.add_mem hl hl)
      simp only [σ_double l hl, map_add, _root_.add_apply, exp_add] at h_sq_double
      linear_combination h_sq_double
    have h_four : σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4 := by
      refine mul_right_cancel₀ (pow_ne_zero 4 (exp_ne_zero (B l l))) ?_
      calc σ l ^ 4 * exp (B l l) ^ 4
          = σ l ^ 4 * (σ l ^ 8 * σ 0 * exp (q l l) ^ 6) * (σ 0 ^ 3) ^ 3 := by
            rw [h_double, h_zero, one_pow, mul_one]
        _ = (σ l ^ 2 * σ 0 * exp (q l l)) ^ 6 * σ 0 ^ 4 := by ring
        _ = exp (B l l) ^ 2 * σ 0 ^ 4 * exp (B l l) ^ 4 := by
            rw [h_sq l hl]
            ring
    refine norm_eq_one_of_pow_eq_one ?_ four_ne_zero
    rw [div_pow, div_pow, h_four, exp_half (B l l)]
    field_simp [σ_ne]
  · have h_form : Real.pi * I * B.riemannForm m l = (B m l - B l m) / 2 := by
      apply Complex.ext
      · simp [hB_symm m l]
      · simp [riemannForm_def, -ofReal_div, fieldEq]
    rw [h_form, σ_add m hm l, exp_half (B m l)]
    simp only [map_add, _root_.add_apply, add_div, sub_div, exp_add, exp_sub]
    field_simp [σ_ne]

/-- Let `e : V → G` be additive and zero on the lattice `L`. Let `Φ x x = 1`, with `Φ (e z) ∘ e` not
zero near `z` and `(Φ (e 0) / Φ (e z)) ∘ e` analytic at `z`. Let `C` have no zero, with `C 0 0 = 1`,
and let `C (e x) (e y)`, times `Φ` at `x - y` and `x + y` over `Φ²` at `x` and `y`, be analytic at
each `(a, b)`. Then some `σ` without zero, with `σ * Φ (e z) ∘ e` analytic at `z`, has a factor
of automorphy given by Appell–Humbert data. -/
lemma New.exists_isAppellHumbert_of_analyticAt {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {G : Type*} [AddGroup G] {e : V →+ G}
    (hL : ∀ l ∈ L, e l = 0) {Φ C : G → G → ℂ} (Φ_self : ∀ x : G, Φ x x = 1)
    (Φ_ne : ∀ z : V, ∀ᶠ w : V in nhds z, Φ (e z) (e w) ≠ 0)
    (Φ_an : ∀ z : V, AnalyticAt ℂ (fun w : V ↦ Φ (e 0) (e w) / Φ (e z) (e w)) z)
    (C_zero : C 0 0 = 1) (C_ne : ∀ x y : G, C x y ≠ 0)
    (C_an : ∀ a b : V, AnalyticAt ℂ (fun ((x, y) : V × V) ↦
      C (e x) (e y) * Φ (e (a - b)) (e (x - y)) * Φ (e (a + b)) (e (x + y)) /
        (Φ (e a) (e x) * Φ (e b) (e y)) ^ 2) (a, b)) :
    ∃ (σ : V → ℂ) (B : RealComplexForm V),
      (∀ z : V, σ z ≠ 0) ∧
      (∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ (e z) (e w)) z) ∧
      (∀ l ∈ L, ∀ z : V, σ (z + l) = σ z * exp (B l z) * σ l / σ 0) ∧
      IsAppellHumbert (L := L) B fun l : V ↦ σ l / σ 0 / exp (B l l / 2) := by
  -- The diagonal of `C_an` gives `σ`, a solution of the doubling equation.
  obtain ⟨σ, q, σ_ne, σ_an, σ_double⟩ : ∃ (σ : V → ℂ) (q : V →L[ℂ] V →L[ℂ] ℂ),
      (∀ z : V, σ z ≠ 0) ∧ (∀ z : V, AnalyticAt ℂ (fun w : V ↦ σ w * Φ (e z) (e w)) z) ∧
      ∀ z : V, σ (z + z) = σ z ^ 4 * (exp (q z z) * C (e z) (e z)) := by
    refine exists_analyticAt_mul_double_eq (Φ := fun z w : V ↦ Φ (e z) (e w)) (Φ_self _) Φ_ne Φ_an
      (by simp [C_zero]) (fun _ ↦ C_ne _ _) fun a ↦ ?_
    refine ((C_an a a).comp₂ analyticAt_id analyticAt_id).congr (.of_forall fun x ↦ ?_)
    simp only [id, sub_self, Φ_self]
    ring
  -- `W` compares `C` with the trivialisation given by `σ`; it is entire and has no zero.
  let W : V × V → ℂ := fun (x, y) ↦ (σ x * σ y) ^ 2 * C (e x) (e y) / σ (x - y) / σ (x + y)
  have W_ne (u : V × V) : W u ≠ 0 := by simp [W, σ_ne, C_ne]
  have W_an : ∀ u : V × V, AnalyticAt ℂ W u := by
    rintro ⟨a, b⟩
    -- `W` is the function of `C_an` times `(σ * Φ)²` at `x` and `y`, divided by `σ * Φ` at `x - y`
    -- and `x + y`: the factors `Φ`, which are not zero near `(a, b)`, cancel.
    have h_num : AnalyticAt ℂ
        (fun (x, y) ↦ (σ x * Φ (e a) (e x) * (σ y * Φ (e b) (e y))) ^ 2) (a, b) :=
      (((σ_an a).comp_of_eq analyticAt_fst rfl).mul ((σ_an b).comp_of_eq analyticAt_snd rfl)).pow 2
    have h_den : AnalyticAt ℂ (fun (x, y) ↦ σ (x - y) * Φ (e (a - b)) (e (x - y)) *
        (σ (x + y) * Φ (e (a + b)) (e (x + y)))) (a, b) :=
      ((σ_an (a - b)).comp_of_eq (analyticAt_fst.sub analyticAt_snd) rfl).mul
        ((σ_an (a + b)).comp_of_eq (analyticAt_fst.add analyticAt_snd) rfl)
    refine (((C_an a b).mul h_num).div h_den (by simp [σ_ne, Φ_self])).congr ?_
    filter_upwards [(C_an a b).continuousAt.eventually_ne (y := 0) (by simp [Φ_self, C_ne])]
    simp +contextual [W, fieldEq]
  -- By `σ_double` and the parallelogram identity for `q`, the quotient `W (2x, 2y) / W (x, y) ^ 4`
  -- depends only on `e x` and `e y`.
  obtain ⟨T, hT⟩ : ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y : V, HasFDerivAt (fun z : V ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
    refine exists_linear_logDeriv_of_periodic (L := L) W_ne W_an fun x y l hl ↦ ?_
    simp [W, add_add_add_comm x x, add_sub_add_comm, σ_double, hL l hl, exp_add, exp_sub]
    field [σ_ne, C_ne]
  -- The factor of automorphy `σ (l + ·) / σ` has constant logarithmic derivative.
  have h_log (l : L) : ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w : V ↦ σ (l + w) / σ w) ((σ (l + z) / σ z) • a) z := by
    obtain ⟨l, hl⟩ := l
    -- The factors `Φ` cancel in the quotient, so it is analytic.
    have h_an : AnalyticAt ℂ (fun w : V ↦ σ (l + w) / σ w) 0 :=
      (((σ_an (l + 0)).comp (by fun_prop)).div (σ_an 0) (by simp [σ_ne, Φ_self])).congr
        ((Φ_ne 0).mono (by simp +contextual [hL l hl, mul_div_mul_right]))
    refine exists_const_logDeriv (l := l) W_ne hT (by simp [σ_ne]) h_an.differentiableAt
      fun x y ↦ ?_
    simp [W, add_assoc, add_sub_assoc, hL l hl]
    field [σ_ne]
  obtain ⟨B, σ_add, hB_symm⟩ := exists_factor_of_automorphy (L := L) σ_ne h_log
  have σ_double_mem (l : V) (hl : l ∈ L) : σ (l + l) = σ l ^ 4 * exp (q l l) := by
    rw [σ_double, hL l hl, C_zero, mul_one]
  exact ⟨σ, B, σ_ne, σ_an, σ_add, isAppellHumbert_of_double_eq σ_ne σ_double_mem σ_add hB_symm⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.LieExponential
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsAbelianSchemeObjOverSchemePullback _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPosRiemannComplexHermitianForm _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAppellHumbert_hermitianForm
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.Variety.IsPullbackVia _root_.GRHReadable.New.Variety.atPoint_zero _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponential of compact commutative Lie groups and uniformisation of abelian varieties

The complex points `New.ComplexPoint A` of a scheme `A` over ℂ carry the classical topology. Here
`A` is an object of `Over (Spec ℂ)`, and a point is a morphism from `Spec ℂ` over it. A smooth
scheme has holomorphic charts, and a projective variety has compact complex points. For an abelian
variety A with a projective embedding (`New.LineBundle.IsProjEmbedding`), the group A(ℂ) is
therefore compact and commutative with a holomorphic chart at 0. An exponential map exists for any
such group, and it gives a uniformisation of A by ℂᵈ, where d is the dimension of A.

## Main definitions and results

* `New.exists_lie_exponential` constructs the exponential map of a compact commutative group with a
  chart at `0` in which addition is complex analytic. The value at `v` is a limit of `n • ψ (v / n)`
  along an ultrafilter on `ℕ`, which exists by compactness; no differential equation is solved.
* `New.exists_holomorphic_chart`: a smooth scheme has a holomorphic chart at every complex point.
* `New.LineBundle.IsProjEmbedding.compactSpace_complexPoint`: the complex points of a projective
  variety are compact.
* `New.LineBundle.IsProjEmbedding.nonempty_uniformisation`: an abelian variety of dimension d is
  uniformised by ℂᵈ.

Notions from other files:
* `New.IsFullRankLattice L`: the `ℤ`-submodule `L` of `V` is discrete and spans `V` over `ℝ`. Here
  `V` is a `FinComplexSpace`, that is, a finite-dimensional complex normed space.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.Uniformisation`: a surjective homomorphism from a complex vector space V to the complex
  points of A, with kernel a lattice, holomorphic and immersive, through which homomorphisms
  holomorphic at 0 factor ℂ-linearly.
* `New.LineBundle.IsProjEmbedding`: The linear system N embeds the proper scheme X in projective
  space: points in one chart with the same affine coordinates and the same base point are equal.
* `New.HasGermAt`: For each open U of X containing φ(w₀) and each f regular on U: φ(w) lies in U for
  w near w₀, and the function f∘φ satisfies Q. `New.HolomorphicAt` is the case where Q is
  analyticity at w₀.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

/-! ## The exponential map of a compact commutative complex Lie group -/

section LieExponential

open _root_.Filter _root_.Topology _root_.Submodule _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.tangentConeAt _root_.Ultrafilter

/-- Let `φ : G → V` be a chart at `0` of a commutative group `G` with inverse `ψ`: `ψ 0 = 0` and
`φ ∘ ψ = id` near `0`. If addition read in the chart, `(v, w) ↦ φ (ψ v + ψ w)`, is analytic at `0`,
then its strict derivative at `0` is `(v, w) ↦ v + w`: on each axis the map is `φ ∘ ψ`. -/
lemma New.hasStrictFDerivAt_chart_add {G V : Type*} [AddCommGroup G] [FinComplexSpace V] {φ : G → V}
    {ψ : V → G} (ψ_zero : ψ 0 = 0) (h_right : φ ∘ ψ =ᶠ[𝓝 0] id)
    (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) :
    HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) (ContinuousLinearMap.coprod 1 1)
      0 := by
  -- Along an axis `i` of `V × V` the map is `φ ∘ ψ`, the identity near `0`.
  have on_axis (i : V →L[ℂ] V × V) (hi : ∀ w : V, ψ (i w).1 + ψ (i w).2 = ψ w) :
      (fderiv ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0).comp i = ContinuousLinearMap.id ℂ V := by
    have h_eq_id : (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) ∘ i =ᶠ[𝓝 0] id := by
      filter_upwards [h_right] with w hw
      simpa [hi] using hw
    have h_deriv : HasFDerivAt (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (fderiv ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) (i 0) := by
      simpa using h_add.differentiableAt.hasFDerivAt
    exact (h_deriv.comp 0 i.hasFDerivAt).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq h_eq_id)
  refine h_add.hasStrictFDerivAt.congr_fderiv ?_
  ext1
  · simpa [ContinuousLinearMap.one_def] using on_axis (.inl ℂ V V) (by simp [ψ_zero])
  · simpa [ContinuousLinearMap.one_def] using on_axis (.inr ℂ V V) (by simp [ψ_zero])

/-- Multiples in a chart: as long as `n • b` is small, `n • ψ b` stays in the set `C` on which `ψ`
inverts `φ`, and its coordinate is `n • b` up to a relative error `ε`. Here `φ 0 = 0`, `ψ 0 = 0`,
addition read in the chart stays in `C` near `0`, and its strict derivative at `0` is addition. -/
lemma New.exists_chart_nsmul_approx {G V : Type*} [AddCommGroup G] [FinComplexSpace V] {φ : G → V}
    {ψ : V → G} (h0 : φ 0 = 0) (ψ_zero : ψ 0 = 0) {C : Set G} (zero_mem : 0 ∈ C)
    (hC : ∀ x ∈ C, ψ (φ x) = x) (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ (b : V) (n : ℕ),
      (1 + ε) * ‖(n : ℝ) • b‖ < r →
      ‖φ (n • ψ b) - (n : ℝ) • b‖ ≤ ε * ‖(n : ℝ) • b‖ ∧ n • ψ b ∈ C := by
  -- Strict differentiability of addition in the chart, between `(φ x, b)` and `(φ x, 0)`.
  obtain ⟨r, r_pos, hr⟩ := Metric.eventually_nhds_iff.mp ((add_deriv.isLittleO.def hε).and
    (continuousAt_fst add_mem_C))
  -- One step: for `x ∈ C` with `φ x` and `b` small, adding `ψ b` adds `b` to `φ x` up to
  -- `ε * ‖b‖`.
  have step {x : G} {b : V} (hx : x ∈ C) (h_small : ‖φ x‖ + ‖b‖ < r) :
      ‖φ (x + ψ b) - φ x - b‖ ≤ ε * ‖b‖ ∧ x + ψ b ∈ C := by
    have near : dist (((φ x, b), φ x, 0) : (V × V) × V × V) 0 < r := by
      grind [dist_zero_right, Prod.norm_mk, norm_zero, norm_nonneg]
    simpa [ψ_zero, hC x hx] using hr near
  -- Adding up `n` steps, the errors `ε * ‖b‖` sum to `ε * ‖n • b‖`.
  refine ⟨r, r_pos, fun b n hn ↦ ?_⟩
  induction n with
    | zero => simp [h0, zero_mem]
    | succ n ih =>
      have norm_succ : ‖((n + 1 : ℕ) : ℝ) • b‖ = ‖(n : ℝ) • b‖ + ‖b‖ := by
        simp [add_smul, SameRay.norm_add]
      rw [norm_succ] at hn ⊢
      have εb_nonneg : 0 ≤ ε * ‖b‖ := by positivity
      obtain ⟨approx, mem⟩ := ih (by linarith [norm_nonneg b])
      have h_small : ‖φ (n • ψ b)‖ + ‖b‖ < r := by
        linarith [norm_le_norm_sub_add (φ (n • ψ b)) ((n : ℝ) • b)]
      obtain ⟨approx_step, mem_step⟩ := step mem h_small
      rw [succ_nsmul]
      refine ⟨?_, mem_step⟩
      calc
        _ = ‖(φ (n • ψ b) - (n : ℝ) • b) + (φ (n • ψ b + ψ b) - φ (n • ψ b) - b)‖ := by
          rw [Nat.cast_succ, add_smul, one_smul]
          abel_nf
        _ ≤ ε * ‖(n : ℝ) • b‖ + ε * ‖b‖ := norm_add_le_of_le approx approx_step
        _ = ε * (‖(n : ℝ) • b‖ + ‖b‖) := by ring

/-- Let `e : V →+ G` be a homomorphism from a finite-dimensional complex space to a compact group
that maps neighbourhoods of `0` onto neighbourhoods of `0` and has `0` as an isolated zero. Then its
kernel is a full-rank lattice in `V`. -/
lemma New.isFullRankLattice_ker_of_isolated {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FinComplexSpace V] (e : V →+ G)
    (isolated : ∀ᶠ v : V in 𝓝[≠] 0, e v ≠ 0) (e_open : 𝓝 (0 : G) ≤ Filter.map e (𝓝 0)) :
    IsFullRankLattice e.ker.toIntSubmodule := by
  have discrete : DiscreteTopology e.ker.toIntSubmodule :=
    discreteTopology_of_isOpen_singleton_zero ((isOpen_singleton_iff_punctured_nhds _).mpr
      (nhds_ne_subtype_eq_bot_iff.mpr (inf_principal_eq_bot.mpr isolated)))
  -- The kernel spans `V`. Otherwise a real form `l` kills the kernel and `l v ≠ 0` for some `v`.
  -- By compactness some `n • e v`, `n ≥ 1`, is so near `0` that it is `e b` with `|l b| < |l v|`;
  -- but `b - n • v` is in the kernel, so `l b = n * l v`.
  refine { toDiscreteTopology := discrete
           span_top := eq_top_iff'.mpr fun v ↦ by_contra fun hv ↦ ?_ }
  obtain ⟨l, lv_ne, l_ker⟩ := exists_le_ker_of_notMem hv
  have small : {b : V | |l b| < |l v|} ∈ 𝓝 (0 : V) :=
    l.toContinuousLinearMap.cont.abs.continuousAt (gt_mem_nhds (by simpa using lv_ne))
  have often : ∃ᶠ n : ℕ in atTop, n • e v ∈ e '' {b : V | |l b| < |l v|} :=
    (mapClusterPt_zero_atTop_nsmul (e v)).frequently (e_open (image_mem_map small))
  obtain ⟨n, ⟨b, lb_lt, eb_eq⟩, n_ge⟩ := (often.and_eventually (eventually_ge_atTop 1)).exists
  have h_ker : b - n • v ∈ (toIntSubmodule e.ker : Set V) := by simp [eb_eq]
  have lb_eq : l b = l (n • v) := l.sub_mem_ker_iff.mp (l_ker (subset_span h_ker))
  have hn_lt_one : n < 1 := by simpa [lb_eq, lv_ne] using lb_lt
  exact n_ge.not_gt hn_lt_one

lemma tendsto_norm_natCast_hyperfilter :
    Tendsto (fun n : ℕ ↦ ‖(n : ℝ)‖) (hyperfilter ℕ) atTop :=
  tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_iff.mpr Nat.hyperfilter_le_atTop)

/-- For a map `ψ : V → G`, `x` is an exponential limit of `v` when some sequence `b` has
`n • b n → v` and `n • ψ (b n) → x`, both along the hyperfilter of `ℕ`. -/
def New.IsExpLimit {G V : Type*} [AddCommGroup G] [TopologicalSpace G] [FinComplexSpace V]
    (ψ : V → G) (v : V) (x : G) : Prop :=
  ∃ b : ℕ → V, Tendsto (fun n : ℕ ↦ (n : ℝ) • b n) (hyperfilter ℕ) (𝓝 v) ∧
    Tendsto (fun n : ℕ ↦ n • ψ (b n)) (hyperfilter ℕ) (𝓝 x)

/-- Exponential limits add. Let `ψ` invert `φ` on `C`, with `φ 0 = 0`, `ψ 0 = 0`, addition read in
the chart staying in `C` near `0` and having strict derivative `(v, w) ↦ v + w` at `0`. If `x` is an
exponential limit of `v` and `y` one of `w`, then `x + y` is one of `v + w`. -/
lemma New.isExpLimit_add {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (ψ_zero : ψ 0 = 0) {C : Set G} (hC_inv : ∀ x ∈ C, ψ (φ x) = x)
    (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {v w : V} {x y : G} (hx : IsExpLimit ψ v x) (hy : IsExpLimit ψ w y) :
    IsExpLimit ψ (v + w) (x + y) := by
  obtain ⟨b, hb, hb_lim⟩ := hx
  obtain ⟨c, hc, hc_lim⟩ := hy
  -- As `n • b n` and `n • c n` converge, `b n` and `c n` tend to `0`.
  have bc_zero : Tendsto (fun n : ℕ ↦ (b n, c n)) (hyperfilter ℕ) (𝓝 0) :=
    (lim_zero _ tendsto_norm_natCast_hyperfilter hb).prodMk_nhds
      (lim_zero _ tendsto_norm_natCast_hyperfilter hc)
  refine ⟨fun n ↦ φ (ψ (b n) + ψ (c n)), ?_, (hb_lim.add hc_lim).congr' ?_⟩
  · -- `n • φ (ψ (b n) + ψ (c n))` is a difference quotient of addition in the chart, so it tends
    -- to the derivative at `(v, w)`, which is `v + w` (`HasFDerivWithinAt.lim`).
    simpa [ψ_zero, h0] using
      (hasFDerivWithinAt_univ.mpr (add_deriv.hasFDerivAt.restrictScalars ℝ)).lim bc_zero univ_mem
        (hb.prodMk_nhds hc)
  · filter_upwards [bc_zero add_mem_C] with n hn
    rw [hC_inv _ hn, smul_add]

/-- The main estimate. Let `C` be a closed set containing `0` on which `ψ` inverts `φ` and `φ` is
continuous, with `φ 0 = 0`, `ψ 0 = 0`, addition read in the chart staying in `C` near `0` and having
strict derivative `(v, w) ↦ v + w` at `0`. If `x` is an exponential limit of a small `v`, then `x`
lies in the chart and `φ x = v` up to a relative error `ε`. -/
lemma New.eventually_norm_sub_le_of_isExpLimit {G V : Type*} [AddCommGroup G]
    [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (ψ_zero : ψ 0 = 0) {C : Set G} (zero_mem : (0 : G) ∈ C) (C_closed : IsClosed C)
    (hC_inv : ∀ x ∈ C, ψ (φ x) = x) (hC_cont : ∀ x ∈ C, ContinuousAt φ x)
    (add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C)
    (add_deriv :
      HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
        (ContinuousLinearMap.coprod 1 1) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : V in 𝓝 0, ∀ {x : G}, IsExpLimit ψ v x → ψ (φ x) = x ∧ ‖φ x - v‖ ≤ ε * ‖v‖ := by
  obtain ⟨r, r_pos, multiples⟩ :=
    exists_chart_nsmul_approx h0 ψ_zero zero_mem hC_inv add_mem_C add_deriv hε
  -- Pass to the limit along the ultrafilter: `C` is closed and `φ` is continuous on it.
  have small : ∀ᶠ v : V in 𝓝 0, (1 + ε) * ‖v‖ < r :=
    (tendsto_norm_zero.const_mul _).eventually_lt_const (by simpa using r_pos)
  filter_upwards [small.eventually_nhds] with v hv x ⟨b, hb, hx⟩
  have near : ∀ᶠ n : ℕ in hyperfilter ℕ, (1 + ε) * ‖(n : ℝ) • b n‖ < r := hb.eventually hv
  have x_mem : x ∈ C :=
    C_closed.mem_of_tendsto hx (near.mono fun n hn ↦ (multiples _ n hn).right)
  have hφ_lim : Tendsto (fun n : ℕ ↦ φ (n • ψ (b n))) (hyperfilter ℕ) (𝓝 (φ x)) :=
    (hC_cont x x_mem).tendsto.comp hx
  have h_est : ‖φ x - v‖ ≤ ε * ‖v‖ :=
    le_of_tendsto_of_tendsto (hφ_lim.sub hb).norm (hb.norm.const_mul ε)
      (near.mono fun n hn ↦ (multiples _ n hn).left)
  exact ⟨hC_inv x x_mem, h_est⟩

/-- A homomorphism `e : V →+ G` read in the chart is analytic at `0`. Here addition read in the
chart is analytic at `0`, `φ 0 = 0`, `e` stays in the chart near `0` (`ψ (φ (e v)) = e v`), and
`φ ∘ e` has derivative the identity at `0`. -/
lemma New.analyticAt_chart_comp_of_hasFDerivAt {G V : Type*} [AddCommGroup G]
    [FinComplexSpace V] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) (e : V →+ G)
    (e_chart : ∀ᶠ v : V in 𝓝 0, ψ (φ (e v)) = e v)
    (e_deriv : HasFDerivAt (φ ∘ e) (ContinuousLinearMap.id ℂ V) 0) :
    AnalyticAt ℂ (φ ∘ e) 0 := by
  -- `φ ∘ e` is differentiable at every `x` near `0`, as `φ (e (x + y))` is the sum in the chart
  -- of `φ (e x)` and `φ (e y)`.
  have φe_tendsto : Tendsto (φ ∘ e) (𝓝 0) (𝓝 0) := by
    simpa [h0] using e_deriv.continuousAt.tendsto
  have add_analytic : ∀ᶠ p : V × V in 𝓝 (0, 0),
      AnalyticAt ℂ (fun q : V × V ↦ φ (ψ q.1 + ψ q.2)) (φ (e p.1), φ (e p.2)) :=
    (φe_tendsto.prodMap_nhds φe_tendsto).eventually h_add.eventually_analyticAt
  refine analyticAt_of_eventually_differentiableAt ?_
  filter_upwards [add_analytic.curry_nhds, e_chart] with x hx ψφx
  have sum_diff : DifferentiableAt ℂ ((fun w ↦ φ (ψ (φ (e x)) + ψ w)) ∘ φ ∘ e) 0 :=
    hx.self_of_nhds.curry_right.differentiableAt.comp 0 e_deriv.differentiableAt
  have h_shift_eq : (fun y : V ↦ (φ ∘ e) (x + y)) =ᶠ[𝓝 0]
      (fun w ↦ φ (ψ (φ (e x)) + ψ w)) ∘ φ ∘ e := by
    filter_upwards [e_chart] with y ψφy
    simp [ψφx, ψφy]
  simpa using (differentiableAt_comp_add_left (f := φ ∘ e) x).mp
    (sum_diff.congr_of_eventuallyEq h_shift_eq)

/-- The universal property of exponential limits. Let `ψ` invert `φ` near `0`, with `φ 0 = 0`. For a
homomorphism `γ : P →+ G`, continuous at `0` and with `φ ∘ γ` differentiable at `0`, `γ z` is an
exponential limit of `F z`, where `F` is the derivative of `φ ∘ γ` at `0`. -/
lemma New.isExpLimit_fderiv_apply {G V P : Type*} [AddCommGroup G] [TopologicalSpace G]
    [FinComplexSpace V] [FinComplexSpace P] {φ : G → V} {ψ : V → G} (h0 : φ 0 = 0)
    (h_left : ∀ᶠ x : G in 𝓝 0, ψ (φ x) = x) (γ : P →+ G) (γ_cont : ContinuousAt γ 0)
    (γ_diff : DifferentiableAt ℂ (φ ∘ γ) 0) (z : P) :
    IsExpLimit ψ (fderiv ℂ (φ ∘ γ) 0 z) (γ z) := by
  -- The difference quotients of `φ ∘ γ` at `0` in the direction `z` tend to `F z`.
  refine ⟨_, (γ_diff.hasFDerivAt.restrictScalars ℝ).lim z tendsto_norm_natCast_hyperfilter,
    EventuallyEq.tendsto ?_⟩
  have near : ∀ᶠ n : ℕ in hyperfilter ℕ, ψ (φ (γ (‖(n : ℝ)‖⁻¹ • z))) = γ (‖(n : ℝ)‖⁻¹ • z) :=
    (tendsto_norm_natCast_hyperfilter.inv_tendsto_atTop.zero_smul_const z).eventually
      (γ_cont.eventually (by rwa [map_zero]))
  filter_upwards [near, tendsto_norm_natCast_hyperfilter.eventually_ne_atTop 0] with n ψφγ n_ne
  -- For `n ≠ 0`, `n • ψ (φ (γ (n⁻¹ • z))) = n • γ (n⁻¹ • z) = γ (n • n⁻¹ • z) = γ z`.
  simp_all [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]

/-- The exponential map. Let `G` be a compact commutative topological group and `φ : G → V` a chart
at `0`: `φ 0 = 0`, and `φ`, `ψ` are inverse to each other near `0`, with `φ` continuous near `0` and
`ψ` at `0`. Let addition be analytic in the chart. Then some homomorphism `e : V → G` has (a) a
lattice as kernel; (b) `ψ ∘ φ ∘ e = e` near `0`, and `φ ∘ e` analytic at `0` with derivative the
identity; (c) image of finite index; (d) every homomorphism `γ` from a finite-dimensional complex
normed space, continuous at `0` and differentiable at `0` in the chart, is `e ∘ F` for a continuous
linear `F`. -/
lemma New.exists_lie_exponential {G V : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [FinComplexSpace V] {φ : G → V} {ψ : V → G}
    (h0 : φ 0 = 0) (h_left : ∀ᶠ x : G in 𝓝 0, ψ (φ x) = x)
    (hφ_cont : ∀ᶠ x : G in 𝓝 0, ContinuousAt φ x) (h_right : φ ∘ ψ =ᶠ[𝓝 0] id)
    (hψ : ContinuousAt ψ 0) (h_add : AnalyticAt ℂ (fun p : V × V ↦ φ (ψ p.1 + ψ p.2)) 0) :
    ∃ e : V →+ G,
      -- (a) the kernel is a lattice
      IsFullRankLattice e.ker.toIntSubmodule ∧
      -- (b) near `0`, `e` lies in the chart, is analytic and has derivative `1`
      ψ ∘ φ ∘ e =ᶠ[𝓝 0] e ∧
      AnalyticAt ℂ (φ ∘ e) 0 ∧
      HasFDerivAt (φ ∘ e) (ContinuousLinearMap.id ℂ V) 0 ∧
      -- (c) the image has finite index
      e.range.FiniteIndex ∧
      -- (d) universal property
      ∀ {P : Type*} [FinComplexSpace P] (γ : P →+ G), ContinuousAt γ 0 →
        DifferentiableAt ℂ (φ ∘ γ) 0 → ∃ F : P →L[ℂ] V, ∀ z : P, e (F z) = γ z := by
  -- The value `e v` is the `x` with `IsExpLimit ψ v x`: a limit of `n • ψ (b n)` with
  -- `n • b n → v`, along an ultrafilter on `ℕ` (limits exist as `G` is compact). This relation
  -- is additive, and `φ x = v + o(v)` near `0`; hence it is the graph of a homomorphism `e` with
  -- derivative `1` at `0`. The rest uses the inverse function theorem and compactness.
  have ψ_zero : ψ 0 = 0 := by simpa [h0] using h_left.self_of_nhds
  -- A closed neighbourhood `C` of `0` on which `φ` is continuous with left inverse `ψ`.
  obtain ⟨C, C_nhds, C_closed, hC⟩ : ∃ C ∈ 𝓝 (0 : G),
      IsClosed C ∧ C ⊆ {x : G | ψ (φ x) = x ∧ ContinuousAt φ x} :=
    exists_mem_nhds_isClosed_subset (h_left.and hφ_cont)
  have hC_inv (x : G) (hx : x ∈ C) : ψ (φ x) = x := (hC hx).left
  have add_mem_C : ∀ᶠ p : V × V in 𝓝 0, ψ p.1 + ψ p.2 ∈ C :=
    hψ.fst'.fun_add hψ.snd' (by simpa [ψ_zero] using C_nhds)
  have add_deriv : HasStrictFDerivAt (𝕜 := ℂ) (fun p : V × V ↦ φ (ψ p.1 + ψ p.2))
      (ContinuousLinearMap.coprod 1 1) 0 :=
    hasStrictFDerivAt_chart_add ψ_zero h_right h_add
  have isExp_add {v w : V} {x y : G} (hx : IsExpLimit ψ v x) (hy : IsExpLimit ψ w y) :
      IsExpLimit ψ (v + w) (x + y) :=
    isExpLimit_add h0 ψ_zero hC_inv add_mem_C add_deriv hx hy
  have isExp_approx {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ v : V in 𝓝 0, ∀ {x : G}, IsExpLimit ψ v x → ψ (φ x) = x ∧ ‖φ x - v‖ ≤ ε * ‖v‖ :=
    eventually_norm_sub_le_of_isExpLimit h0 ψ_zero (mem_of_mem_nhds C_nhds) C_closed hC_inv
      (fun x hx ↦ (hC hx).right) add_mem_C add_deriv hε
  -- Existence: take `b n = n⁻¹ • v` and the limit of the ultrafilter in the compact group `G`.
  have h_exists (v : V) : ∃ x : G, IsExpLimit ψ v x := by
    let b (n : ℕ) : V := id (0 + (n : ℝ)⁻¹ • v) - id 0
    -- The image of the hyperfilter under `n ↦ n • ψ (b n)` converges, as `G` is compact.
    exact ⟨(Ultrafilter.map (fun n ↦ n • ψ (b n)) (hyperfilter ℕ)).lim, b,
      (hasFDerivAt_id 0).lim v tendsto_norm_natCast_hyperfilter, Ultrafilter.le_nhds_lim _⟩
  choose f hf using h_exists
  -- Uniqueness: `IsExpLimit ψ 0 y` forces `y = 0`; apply this to `y = x + f (-v)`.
  have isExp_unique {v : V} {x : G} (h : IsExpLimit ψ v x) : x = -f (-v) := by
    have h_sum : IsExpLimit ψ 0 (x + f (-v)) := by simpa using isExp_add h (hf (-v))
    obtain ⟨h_inv, h_est⟩ := (isExp_approx one_pos).self_of_nhds h_sum
    have h_φ_zero : φ (x + f (-v)) = 0 := by simpa using h_est
    rw [h_φ_zero, ψ_zero] at h_inv
    exact eq_neg_of_add_eq_zero_left h_inv.symm
  have isExp_eq {v : V} {x : G} (h : IsExpLimit ψ v x) : f v = x :=
    (isExp_unique (hf v)).trans (isExp_unique h).symm
  let e : V →+ G := .mk' f fun v w ↦ isExp_eq (isExp_add (hf v) (hf w))
  have e_chart : ∀ᶠ v : V in 𝓝 0, ψ (φ (e v)) = e v :=
    (isExp_approx one_pos).mono fun v h ↦ (h (hf v)).left
  have e_deriv : HasFDerivAt (φ ∘ e) (.id ℂ V) 0 := by
    refine .of_isLittleO (.of_bound fun ε hε ↦ ?_)
    filter_upwards [isExp_approx hε] with v h_v
    have h_est : ‖φ (e v) - v‖ ≤ ε * ‖v‖ := (h_v (hf v)).right
    simpa [h0] using h_est
  have e_analytic : AnalyticAt ℂ (φ ∘ e) 0 :=
    analyticAt_chart_comp_of_hasFDerivAt h0 h_add e e_chart e_deriv
  -- By the inverse function theorem, `e` maps neighbourhoods of `0` onto neighbourhoods of `0`.
  have e_open : 𝓝 (0 : G) ≤ map e (𝓝 0) := by
    have map_φe : map (φ ∘ e) (𝓝 0) = 𝓝 0 := by
      simpa [h0] using e_analytic.hasStrictFDerivAt.map_nhds_eq_of_surj (by simp [e_deriv.fderiv])
    calc
      𝓝 (0 : G) ≤ map ψ (𝓝 0) :=
        le_map_of_right_inverse h_left (by simpa only [h0] using hφ_cont.self_of_nhds.tendsto)
      _ = map (ψ ∘ φ ∘ e) (𝓝 0) := by rw [← Filter.map_map, map_φe]
      _ = map e (𝓝 0) := map_congr e_chart
  -- As `φ ∘ e` has an injective derivative, `0` is an isolated zero of `e`.
  have isolated : ∀ᶠ v : V in 𝓝[≠] 0, e v ≠ 0 :=
    (e_deriv.eventually_ne ⟨1, AntilipschitzWith.id⟩).mono fun _ ↦ ne_of_apply_ne φ
  -- The image is an open subgroup of a compact group, so it has finite index.
  have finite_index : e.range.FiniteIndex := finiteIndex_iff_finite_quotient.mpr
    (quotient_finite_of_isOpen _ (isOpen_of_mem_nhds _ (e_open (by simp))))
  have h_lattice : IsFullRankLattice e.ker.toIntSubmodule :=
    isFullRankLattice_ker_of_isolated e isolated e_open
  -- The universal property holds with `F` the derivative of `φ ∘ γ` at `0`.
  exact ⟨e, h_lattice, e_chart, e_analytic, e_deriv, finite_index, fun γ γ_cont γ_diff ↦
    ⟨fderiv ℂ (φ ∘ γ) 0, fun z ↦ isExp_eq (isExpLimit_fderiv_apply h0 h_left γ γ_cont γ_diff z)⟩⟩

end LieExponential

/-! ## Classical topology, charts, compactness and uniformisation -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Topology _root_.GRHReadable.New.PointFn _root_.GRHReadable.New.ProjSpace _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.Function _root_.AnalyticAt _root_.TopologicalSpace _root_.ContinuousLinearMap.HasRightInverse _root_.ContinuousLinearEquiv _root_.MvPolynomial

attribute [local instance low] Fintype.ofFinite

variable {A : Over (Spec (CommRingCat.of ℂ))} {T : Type*} {ι : Type} {d : ℕ}
  {t₀ : T} [TopologicalSpace T] {γ : T → ComplexPoint A} [Finite ι] {N : LineBundle A.left ι}

/-- The classical topology on the complex points of `A`. It is generated by the sets of points that
lie in an open `U` (`LandsIn x.1 U`) and at which a function `f : PointFn` regular on `U`
(`IsRegularOn f U`), evaluated at `ℂ` and the point, takes a value in a given open set `O`. -/
instance instTopologicalSpaceComplexPoint : TopologicalSpace (ComplexPoint A) :=
  .induced (fun x U f O ↦ IsRegularOn f U ∧ IsOpen O ∧ LandsIn x.1 U ∧ f _ x.1 ∈ O) inferInstance

/-- A family `γ` of complex points is continuous at `t₀` for the classical topology iff, for
every open `U` containing `γ t₀` and every function `f` regular on `U`, the point `γ t` lies
in `U` for `t` near `t₀` and `t ↦ f (γ t)` is continuous at `t₀`. -/
lemma continuousAt_complexPoint_iff :
    ContinuousAt γ t₀ ↔ HasGermAt (fun g : T → ℂ ↦ ContinuousAt g t₀) (fun t : T ↦ (γ t).1) t₀ := by
  -- Unfold the induced topology: `γ` is continuous at `t₀` iff, for `f` regular on `U` and `O`
  -- open, the condition "`γ t ∈ U` and `f (γ t) ∈ O`" spreads from `t₀` to a neighbourhood.
  have h_unfold : ContinuousAt γ t₀ ↔ ∀ (U : A.left.Opens) (f : PointFn A.left) (O : Set ℂ),
      f.IsRegularOn U → IsOpen O → LandsIn (γ t₀).left U → f (CommRingCat.of ℂ) (γ t₀).left ∈ O →
        f.IsRegularOn U ∧ IsOpen O ∧ (∀ᶠ t in 𝓝 t₀, LandsIn (γ t).left U) ∧
          ∀ᶠ t in 𝓝 t₀, f (CommRingCat.of ℂ) (γ t).left ∈ O := by
    simp [ContinuousAt, tendsto_pi_nhds, nhds_induced, tendsto_nhds_Prop]
  have h_germ : HasGermAt (fun g : T → ℂ ↦ ContinuousAt g t₀) (fun t : T ↦ (γ t).1) t₀ ↔
      ∀ ⦃U : A.left.Opens⦄ ⦃f : PointFn A.left⦄, f.IsRegularOn U → LandsIn (γ t₀).left U →
        (∀ᶠ t in 𝓝 t₀, LandsIn (γ t).left U) ∧
          ∀ O' : Set ℂ, f (CommRingCat.of ℂ) (γ t₀).left ∈ O' → IsOpen O' →
            ∀ᶠ t in 𝓝 t₀, f (CommRingCat.of ℂ) (γ t).left ∈ O' := by
    simp [HasGermAt, ContinuousAt, (nhds_basis_opens (_ : ℂ)).tendsto_right_iff]
  rw [h_unfold, h_germ]
  constructor
  · intro h U f hf hU
    -- The case `O = univ` says that `γ` stays in `U`.
    obtain ⟨-, -, h_lands, -⟩ := h U f Set.univ hf isOpen_univ hU (Set.mem_univ _)
    exact ⟨h_lands, fun O hO hO_open ↦ (h U f O hf hO_open hU hO).right.right.right⟩
  · intro h U f O hf hO_open hU hO
    obtain ⟨h_lands, h_mem⟩ := h hf hU
    exact ⟨hf, hO_open, h_lands, h_mem O hO hO_open⟩

/-- The zeros of an analytic map `F : ℂ^ι → ℂ^σ` near a zero `p₀` with onto derivative have an
analytic chart `c` to `ℂᵈ`, `d = #ι - #σ`, with analytic local inverse `g`. -/
lemma exists_zero_set_chart {ι σ : Type} [Finite ι] [Finite σ] {d : ℕ} {F : (ι → ℂ) → σ → ℂ}
    {p₀ : ι → ℂ} (hF : ∀ p : ι → ℂ, AnalyticAt ℂ F p) (hF0 : F p₀ = 0)
    (h_onto : Function.Surjective (fderiv ℂ F p₀)) (h_dim : Nat.card ι - Nat.card σ = d) :
    ∃ (c : (ι → ℂ) → Fin d → ℂ) (g : (Fin d → ℂ) → ι → ℂ),
      (∀ p : ι → ℂ, AnalyticAt ℂ c p) ∧
      c p₀ = 0 ∧ AnalyticAt ℂ g 0 ∧
      (∀ᶠ z : Fin d → ℂ in 𝓝 0, F (g z) = 0 ∧ c (g z) = z) ∧
      ∀ᶠ p : ι → ℂ in 𝓝 p₀, F p = 0 → g (c p) = p := by
  -- Split off the kernel of the derivative, which has dimension d: G is an isomorphism with first
  -- component dF. Its second component c completes F to a local isomorphism (F, c).
  let G₀ : (ι → ℂ) ≃L[ℂ] (σ → ℂ) × (fderiv ℂ F p₀).ker :=
    equivOfRightInverse (fderiv ℂ F p₀) (of_surjective_of_finiteDimensional h_onto).choose
      (of_surjective_of_finiteDimensional h_onto).choose_spec
  have h_rank : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((σ → ℂ) × (fderiv ℂ F p₀).ker) :=
    G₀.finrank_eq
  have h_ker_rank : Module.finrank ℂ (fderiv ℂ F p₀).ker = Module.finrank ℂ (Fin d → ℂ) := by
    simp_all
  let G : (ι → ℂ) ≃L[ℂ] (σ → ℂ) × (Fin d → ℂ) :=
    G₀.trans (.prodCongr (.refl ℂ (σ → ℂ)) (.ofFinrankEq h_ker_rank))
  let c (p : ι → ℂ) : Fin d → ℂ := (G p - G p₀).snd
  have hc (p : ι → ℂ) : AnalyticAt ℂ c p := ContDiffAt.analyticAt (by fun_prop)
  have hc0 : c p₀ = 0 := sub_self (G p₀).snd
  have hΦ : HasStrictFDerivAt (fun p : ι → ℂ ↦ (F p, c p)) G.toContinuousLinearMap p₀ :=
    (hF _).hasStrictFDerivAt.prodMk (G.hasStrictFDerivAt.sub_const _).snd
  -- By the inverse function theorem, g parametrises the zeros of F near p₀ by the value of c.
  let g (z : Fin d → ℂ) : ι → ℂ := hΦ.localInverse (fun p : ι → ℂ ↦ (F p, c p)) G p₀ (F p₀, z)
  refine ⟨c, g, hc, hc0, ?_, ?_, ?_⟩
  · show AnalyticAt ℂ g 0
    have h_inv_an : AnalyticAt ℂ (hΦ.localInverse (fun p : ι → ℂ ↦ (F p, c p)) G p₀) (F p₀, c p₀) :=
      ((hF p₀).prod (hc p₀)).contDiffAt.to_localInverse hΦ.hasFDerivAt top_ne_bot |>.analyticAt
    rw [hc0] at h_inv_an
    exact h_inv_an.curry_right
  · show ∀ᶠ (z : Fin d → ℂ) in 𝓝 0, F (g z) = 0 ∧ c (g z) = z
    have h_right : ∀ᶠ z : Fin d → ℂ in 𝓝 (c p₀), (F (g z), c (g z)) = (F p₀, z) :=
      hΦ.eventually_right_inverse.curry_nhds.self_of_nhds
    rw [hc0] at h_right
    filter_upwards [h_right] with z hz
    simpa [hF0] using hz
  · -- near `p₀`, `g` is a left inverse of `c` on the zeros of `F`
    filter_upwards [hΦ.eventually_left_inverse] with p hp hFp
    simpa [g, hF0, hFp] using hp

/-- Let `P` present `Γ(A, U)` over `Γ(Spec ℂ, V)`, the algebra map being `A.hom.appLE V U e`. At
a complex point `y` of `U`, a polynomial `q` in the generators takes the value of the polynomial
function of `q` (constants evaluated at the base point) at the coordinates of `y`. -/
lemma ofSection_aeval_eq_eval {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    (e : U ≤ A.hom ⁻¹ᵁ V) {ι σ : Type} [Finite ι] [Finite σ]
    [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (h_alg : algebraMap Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) = (A.hom.appLE V U e).hom)
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (y : ComplexPoint A) (hy : LandsIn y.left U)
    (q : P.Ring) :
    PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) y.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) y.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q) := by
  simp only [ofSection_eq hy, map_aeval, coe_eval₂Hom, MvPolynomial.eval_map]
  congr 1 with r
  -- The constants are evaluated along `A.hom`, which sends `y` to the base point.
  simpa [ofSection_eq, hy, hV1, h_alg] using ofSection_appLE A.hom e r hy

/-- Let `P` be a submersive presentation of `Γ(A, U)` over `Γ(Spec ℂ, V)` and `x` a complex point of
`U` at which each `aeval P.val q` takes the value of the polynomial function of `q` at the
coordinates of `x`. Read the relations of `P` as polynomial functions on `ℂ^ι`; their derivative at
the coordinates of `x` is onto, because the Jacobian minor of `P` is a unit. -/
lemma surjective_fderiv_relations {V : (Spec (CommRingCat.of ℂ)).Opens} {U : A.left.Opens}
    {ι σ : Type} [Finite ι] [Finite σ] [Algebra Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U)]
    (P : Algebra.SubmersivePresentation Γ(Spec (CommRingCat.of ℂ), V) Γ(A.left, U) ι σ)
    (hV1 : LandsIn (𝟙 (Spec (CommRingCat.of ℂ))) V) (x : ComplexPoint A) (hx : LandsIn x.left U)
    (h_eval : ∀ q : P.Ring, PointFn.ofSection (aeval P.val q) (CommRingCat.of ℂ) x.left =
      MvPolynomial.eval (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom q)) :
    Function.Surjective (fderiv ℂ
      (fun (p : ι → ℂ) (j : σ) ↦ MvPolynomial.eval p
        (MvPolynomial.map (evalSection (𝟙 (Spec (CommRingCat.of ℂ))) hV1).hom (P.relation j)))
      (fun i : ι ↦ PointFn.ofSection (P.val i) (CommRingCat.of ℂ) x.left)) := by
  classical
  have h_jac : IsUnit (P.aevalDifferentialEquiv : Module.End Γ(A.left, U) (σ → Γ(A.left, U))) :=
    (Module.End.isUnit_iff _).mpr P.aevalDifferentialEquiv.bijective
  have h_unit : IsUnit ((evalSection x.left hx).hom.mapMatrix (LinearMap.toMatrix'
      (P.aevalDifferentialEquiv : Module.End Γ(A.left, U) (σ → Γ(A.left, U))))) :=
    (LinearMap.isUnit_toMatrix'_iff.mpr h_jac).map (evalSection x.left hx).hom.mapMatrix
  refine (vecMul_surjective_iff_isUnit.mpr h_unit).forall.mpr fun v ↦
    ⟨∑ j, v j • Pi.single (P.map j) 1, ?_⟩
  rw [(hasFDerivAt_pi.mpr fun _ ↦ hasFDerivAt_mvPolynomial_eval ..).fderiv]
  ext
  simp [h_eval, ← ofSection_eq hx, vecMul_eq_sum, Pi.single_apply, pderiv_map]

/-- Let `φ`, `ψ` be a chart at `0` of the complex points of `A`, with `φ 0 = 0` and `ψ` holomorphic
at `0`, and let `e` be a homomorphism from `ℂᵈ` with `φ ∘ e` analytic at `0` and `ψ ∘ φ ∘ e = e`
near `0`. Then `e` is a holomorphic family of points at `0`. -/
lemma holomorphicAt_of_analyticAt_chart_comp [IsAbelianScheme A]
    {φ : ComplexPoint A → Fin d → ℂ} {ψ : (Fin d → ℂ) → ComplexPoint A} (hφ0 : φ 0 = 0)
    (hψ_hol : HolomorphicAt (fun z : Fin d → ℂ ↦ (ψ z).left) 0)
    (e : (Fin d → ℂ) →+ ComplexPoint A) (he_an : AnalyticAt ℂ (φ ∘ e) 0)
    (he_near : ψ ∘ φ ∘ e =ᶠ[𝓝 0] e) :
    HolomorphicAt (fun z : Fin d → ℂ ↦ (e z).left) 0 := by
  have hψ_hol_at : HolomorphicAt (fun w ↦ (ψ w).left) ((φ ∘ e) 0) := by simpa [hφ0] using hψ_hol
  have h_comp : HolomorphicAt (fun z ↦ (ψ (φ (e z))).left) 0 :=
    .comp (φ := fun w ↦ (ψ w).left) hψ_hol_at he_an
  intro U f hf hU
  replace he_near : ∀ᶠ z in 𝓝 0, ψ (φ (e z)) = e z := he_near
  have hU_comp : LandsIn (ψ (φ (e 0))).left U := by simpa only [he_near.self_of_nhds] using hU
  obtain ⟨h_in, h_an⟩ : (∀ᶠ z in 𝓝 0, LandsIn (ψ (φ (e z))).left U) ∧
      AnalyticAt ℂ (fun z ↦ f (CommRingCat.of ℂ) (ψ (φ (e z))).left) 0 :=
    h_comp hf hU_comp
  have h_lands_e : ∀ᶠ z in 𝓝 0, LandsIn (e z).left U := by
    filter_upwards [h_in, he_near] with z hz_in hz_eq
    rwa [hz_eq] at hz_in
  exact ⟨h_lands_e, h_an.congr (he_near.mono fun z hz ↦ by simp only [hz])⟩

end New
end GRHReadable
end


