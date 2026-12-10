-- Prove2me | Definitions.hex_f2.hex_8b.Def_GRHReadableT057
-- name    : GRHReadableT057
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:21:29.291387+00:00
-- url     : https://prove2.me/theorems/f28b1a06-e4e9-54ae-8a5c-8a11a5acb759
-- title:
--   Definitions bundle GRHReadableT057 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 39 declarations of that development: 13 definitions, 1 inductive type or structure and 25 theorems. The definitions and types are `GRHReadable.New.Variety.HasJacobianRatio`, `GRHReadable.New.Variety.IsDiagonalSymbolOn`, `GRHReadable.New.Variety.IsInducedByCoords`, `GRHReadable.New.Variety.IsLocalSymbol`, `GRHReadable.New.Variety.IsPointSum`, `GRHReadable.New.Variety.formOfExteriorPower`, `GRHReadable.New.Variety.fractionClass`, `GRHReadable.New.Variety.grothendieckSymbol`, `GRHReadable.New.Variety.pointClass`, `GRHReadable.New.Variety.projSpace`, `GRHReadable.New.Variety.scaledGraph`, `GRHReadable.New.Variety.symbolClass`, `GRHReadable.New.Variety.unimodularLocus`, `GRHReadable.New.Variety.volumeForm`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Hodge.DepthVanishing`, `Lib.Cohomology.Hodge.DiagonalClass`, `Lib.Cohomology.Hodge.FixedPointFormula`, `Lib.Cohomology.Hodge.GrothendieckSymbol`, `Lib.Cohomology.PointClass.ProjectiveSpace`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT035`, `GRHReadableT038`, `GRHReadableT039`, `GRHReadableT040` and `GRHReadableT041` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT069`, `GRHReadableT072` and `GRHReadableT073`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_a0.hex_10.Def_GRHReadableT039
import Definitions.hex_10.hex_d5.Def_GRHReadableT040
import Definitions.hex_04.hex_0d.Def_GRHReadableT041

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.DepthVanishing
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleCarrierBaseAlgCarrierObjHodgeTestAddCommGrpCatHodgeCoeff _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing of Hodge cohomology with supports below the depth, and Zariski descent

* `New.Variety.depth_vanishing`: the abstract induction on a regular sequence.
* `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular`: for a pair `c = (A, M)`, the
  cohomology of `h_c` relative to the locus `New.Variety.someUnitLocus f` where some `f i` is a unit
  vanishes below the depth of the ideal `(f)`.
* `New.Variety.hodge_vanishing_along_diagonal`: on a chart with étale coordinates `x_1, …, x_{2d}`
  and the ideal of the `x_i - x_{d+i}` (the diagonal), it vanishes in degrees below `d`.
* `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top`,
  `New.Variety.hasZariskiDescent_hodgeCoeff`: for the unit ideal it vanishes in all degrees, which
  gives Zariski descent for Hodge cohomology.

`New.Variety.H N F n` is `Ext^n(N, F)` in functors to abelian groups, `New.Variety.relFreeAb U` is
`ℤ[V] / ℤ[U]` for `U ⊆ V`, and `New.Variety.hodgeCoeff` is the coefficient functor `(A, M) ↦ ⋀_A M`.

Notions from other files:
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.reprBy`: the functor h_A = Hom(A,−) represented by the object A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.RingTheory.Sequence _root_.MvPolynomial _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.RingHom _root_.IsLocalization.Away _root_.CategoryTheory.ConcreteCategory _root_.TrivSqZeroExt _root_.IsLocalizedModule _root_.LinearMap _root_.Localization _root_.CategoryTheory.Localization _root_.Fin

namespace New.Variety

variable {A k ι : Type} [CommRing A] [CommRing k] {c : HodgeTest k} {n d : ℕ} [Fintype ι]

/-- Depth vanishing for Hodge coefficients. Let `c = (A, M)` be a pair, `f` a finite family in `A`
and `l` a weakly `A`-regular sequence in the ideal generated by the `f i`. Then the cohomology of
h_c with coefficients `⋀ M`, relative to the locus where some `f i` is a unit, vanishes in every
degree `n` less than the length of `l`. -/
lemma DepthVanishing.subsingleton_of_isWeaklyRegular {f : ι → c.baseAlg} (l : List c.baseAlg)
    (hl_le : ofList l ≤ span (Set.range f)) (hn : n < l.length)
    (h_reg : IsWeaklyRegular c.baseAlg l) :
    Subsingleton (H (relFreeAb (someUnitLocus f)) hodgeCoeff n) := by
  -- Compare with the flat `A`-algebras `B`, `A = c.baseAlg`, along `B ↦ (B, B ^ c.Index)`: the
  -- group is a product of copies of local cohomology of `A` along `(f)`, which vanishes below the
  -- depth.
  -- To treat both sites at once, use sets `S` with a family `S → (c ⟶ d)` of points of `h_c`:
  -- `L φ x s` sends `B` to the family `(x ⟶ B) → (c ⟶ φ B)` given by `s`.
  let L {C : Type 1} [Category.{0} C] (φ : C ⥤ HodgeTest k) (x : C) (s : c ⟶ φ.obj x) :
      C ⥤ Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) :=
    { obj B := ⟨x ⟶ B, φ.obj B, ↾fun t ↦ s ≫ φ.map t⟩
      map a := .mk (↾fun t ↦ t ≫ a) (φ.map a) }
  let ψ : HodgeTest k ⥤ Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) := L (𝟭 (HodgeTest k)) c (𝟙 c)
  let P : ObjectProperty (CommAlg c.baseAlg) := flatAlgebras c.baseAlg
  -- `V` is the locus where some `f i` is a unit.
  let V : Subfunctor (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor) :=
    iSup (commaUnitLocus ∘ f)
  -- The comparison `γ` along `B ↦ (B, B ^ c.Index)` reads `⋀ (B ^ c.Index)` in its standard basis,
  -- as a product of copies of `A ⊗ B`.
  let γ :
      Comparison hodgeCoeff
        (piAbFunctor fun _ ↦ moduleCoeff (asModules P.ι ⋙ tensorWith c.baseAlg _)) :=
    ⟨P.ι ⋙ restrictAlg k _ ⋙ HodgeTest.withIndex c.Index,
      fun B ↦ (AddEquiv.ulift.trans
        ((Pi.basisFun B.1 c.Index).ExteriorAlgebra.equivFun.toAddEquiv.trans
          (.piCongrRight fun _ ↦ (TensorProduct.lid c.baseAlg _).symm.toAddEquiv.trans
            (.symm .ulift)))).toAddCommGrpIso.hom,
      fun B D a ↦ by
        ext
        congrm (⟨1 ⊗ₜ $(HodgeTest.repr_withIndex_map a.1 _ ·)⟩)⟩
  let ψ' : P.FullSubcategory ⥤ Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) :=
    L γ.functor ⟨.of _ c.baseAlg, .self⟩ ⟨ofHom ⟨.id _, by tauto⟩, .id⟩
  let η : ψ' ⟶ γ.functor ⋙ ψ := .mk fun B ↦ .mk (ψ'.obj B).hom (𝟙 _)
  -- `coeffAway N a`: the coefficients `B ↦ A[1/a] ⊗ N ⊗ B` on flat algebras.
  let coeffAway (N : ModuleCat c.baseAlg) (a : c.baseAlg) : AbFunctor P.FullSubcategory :=
    moduleCoeff ((asModules P.ι ⋙ tensorWith c.baseAlg N) ⋙ tensorWith c.baseAlg (Away a))
  -- `HN n N`: cohomology of `(h_A, V)` on flat algebras with coefficients `B ↦ N ⊗ B`.
  let HN (n : ℕ) (N : ModuleCat c.baseAlg) : ModuleCat c.baseAlg := ModuleCat.of c.baseAlg
    (H (ψ' ⋙ relFreeAb V) (moduleCoeff (asModules P.ι ⋙ tensorWith c.baseAlg N)) n)
  have hasFlatBaseChange_V : HasFlatBaseChange (ψ' ⋙ relFreeAb V) :=
    -- it holds on each `ℤ[commaUnitLocus g]`, which is representable, and passes to `relFreeAb V`
    -- (`(… :)`: the term is elaborated from its arguments, then compared with the predicate)
    IsClosedClass.relFreeAb_iSup_commaUnitLocus (f := f) _
      (HasFlatBaseChange.isClosedClass.comap (restrictAlong ψ')) fun g ↦
      (HasFlatBaseChange.isClosedClass.freeAb_of_bijective _
        (bijective_pointMap_flatToAway ⟨.of .., .self⟩ g) (hasFlatBaseChange_freeAb_reprBy _) :)
  -- For the coefficients `B ↦ A[1/a] ⊗ N ⊗ B` the locus of `a` is dense: they do not change
  -- from `B` to `B[1/a]`, which represents the locus over `B`.
  have isCohomDense_unitLocus (N : ModuleCat c.baseAlg) (a : c.baseAlg) :
      IsCohomDense (coeffAway N a) ((commaUnitLocus a).whisker ψ') := by
    rintro B ⟨⟨y⟩⟩
    -- the only point of `h_A` at `B` is the structure map `A → B`
    obtain rfl : y = structureMap := by ext
    exact (Comparison.isBijective_of_repr _ (bijective_pointMap_flatToAway B _)
      (ULift.map_bijective.2 (bijective_lTensor_lTensor_toAlgHom_away (B := B.obj) N a))).eqv
  -- So `HN n N` localized at `f i` is zero, by flat base change: a power of `f i` kills each class.
  have le_radical_torsionOf (n : ℕ) (N : ModuleCat c.baseAlg) (x : HN n N) :
      span (.range f) ≤ (torsionOf c.baseAlg (HN n N) x).radical := by
    refine span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
    -- a power of `f i` kills `x` once `1 ⊗ x` vanishes in `A[1/f i] ⊗ HN n N`
    have h_ker : x ∈ ker (TensorProduct.mk c.baseAlg (Away (f i)) (HN n N) 1) := by
      have V_dense : IsCohomDense (coeffAway N (f i)) (V.whisker ψ') :=
        (isCohomDense_unitLocus N (f i)).mono fun _ ↦ le_iSup (commaUnitLocus ∘ f) i _
      -- the flat base change map out of `A[1/f i] ⊗ HN n N` is injective, and its target group
      -- vanishes
      exact (hasFlatBaseChange_V _ c.baseAlg ..).injective
        (((relFreeAb.isCohomEquiv_iff_subsingleton_rel _).1 V_dense.isCohomEquiv n).elim ..)
    exact exists_exists_eq_and.1 ((mem_ker_iff (.powers (f i))).1 h_ker)
  -- The long exact sequence of `0 → N → N → N / r → 0`, which stays exact over flat `B`.
  have isSMulRegular_HN (n : ℕ) (N : ModuleCat c.baseAlg) (r : c.baseAlg) (hr : IsSMulRegular N r)
      (ih : ∀ m < n, Subsingleton (HN m (.of _ (QuotSMulTop r N)))) : IsSMulRegular (HN n N) r :=
    -- `(… :)`: the term is elaborated from its arguments, then compared with `r • ·`
    fun y z ↦ (eq_of_tensorPush_eq (exact_lsmul_mkQ_smul_top N r) Quot.exists_rep
      (fun B ↦ B.property.rTensor_preserves_injective_linearMap _ hr) ih :)
  have HN_subsingleton : Subsingleton (HN n (.of _ c.baseAlg)) :=
    depth_vanishing HN le_radical_torsionOf isSMulRegular_HN hl_le hn _ h_reg
  -- The comparison is bijective on each `commaUnitLocus g`: both sites represent it by inverting
  -- `g`, and there the coefficient map of `γ` is an isomorphism.
  have comparison_bijective :
      γ.IsBijective (N := ψ ⋙ relFreeAb V) (N' := ψ' ⋙ relFreeAb V) (whiskerRight η _) :=
    IsClosedClass.relFreeAb_iSup_commaUnitLocus (f := f) _ (γ.isClosedClass η) fun g ↦
      -- replace the locus of `g` by the object that represents it, on pairs and on flat algebras
      ((γ.isBijective_congr (pointMap_comp _ (whiskerRight η (commaUnitLocus g).toFunctor))
          (.of_bijective
            (pointMap_bijective_of_existsUnique ((commaUnitLocus g).whisker ψ) _
              (HodgeTest.existsUnique_lift_away _ g isLocalization.1)))
          (.of_bijective (bijective_pointMap_flatToAway ⟨.of .., .self⟩ g))).2
        -- for representable functors only the coefficients at the representing objects count
        (γ.isBijective_of_repr (u := pointMap ⟨𝟙 _⟩) ⟨𝟙 _⟩
          (pointMap_id_bijective_of_fullyFaithful (𝟭 _) _)
          (.comp (AddEquiv.bijective _) (bijective_of_isIso (hodgeCoeff.map (_ ≫ _))))) :)
  have V_eq : V.whisker ψ = someUnitLocus f := by
    ext
    simp [V, Subfunctor.whisker]
    rfl
  rw [← V_eq]
  -- the group embeds into a product of copies of `HN n A`, which vanishes
  refine ⟨fun x y ↦ ?_⟩
  apply (H.pi_bijective ..).injective.comp (comparison_bijective n).injective
  exact funext fun i ↦ HN_subsingleton.elim ..

/-- Let `c = (A, M)` be a pair and `f` a finite family that generates the unit ideal of `A`. Then
the inclusion into h_c of the locus where some `f i` is a unit induces bijections on the
cohomology with coefficients `⋀ M`, in every degree. -/
lemma isCohomEquiv_someUnitLocus_of_span_eq_top {f : ι → c.baseAlg}
    (h_span : span (Set.range f) = ⊤) :
    IsCohomEquiv hodgeCoeff (freeAb.map (someUnitLocus f).ι) := by
  -- The unit ideal holds the weakly regular sequence `1, …, 1` of any length.
  refine (relFreeAb.isCohomEquiv_iff_subsingleton_rel _).2 fun n ↦ ?_
  exact DepthVanishing.subsingleton_of_isWeaklyRegular (List.replicate (n + 1) 1) (by aesop)
    (by simp) ⟨by simp⟩

/-- Let `c = (A, M)` be a pair over `k` and `x_1, …, x_{2d}` étale coordinates on `A`, that is,
the `k`-algebra map `polyEval x : k[X_1, …, X_{2d}] → A` sending `X_i` to `x_i` is étale. Then
the cohomology of h_c with coefficients `⋀ M` and supports in the common zeros of the
`x_i − x_{d+i}` vanishes in degrees below `d`. -/
lemma hodge_vanishing_along_diagonal {x : Fin (d + d) → c.baseAlg} (hx_etale : (polyEval x).Etale)
    (hn : n < d) :
    Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n) := by
  -- By `DepthVanishing.subsingleton_of_isWeaklyRegular` it suffices that the `x i - x (d + i)` form
  -- a weakly regular sequence in `c.baseAlg`.
  -- It is the image of the first `d` variables under a flat map: a linear change of variables
  -- `σ` followed by the étale map `polyEval x`.
  let σ : MvPolynomial (Fin (d + d)) k →ₐ[k] MvPolynomial (Fin (d + d)) k :=
    bind₁ (append (X ∘ castAdd d - X ∘ natAdd d) (-X ∘ natAdd d))
  -- on the variables `σ` is the involution `(u, v) ↦ (u - v, -v)` of the two halves
  have hσ_X (i : Fin (d + d)) : σ (σ (X i)) = X i := by
    -- without `-natAdd_eq_addNat` the lemma `append_right` would not apply
    induction i using Fin.addCases <;> simp [σ, -natAdd_eq_addNat]
  have hσ : Involutive σ := AlgHom.congr_fun (algHom_ext hσ_X : σ.comp σ = AlgHom.id k _)
  let algebra_σ : Algebra (MvPolynomial (Fin (d + d)) k) c.baseAlg :=
    ((polyEval x).comp σ.toRingHom).toAlgebra
  have h_flat : Module.Flat (MvPolynomial (Fin (d + d)) k) c.baseAlg :=
    Flat.comp (.of_bijective hσ.bijective) (Etale.iff_flat_and_formallyUnramified.1 hx_etale).1
  refine DepthVanishing.subsingleton_of_isWeaklyRegular _ ?_ (by simpa)
    (isWeaklyRegular_X_castAdd (k := k) d).of_flat
  simp [ofList, Set.range, algebraMap_toAlgebra, σ]

/-- Zariski descent for Hodge cohomology (`New.Variety.HasZariskiDescent`), with the pair `(A, M)`
seen through its square-zero extension `A ⊕ M`: a subfunctor that is locally everything for these
rings is dense for the coefficients `(A, M) ↦ ⋀_A M`. -/
lemma hasZariskiDescent_hodgeCoeff :
    HasZariskiDescent (HodgeTest.sqZeroExt (k := k) ⋙ forget₂ (CommAlg k) CommRingCat)
      hodgeCoeff := by
  intro Y U hU X y
  -- No maximal ideal holds all the elements whose inversion puts `y` into `U`, so finitely many
  -- of them generate the unit ideal of the square-zero extension.
  let G : Set (HodgeTest.sqZeroExt.obj X) :=
    {f | ∀ X' (g : X ⟶ X'), IsUnit (HodgeTest.sqZeroExt.map g f) → Y.map g y ∈ U.obj X'}
  have h_span : span G = ⊤ := by
    by_contra h_ne
    obtain ⟨m, hm, h_le⟩ := ne_top_iff_exists_maximal.1 h_ne
    obtain ⟨f, hf_notMem, hf_mem⟩ := hU X y m hm
    exact hf_notMem (h_le (subset_span hf_mem))
  obtain ⟨s, hs_sub, hs_span⟩ := (span_eq_top_iff_finite _).1 h_span
  -- Their first components `X.baseProj i` define a dense subfunctor `someUnitLocus` inside the
  -- preimage of `U`.
  have h_dense : IsCohomDense hodgeCoeff (someUnitLocus fun i : s ↦ X.baseProj i) := by
    refine fun _ g ↦ isCohomEquiv_someUnitLocus_of_span_eq_top ?_
    rw [← map_top (X.baseProj ≫ g.1.1).1, ← hs_span, Ideal.map_span, Set.image_eq_range]
    rfl
  exact (h_dense.mono fun X' g ⟨i, h_unit⟩ ↦
    hs_sub i.prop _ _ (isUnit_iff_isUnit_fst.2 h_unit)).isCohomEquiv

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.GrothendieckSymbol
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.freeAb end GRHReadable.New.Variety.freeAb
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
namespace GRHReadable.New.Variety.witnessed end GRHReadable.New.Variety.witnessed
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grothendieck's symbol [dT/T], cut-out loci and Hodge classes of points

Let `k` be a field (of characteristic zero for `symbolClass_succ`). Spaces are functors `X` from
`k`-algebras to sets. `New.Variety.HodgeH (relFreeAb U) d` is the Hodge cohomology of `X` relative
to a subfunctor `U`, and `New.Variety.offPoints s` is the complement of a set `s` of `k`-points;
`ComesFromPoints s K x` says that `x ∈ X(K)` is the image of some `z ∈ s`. Grothendieck's symbol
`New.Variety.symbolClass` is a class in the Hodge cohomology of affine d-space relative to the
complement of the origin. `[dg / g]` denotes its pull-back along a tuple of functions `g`.

## Main definitions and results

* `New.Variety.CutsOutLocus X P x f` says that the elements `f i` of `R` cut out the locus of
  `Spec R` where the point `x` of `X(R)` satisfies `P`.
* `New.Variety.symbolClass`: the class, given by the cocycle (v, l_1, …, l_d) ↦ det(l) · dT(v).
* `New.Variety.symbolClass_transformation`: the transformation law between the pull-backs along two
  tuples.
* `New.Variety.symbolClass_succ`: the class in degree d + 1 restricts to the product of the classes
  in degrees d and 1.
* `New.Variety.IsPointSum`: near each `z ∈ s`, a relative class is `n z • [dg / g]` for functions
  `g` that cut out `z`; `New.Variety.pointClass` is the image of a chosen class of multiplicity `1`.
* `New.Variety.IsPointSum.map_eq_smul_pointClass`, `New.Variety.IsPointSum.map_eq_sum_pointClass`:
  on a separated `X`, a class with support in a finite set `s` and multiplicities `n` maps to
  `∑ z ∈ s, n z • pointClass d z`. The proof is by excision for one point and by Mayer–Vietoris for
  several.

Notions from other files:
* `New.Variety.unimodular`: The subfunctor of affine d-space of vectors whose entries generate the
  unit ideal.
* `New.Variety.pointMap`: The map Hom(A, −) → Y given by a point y of Y(A) (Yoneda).
* `New.Variety.IsSeparatedFunctor`: X is separated: for x, y in X(A) there is an ideal J of A such
  that φ: A → B makes x and y equal exactly when φ kills J.
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.HodgeTest.sqZeroExt`: The functor sending a pair (A, M) to the square-zero extension
  A ⊕ M, as a k-algebra.
* `New.Variety.hodgeCoeff`: The functor (A, M) ↦ ⋀_A M to abelian groups, the coefficients.
* `New.Variety.EtaleChart`: A chart of X: a k-algebra R with finitely many étale coordinates and a
  point of X(R) that embeds Spec R as an open subfunctor (its image is `a.locus`).
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` and
`Lib.Cohomology.PointClass.LinearIndependence` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Functions cutting out a locus of points, and its complement

* `New.Variety.CutsOutLocus.preimage_fieldLocus_not`: the locus where `P` fails at every field point
  pulls back to the locus where `g` is a unimodular vector.
-/

/-!
## Grothendieck's symbol [dT/T] and its product formula

A point v of (A ⊕ M)^d off the origin has a witness: a linear form l ∈ A^d with value 1 on the
A-part of v (`New.Variety.jouanolouRel`). Points with several witnesses turn cocycles into relative
classes. The cocycle condition and the product formula are Laplace expansions
(`New.Variety.sum_minor_eq_mul_det`).

* `New.Variety.symbolClass_one`: in degree 1 the class is the boundary of dT/T.
-/

section GrothendieckSymbol

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.RingHom _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.exteriorPower _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.Fin _root_.Matrix.Fin _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.New.Variety.witnessed _root_.GRHReadable.New.Variety.HodgeTest _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.freeAb

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k]
  {d : ℕ} {V : HodgeTest k ⥤ Type 1} (f : V ⟶ HodgeTest.sqZeroExt ⋙ affineSpace k d)

/-! ### Witnesses and the cocycle of the symbol -/

/-- A unimodular tuple v in A ⊕ M has a witness: some l ∈ A^d (a point of affine d-space over A)
has dot product 1 with the A-part of v. Here A ⊕ M is the square-zero extension of the test `c`. -/
lemma exists_jouanolouRel_of_unimodular (c : HodgeTest k)
    (v : (HodgeTest.sqZeroExt ⋙ affineSpace k d).obj c)
    (h : v ∈ ((unimodular : Subfunctor (affineSpace k d)).whisker HodgeTest.sqZeroExt).obj c) :
    ∃ l, (v, l) ∈ (jouanolouRel (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d))).obj c := by
  -- The A-parts of the entries of `v` generate the unit ideal, so `1` is a combination of them.
  have h_top : span (Set.range (TrivSqZeroExt.fst ∘ v.down)) = ⊤ := unimodular.map c.baseProj h
  obtain ⟨l, hl⟩ : ∃ l : Fin d → c.baseAlg, ∑ i, l i • (TrivSqZeroExt.fst ∘ v.down) i = 1 :=
    mem_span_range_iff_exists_fun.mp (h_top.ge trivial)
  exact ⟨⟨l⟩, hl⟩

variable {R : Subfunctor (V ⊗ CategoryTheory.Functor.mk (·.baseAlg) (·.fst) ⋙ affineSpace k d)}
  (ω : freeAb.obj V ⟶ hodgeCoeff) {c : HodgeTest k}

/-- The natural map from the free abelian group on (A⊕M)^d to ⋀_A M sending a tuple (a_i,m_i) to
m_1∧…∧m_d. -/
def volumeForm : freeAb.obj (HodgeTest.sqZeroExt ⋙ affineSpace k d) ⟶ hodgeCoeff :=
  desc (fun c v ↦ ⟨(ιMulti c.baseAlg d (TrivSqZeroExt.snd ∘ v.down)).val⟩) fun _ _ _ _ ↦
    congrArg up (exteriorMap_iotaMulti ..).symm

/-- The class [dT/T], in the Hodge cohomology of degree d of 𝔸^d relative to 𝔸^d ∖ 0, of the
cocycle det(l_1, …, l_d)·dT_1 ∧ … ∧ dT_d on tuples of linear forms with l_j(T) = 1. -/
def symbolClass : HodgeH (relFreeAb (unimodular : Subfunctor (affineSpace k d))) d :=
  cocycleClass exists_jouanolouRel_of_unimodular
    (detCocycle (𝟙 (HodgeTest.sqZeroExt ⋙ affineSpace k d)) volumeForm)

/-- For v ∈ A^d and a d-tuple f in A ⊕ A^ι, the map α of relative chains, defined relative to the
locus where some v i becomes a unit, sends each point σ of Hom(c, −) to the tuple σ f. -/
abbrev IsInducedByCoords (v : Fin d → c.baseAlg)
    (f : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)) :
    Prop :=
  ∀ (C : HodgeTest k) (σ : (reprBy c).obj C), α.app C (relFreeAb.mk (someUnitLocus v) σ) =
    relFreeAb.mk (unimodular.whisker sqZeroExt) ⟨sqZeroExt.map σ.down ∘ f⟩

/-- For a test c = (A, A^ι) and a d-tuple g in A ⊕ A^ι, the subfunctor of Hom(c, −) of the maps
that make g unimodular. -/
abbrev unimodularLocus (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :
    Subfunctor (reprBy c) :=
  ((unimodular (d := d)).whisker sqZeroExt).preimage (pointMap ⟨g⟩)

/-- If v = M ḡ, a map that makes some v i a unit makes g unimodular. -/
lemma someUnitLocus_le_unimodularLocus {v : Fin d → c.baseAlg}
    {g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}
    {M : Matrix (Fin d) (Fin d) c.baseAlg} (hM : v = M *ᵥ fst ∘ g) :
    someUnitLocus v ≤ unimodularLocus g := by
  rintro C σ ⟨i, hi⟩
  -- The image of `∑ l, M i l * g l` lies in the span and has the unit `σ (v i)` as ring part.
  let g' : Fin d → TrivSqZeroExt C.baseAlg (C.Index → C.baseAlg) := sqZeroExt.map σ.down ∘ g
  have h_mem : ∑ l, inl (σ.down.fst (M i l)) * g' l ∈ span (Set.range g') :=
    Ideal.sum_mem _ fun l _ ↦ mul_mem_left _ _ (subset_span ⟨l, rfl⟩)
  have h_fst : (∑ l, inl (σ.down.fst (M i l)) * g' l).fst = σ.down.fst (v i) := by
    simp [g', hM, mulVec, dotProduct, fst_sum, HodgeTest.sqZeroExt]
  refine eq_top_of_isUnit_mem (span (Set.range g')) h_mem ?_
  rw [isUnit_iff_isUnit_fst, h_fst]
  exact hi

section Symbol

variable {U : Subfunctor (reprBy c)} {f g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)}

/-- The symbol [η/ḡ] of a d-tuple g = (ḡ, η) in A ⊕ A^ι: the pull-back of [dT/T] along g, in the
cohomology of Hom(c, −) relative to a subfunctor U (`H N F d` is Ext^d from N to F in functors on
tests) on which g is unimodular. -/
def grothendieckSymbol (g : Fin d → TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg))
    (hg : U ≤ unimodularLocus g) : H (relFreeAb U) hodgeCoeff d :=
  H.map hodgeCoeff (relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨g⟩) hg) d
    symbolClass

/-- On U, where f is unimodular, every point σ has a linear form l ∈ A^d with value 1 at σ f. -/
lemma exists_jouanolouRel_of_le_unimodularLocus (hf : U ≤ unimodularLocus f) (C : HodgeTest k) :
    ∀ σ ∈ U.obj C, ∃ l, (σ, l) ∈ (jouanolouRel (pointMap ⟨f⟩)).obj C :=
  fun _ hσ ↦ exists_jouanolouRel_of_unimodular C _ (hf C hσ)

/-- A d-form x on A^ι, as the map σ ↦ σ x from Hom(c, −) to forms. -/
def formOfExteriorPower (x : ⋀[c.baseAlg]^d (c.Index → c.baseAlg)) :
    freeAb.obj (reprBy c) ⟶ hodgeCoeff :=
  ((homReprEquiv c hodgeCoeff).trans .ulift).symm x.val

/-- The generalized fraction [x/f̄] of a d-form x: the class, relative to a subfunctor U on which
f is unimodular, of the cocycle (σ, l) ↦ det l • σ x, where the l j take the value 1 at σ f̄. -/
def fractionClass (hf : U ≤ unimodularLocus f) :
    ⋀[c.baseAlg]^d (c.Index → c.baseAlg) →+ H (relFreeAb U) hodgeCoeff d :=
  (cocycleClass (exists_jouanolouRel_of_le_unimodularLocus hf)).comp
    (.mk' (fun x ↦ detCocycle (pointMap ⟨f⟩) (formOfExteriorPower x)) fun x y ↦
      (cancel_epi (abCoker.π _)).1 (hom_ext (by simp [formOfExteriorPower])))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For a test c = (A, A^ι), let `f` and `g` be d-tuples in A ⊕ A^ι with first components
f̄ = `fst ∘ f` and ḡ, and write g = (ḡ, η). Let `U` be a subfunctor of Hom(c, −) on which both `f`
and `g` are unimodular, and suppose f̄ = M ḡ for a d × d matrix `M` over A. Then for every a ∈ k,
the scaled Grothendieck symbol a • [η/ḡ] equals the generalized fraction
[a det M · η₁ ∧ ⋯ ∧ η_d / f̄], both taken in the cohomology of Hom(c, −) relative to `U`. -/
lemma smul_grothendieckSymbol_eq_fractionClass (hf : U ≤ unimodularLocus f)
    (hg : U ≤ unimodularLocus g) {M : Matrix (Fin d) (Fin d) c.baseAlg}
    (hM : fst ∘ f = M *ᵥ fst ∘ g) (a : k) :
    a • grothendieckSymbol g hg =
      fractionClass hf ((algebraMap k c.baseAlg a * M.det) • ιMulti c.baseAlg d (snd ∘ g)) := by
  -- A witness `l` for `f` at `σ` gives the witness `l ᵥ* σ M` for `g`.
  let L : HodgeTest k ⥤ Type 1 := .mk (·.baseAlg) (·.fst) ⋙ affineSpace k d
  let w : reprBy c ⊗ L ⟶ L :=
    { app C := ↾fun ((σ, l) : ULift (c ⟶ C) × L.obj C) ↦ ⟨l.down ᵥ* M.map σ.down.fst⟩
      naturality _ _ _ := by
        ext
        exact congrArg _ (funext (map_vecMul _ _ _)).symm }
  have hw (C : HodgeTest k) (x : (reprBy c ⊗ L).obj C)
      (hx : x ∈ (jouanolouRel (pointMap ⟨f⟩)).obj C) :
      ((pointMap (Y := sqZeroExt ⋙ affineSpace k d) ⟨g⟩).app C x.fst, w.app C x) ∈
        (jouanolouRel (𝟙 _)).obj C := by
    obtain ⟨⟨σ⟩, ⟨l⟩⟩ := x
    have h_map : σ.fst ∘ fst ∘ f = M.map σ.fst *ᵥ σ.fst ∘ fst ∘ g := by
      rw [hM]
      exact funext (map_mulVec _ _ _)
    change (l ᵥ* M.map σ.fst) ⬝ᵥ σ.fst ∘ fst ∘ g = 1
    rwa [← dotProduct_mulVec, ← h_map]
  -- Read `a • H.map _ _ d` as a pull-back along the comparison given by the action of `a`.
  -- `pull_cocycleClass` reduces the claim to the witnesses, the cocycles and the points.
  unfold grothendieckSymbol
  -- (`erw`: the scalar action matches `smul_eq_push` only after unfolding instances)
  erw [smul_eq_push, ← pull_id_eq_push, ← map_pull_eq_pull_map rfl, H.map_id]
  refine pull_cocycleClass exists_jouanolouRel_of_unimodular
    (exists_jouanolouRel_of_le_unimodularLocus hf) _ (pointMap ⟨g⟩) w hw
    (fun C t ↦ ?_) fun _ _ ↦ rfl
  -- The cocycles agree since `det (l * σ M) = det l * σ (det M)`.
  simp [volumeForm, formOfExteriorPower, w]
  -- (`erw`: the rows `l i ᵥ* σ M` are the product matrix only up to unfolding `Matrix.mul`)
  erw [det_mul, ← map_det]
  refine congrArg up (.trans ?_
    (congrArg (_ • ·) ((add_zero _).trans (exteriorMap_smul ..))).symm)
  simp [exteriorMap_iotaMulti, mul_smul, ← smul_comm a]
  rfl

/-- The fraction [x/f̄] vanishes when the coefficient of x lies in the ideal spanned by f̄. -/
lemma fractionClass_smul_eq_zero (hf : U ≤ unimodularLocus f) {r : c.baseAlg}
    (hr : r ∈ span (Set.range (fst ∘ f))) (m : Fin d → c.Index → c.baseAlg) :
    fractionClass hf (r • ιMulti c.baseAlg d m) = 0 := by
  -- For `ḡ` the `i`-th basis vector, `f̄ = M ḡ` with `M = updateCol 1 i f̄` of determinant `f̄ i`.
  -- As `ḡ` is unimodular everywhere, its symbol is `0`. The factor `s` is put into `η i`.
  have h_gen (i : Fin d) (s : c.baseAlg) :
      fractionClass hf ((s * (f i).fst) • ιMulti c.baseAlg d m) = 0 := by
    let g (j : Fin d) : TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg) :=
      (if j = i then 1 else 0, update m i (s • m i) j)
    have hM : fst ∘ f = updateCol 1 i (fst ∘ f) *ᵥ fst ∘ g := by
      simp [g, funext_iff, mulVec, dotProduct]
    have h_top (C : HodgeTest k) (σ : (reprBy c).obj C) : σ ∈ (unimodularLocus g).obj C :=
      projSpace.span_eq_top_of_isUnit i (by
        change IsUnit (sqZeroExt.map σ.down (g i))
        simp [g, isUnit_iff_isUnit_fst, HodgeTest.sqZeroExt])
    have hg : U ≤ unimodularLocus g := fun C σ _ ↦ h_top C σ
    have h_map : relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨g⟩) hg = 0 :=
      relFreeAb.hom_ext fun C σ ↦ relFreeAb.mk_eq_zero (h_top C σ)
    have h_frac := smul_grothendieckSymbol_eq_fractionClass hf hg hM 1
    simp only [grothendieckSymbol, h_map, H.map] at h_frac
    simpa [g, ← cramer_apply, smul_smul, Function.comp_def, mul_comm, eq_comm] using h_frac
  obtain ⟨t, rfl⟩ := mem_span_range_iff_exists_fun.1 hr
  simp [sum_smul, h_gen]

/-- Transformation law for Grothendieck symbols. Let f = (f̄, ω) and g = (ḡ, η) be d-tuples in
A ⊕ A^ι, unimodular on U, and I the ideal spanned by f̄. If f̄ = M ḡ, ω ≡ N η modulo I
coordinatewise and det N ≡ a det M modulo I with a ∈ k, then [ω/f̄] = a [η/ḡ]. -/
lemma grothendieckSymbol_transformation (hf : U ≤ unimodularLocus f) (hg : U ≤ unimodularLocus g)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : fst ∘ f = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range (fst ∘ f)))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range (fst ∘ f))) :
    grothendieckSymbol f hf = a • grothendieckSymbol g hg := by
  -- Both sides are fractions with denominator `f̄`, and their numerators agree modulo `I`.
  have h_left : grothendieckSymbol f hf = fractionClass hf (ιMulti c.baseAlg d (snd ∘ f)) := by
    simpa using smul_grothendieckSymbol_eq_fractionClass hf hf (one_mulVec _).symm 1
  -- The coordinates of `ω₁ ∧ ⋯ ∧ ω_d - (a * det M) • η₁ ∧ ⋯ ∧ η_d` are differences of minors.
  -- Modulo `I` the minor of `ω` is `det N` times the minor of `η`, and `det N ≡ a * det M`.
  have h_minor (s : Fin d → c.Index) :
      (Matrix.of fun i j ↦ (f i).snd (s j)).det -
        algebraMap k c.baseAlg a * M.det * (Matrix.of fun i j ↦ (g i).snd (s j)).det ∈
          span (Set.range (fst ∘ f)) := by
    rw [← Ideal.Quotient.eq]
    set toQuot : c.baseAlg →+* c.baseAlg ⧸ span (Set.range (fst ∘ f)) := Ideal.Quotient.mk _
    -- Modulo `I`, the matrix of the `ω i (s j)` is `N` times the matrix of the `η i (s j)`.
    have h_rows : (Matrix.of fun i j ↦ (f i).snd (s j)).map toQuot =
        (N * Matrix.of fun i j ↦ (g i).snd (s j)).map toQuot := by
      ext i j
      exact Ideal.Quotient.eq.mpr (hN i (s j))
    have ha_quot : toQuot N.det = toQuot (algebraMap k c.baseAlg a * M.det) :=
      Ideal.Quotient.eq.mpr ha
    have h_det : toQuot (Matrix.of fun i j ↦ (f i).snd (s j)).det =
        toQuot N.det * toQuot (Matrix.of fun i j ↦ (g i).snd (s j)).det := by
      rw [← map_mul, ← det_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, h_rows]
    rw [h_det, ha_quot, ← map_mul]
  rw [h_left, smul_grothendieckSymbol_eq_fractionClass hf hg hM, ← sub_eq_zero, ← map_sub]
  -- Expand the difference of the numerators in the basis of `d`-fold wedges; by `h_minor` each
  -- coefficient lies in `I`, so each summand has fraction `0`.
  rw [← ((Pi.basisFun c.baseAlg c.Index).exteriorPower d).sum_repr
    (ιMulti c.baseAlg d (snd ∘ f) -
      (algebraMap k c.baseAlg a * M.det) • ιMulti c.baseAlg d (snd ∘ g))]
  simpa [basis_repr_apply, ιMulti_family] using
    sum_eq_zero fun s _ ↦ fractionClass_smul_eq_zero hf (h_minor _) _

/-- A map of relative chains induced by the tuple f = (f̄, ω) pulls [dT/T] back to [ω/f̄]. -/
lemma IsInducedByCoords.map_symbolClass {v : Fin d → c.baseAlg}
    {α : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hf : someUnitLocus v ≤ unimodularLocus f) :
    H.map hodgeCoeff α d symbolClass = grothendieckSymbol f hf := by
  have h_map : α = relFreeAb.map (U := unimodular.whisker sqZeroExt) (pointMap ⟨f⟩) hf :=
    relFreeAb.hom_ext hα
  rw [h_map, grothendieckSymbol]

/-! ### Transformation law -/

/-- Transformation law for Grothendieck symbols, for maps α and β of relative chains induced by
f = (f̄, ω) and g = (ḡ, η). Let v = f̄ and let I be the ideal spanned by v. If v = M ḡ, ω ≡ N η
modulo I coordinatewise and det N ≡ a det M modulo I with a ∈ k, then the pull-back of [dT/T]
along α is a times its pull-back along β. -/
lemma symbolClass_transformation {v : Fin d → c.baseAlg}
    {α β : relFreeAb (someUnitLocus v) ⟶ relFreeAb ((unimodular (d := d)).whisker sqZeroExt)}
    (hα : IsInducedByCoords v f α) (hβ : IsInducedByCoords v g β) (hf : fst ∘ f = v)
    (M N : Matrix (Fin d) (Fin d) c.baseAlg) (a : k) (hM : v = M *ᵥ fst ∘ g)
    (hN : ∀ (i : Fin d) (j : c.Index),
      (f i).snd j - ∑ l, N i l * (g l).snd j ∈ span (Set.range v))
    (ha : N.det - algebraMap k c.baseAlg a * M.det ∈ span (Set.range v)) :
    H.map hodgeCoeff α d symbolClass = a • H.map hodgeCoeff β d symbolClass := by
  subst hf
  have hf_le : someUnitLocus (fst ∘ f) ≤ unimodularLocus f :=
    someUnitLocus_le_unimodularLocus (one_mulVec _).symm
  have hg_le : someUnitLocus (fst ∘ f) ≤ unimodularLocus g := someUnitLocus_le_unimodularLocus hM
  rw [hα.map_symbolClass hf_le, hβ.map_symbolClass hg_le]
  exact grothendieckSymbol_transformation hf_le hg_le M N a hM hN ha

end Symbol

end GrothendieckSymbol

/-! ## Point classes, excision and classes supported at finitely many points -/

section PointClass

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.GRHReadable.New.Variety.relFreeAb _root_.Field _root_.GRHReadable.New.Variety.HodgeTest

variable {k : Type} [Field k]
  {X X' : CommAlg k ⥤ Type 1} {d e : ℕ} {R R' : CommAlg k} {U : Subfunctor X} {g : Fin d → R}
  {m : k} {ξ : HodgeH (relFreeAb U) d} (a : EtaleChart e X) {z : X (CommAlgCat.of k k)}

seal H.map

/-! ### Symbols on a chart and excision -/

/-- Let `a` be a chart with ring `R` and `e` coordinates. Some ring map `μ : R → R ⊕ R ^ e` is a
section of the projection such that, for `f ∈ R ^ d` and `S` the locus of `Spec R` where `f` spans
the unit ideal, `μ` maps the test `(R, R ^ e)` relative to `someUnitLocus f` (where some `f i` is a
unit) into `Spec R` relative to `S`, by an inclusion `h`, bijectively on Hodge cohomology in all
degrees. -/
lemma EtaleChart.exists_section_isCohomEquiv : ∃ μ : a.coordRing ⟶ HodgeTest.sqZeroExt ⟨_, Fin e⟩,
    LeftInverse fst μ ∧
    ∀ {d : ℕ} {f : Fin d → a.coordRing} {S},
      S = (unimodular (k := k)).preimage (pointMap ⟨f⟩) → ∃ h,
      IsCohomEquiv hodgeCoeff (relFreeAb.map (U' := someUnitLocus (c := ⟨_, Fin e⟩) f) (𝟙 _) h ≫
        relFreeAb.map (U := S.whisker HodgeTest.sqZeroExt) (pointMap ⟨μ⟩) le_rfl) := by
  -- A unit `f i` generates the unit ideal. The first map is an equivalence because
  -- `someUnitLocus f` is dense where `f` is unimodular, the second because the universal point
  -- represents the chart.
  obtain ⟨μ, μ_fst, μ_bij⟩ := a.exists_univPoint
  obtain ⟨μ_inj, μ_surj⟩ := forall_and.mp μ_bij
  refine ⟨μ, μ_fst, fun {d f S} hS ↦ ?_⟩
  -- Read `f` as `fst ∘ μ ∘ f`, so that both sides speak of the point `μ ∘ f`.
  rw [show f = fun i ↦ fst (μ (f i)) by simp [μ_fst _], hS]
  refine ⟨fun _ _ ⟨i, hi⟩ ↦ projSpace.span_eq_top_of_isUnit i (isUnit_iff_isUnit_fst.mpr hi),
    Iff.mpr (IsCohomEquiv.comp_iff (isCohomEquiv_of_le _ fun c y ↦
      isCohomEquiv_someUnitLocus_of_span_eq_top ?_))
      ?_⟩
  · -- `f` is unimodular at `y`; project from `A ⊕ M` to `A`
    apply unimodular.map c.baseProj y.property
  · -- by `μ_surj` the range of the universal point is everything, so excision applies
    exact relFreeAb.excision _ (.of_top_le (by tauto)) (m := mono_of_app_injective μ_inj) rfl

/-- On a chart `a` of `X`, let `x` be a point of a functor `X'` with values in the coordinate ring,
and let `P` be a property of points of `X'`. Suppose two `d`-tuples `f`, `g` of functions both cut
out the locus where `x` satisfies `P`, meaning an algebra map kills all their entries exactly when
the image of `x` satisfies `P`. Then they have the same symbol, `[df / f] = [dg / g]`, relative to
the preimage of the complement of that locus. -/
lemma EtaleChart.symbolClass_eq_of_cutsOutLocus {f g : Fin d → a.coordRing}
    {P : (K : CommAlg k) → X'.obj K → Prop} {x : X'.obj a.coordRing} (hf : CutsOutLocus X' P x f)
    (hg : CutsOutLocus X' P x g) :
    symbolClass.map (relFreeAb.map _ hf.preimage_fieldLocus_not.le) =
      symbolClass.map (relFreeAb.map _ hg.preimage_fieldLocus_not.le) := by
  -- Both families cut out `P`, so they span one ideal: test against the quotient by any ideal.
  have h_span : span (.range f) = span (.range g) := by
    refine eq_of_forall_ge_iff fun I ↦ ?_
    rw [← I.mk_ker]
    exact (hf _ (CommAlgCat.ofHom (Quotient.mkₐ k I))).trans (hg ..).symm
  -- Write `f = M g`. Pull both classes back along the universal point `μ` and apply the
  -- transformation law `symbolClass_transformation` with both matrices equal to `M` and scalar `1`.
  have h_comb (i : Fin d) : ∃ M_i : Fin d → a.coordRing, ∑ j, M_i j * g j = f i :=
    mem_span_range_iff_exists_fun.mp (h_span.le (subset_span ⟨i, rfl⟩))
  choose M hM using h_comb
  obtain ⟨⟨μ : _ →ₐ[k] TrivSqZeroExt a.coordRing (Fin e → a.coordRing)⟩, μ_fst : LeftInverse _ μ,
    h_eqv⟩ :=
    a.exists_section_isCohomEquiv
  -- By the Leibniz rule, `d f = M d g` modulo the ideal.
  have h_leibniz (i : Fin d) (j : Fin e) :
      (μ (f i)).snd j - ∑ l, M i l * (μ (g l)).snd j ∈ span (.range f) := by
    rw [h_span]
    simp [← hM, snd_sum, μ_fst _, Ideal.sum_mem, mul_mem_right, mem_span_range_self,
      Finset.sum_add_distrib]
  have hf_eq : f = Matrix.mulVec M (fst ∘ μ ∘ g) := by
    simp [funext_iff, ← hM, Matrix.mulVec, dotProduct, μ_fst _]
  -- The pull-back is injective, so compare there. The two composite maps of relative chains are
  -- induced by the tuples `μ ∘ f` and `μ ∘ g`.
  obtain ⟨h_le, h_bij⟩ := h_eqv hf.preimage_fieldLocus_not
  apply (h_bij d).injective
  erw [← H.map_comp, ← H.map_comp]
  refine (symbolClass_transformation (f := μ ∘ f) (g := μ ∘ g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by simp [comp_def, μ_fst _]) M M 1 hf_eq h_leibniz (by simp)).trans (one_smul ..)

/-- Excision. Let `u : X' ⟶ X` be injective on points with open image, and let every point in a
field outside the image lie in an open subfunctor contained in `U`. Then pull-back along `u`
is bijective from the Hodge cohomology of `(X, U)` to that of `(X', u⁻¹ U)` in all degrees. -/
lemma hodge_excision {u : X' ⟶ X} [Mono u] (hu_open : IsOpenSubfunctor (Subfunctor.range u))
    (h_cover : ∀ K : CommAlg k, IsField K.carrier → ∀ x ∉ Subfunctor.range u K, ∃ O : Subfunctor X,
      IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ U)
    {U' : Subfunctor X'} (hU' : U' = U.preimage u) :
    IsCohomEquiv hodgeCoeff (sqZeroExt.whiskerLeft (relFreeAb.map u hU'.le)) := by
  -- Every point in a field lies in an open set contained in the range of `u` or in `U`.
  have h_open (K : CommAlg k) (hK : IsField K.1) (x : X K) :
      ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O K ∧
        O.whisker sqZeroExt ≤ .range (sqZeroExt.whiskerLeft u) ⊔ U.whisker sqZeroExt := by
    by_cases hx : x ∈ Subfunctor.range u K
    · exact ⟨_, hu_open, hx, le_sup_left⟩
    · obtain ⟨O, hO_open, hx_O, hO_le⟩ := h_cover K hK x hx
      exact ⟨O, hO_open, hx_O, le_sup_of_le_right fun c ↦ hO_le _⟩
  -- So their union is dense by Zariski descent, and `relFreeAb.excision` applies.
  have h_dens : IsCohomDense hodgeCoeff (.range (sqZeroExt.whiskerLeft u) ⊔ U.whisker sqZeroExt) :=
    hasZariskiDescent_hodgeCoeff (isZariskiLocallyTop_of_open_cover h_open)
  subst hU'
  exact excision (U := U.whisker _) ((restrictAlong _).map u) h_dens rfl

/-! ### Local multiplicities and the class of a point -/

/-- Let `y ∈ X(R)` be a point, `P` a locus of `X`, and `g ∈ R ^ d` functions. Then
`IsLocalSymbol ξ y P g m` says three things. First, `g` cuts out `P` at `y`. Second, the point `y`
maps the part of `Spec R` off the preimage of `P` into `U`. Third, the pull-back of `ξ` along `y` is
`m • [dg / g]` in the Hodge cohomology of `Spec R` relative to that part. -/
def IsLocalSymbol (ξ : HodgeH (relFreeAb U) d) (y : X.obj R) (P : (K : CommAlg k) → X.obj K → Prop)
    (g : Fin d → R) (m : k) : Prop :=
  ∃ᵉ (D : CutsOutLocus X P y g) (h),
    HodgeH.map (relFreeAb.map (pointMap (A := R) y) (U := U) h) ξ =
      m • HodgeH.map (relFreeAb.map _ D.preimage_fieldLocus_not.le) (symbolClass (k := k) (d := d))

attribute [local simp ←] _root_.GRHReadable.New.Variety.HodgeH.map_comp
/-- A local description `m • [dg / g]` at `y` is preserved by a ring map `φ : R ⟶ R'`. -/
lemma IsLocalSymbol.map {y : X.obj R} {P : (K : CommAlg k) → X.obj K → Prop}
    (h_symbol : IsLocalSymbol ξ y P g m) (φ : R ⟶ R') :
    IsLocalSymbol ξ (X.map φ y) P (φ ∘ g) m := by
  -- Pull the equation back along the map `Spec R' ⟶ Spec R` induced by `φ`.
  obtain ⟨h_cut, h_le, h_eq⟩ := h_symbol
  have cut : CutsOutLocus X P (X.map φ y) (φ ∘ g) := fun A ψ ↦ by
    simpa [span_le, Set.range_subset_iff] using h_cut A (φ ≫ ψ)
  use cut
  rw! (transparency := .all) [← pointMap_comp _ (pointMap y)]
  exact ⟨_, by simpa using! congr($(h_eq).map (relFreeAb.map _ le_rfl))⟩

/-- The relative class `ξ` has multiplicity `n z` at each `z ∈ s`: some chart contains `z`,
some `d` functions `g` on it cut out `z`, and there `ξ` restricts to `n z • [dg / g]`
relative to the complement of `z`. Nothing is asked of `ξ` away from `s`. -/
def IsPointSum (s : Set (X (CommAlgCat.of k k))) (n : X (CommAlgCat.of k k) → k)
    (ξ : HodgeH (relFreeAb U) d) :
    Prop :=
  ∀ z ∈ s, ∃ᵉ (a : EtaleChart d X) (g : Fin d → a.coordRing),
    z ∈ a.locus (CommAlgCat.of k k) ∧ IsLocalSymbol ξ a.point (ComesFromPoints {z}) g (n z)

/-- The class of a `k`-point `z` in the Hodge cohomology of degree `d`: the image of a chosen
class with support `z` and multiplicity `1` at `z`; if there is no such class, the image of
an arbitrary class with support `z`. -/
noncomputable def pointClass (d : ℕ) (z : X (CommAlgCat.of k k)) : HodgeH (freeAb.obj X) d :=
  HodgeH.map (q := d) (π (offPoints {z})) (Classical.epsilon (IsPointSum {z} 1))

variable [IsSeparatedFunctor X]

/-- Let X be separated and z a k-point of X that lies in U. A point x of X over a field K that is
not in U lies in an open subfunctor contained in the complement of z, namely that complement. -/
lemma exists_isOpenSubfunctor_le_offPoints (hz : z ∈ U.obj (CommAlgCat.of k k)) ⦃K : CommAlg k⦄
    (hK : IsField K.carrier) ⦃x : X.obj K⦄ (hx : x ∉ U K) :
    ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O K ∧ O ≤ offPoints {z} := by
  -- The image of `z` lies in `U K`, so it is not `x`; take `O = offPoints {z}`.
  have hz_mem : X.map structureMap z ∈ U K := U.map structureMap hz
  have hx_off : x ∈ offPoints {z} K := by aesop (add simp [mem_offPoints_iff, ComesFromPoints])
  exact ⟨offPoints {z}, isOpenSubfunctor_offPoints, hx_off, le_rfl⟩

/-- Let `X` be separated, `a` a chart of dimension `e` that contains `z`, and `g` functions on `a`
that cut out `z`. Some class with support `z` restricts to `[dg / g]` on `a`, and so has
multiplicity `1` at `z`. -/
lemma EtaleChart.exists_isLocalSymbol {g : Fin e → a.coordRing}
    (h_cut : CutsOutLocus X (ComesFromPoints {z}) a.point g)
    (hz : z ∈ a.locus.obj (CommAlgCat.of k k)) :
    ∃ ξ : HodgeH (relFreeAb (offPoints {z})) e,
      IsLocalSymbol ξ a.point (ComesFromPoints {z}) g 1 ∧ IsPointSum {z} 1 ξ := by
  -- By excision, the symbol of `g` on the chart comes from a class with support `z`.
  obtain ⟨ξ, hξ⟩ := (hodge_excision a.isOpenSubfunctor
    (exists_isOpenSubfunctor_le_offPoints hz) rfl e).surjective _
  have h_loc : IsLocalSymbol ξ a.point (ComesFromPoints {z}) g 1 := ⟨h_cut, _, hξ⟩
  exact ⟨ξ, h_loc, forall_eq.mpr ⟨a, g, hz, h_loc⟩⟩

/-- On a separated `X`, a class with support `z` and multiplicity `n z` at `z` maps to
`n z • pointClass d z` in the Hodge cohomology of `X`. -/
lemma IsPointSum.map_eq_smul_pointClass {n : X.obj (CommAlgCat.of k k) → k}
    {ξ : HodgeH (relFreeAb (offPoints {z})) d} (h_mult : IsPointSum {z} n ξ) :
    HodgeH.map (π (offPoints {z})) ξ = n z • pointClass d z := by
  -- Compare `ξ` with the class `ξ₀` chosen in `pointClass`, on the intersection `c` of their two
  -- charts.
  obtain ⟨a, g, hz, hξ⟩ := h_mult z rfl
  let ξ₀ : HodgeH (relFreeAb (offPoints {z})) d := Classical.epsilon (IsPointSum {z} 1)
  have h₀ : IsPointSum {z} 1 ξ₀ :=
    Classical.epsilon_spec ((a.exists_isLocalSymbol hξ.fst hz).imp fun _ ↦ And.right)
  obtain ⟨b, g₀, hz₀, hξ₀⟩ := h₀ z rfl
  obtain ⟨c, hc⟩ := a.exists_locus_eq_inf b
  obtain ⟨⟨⟨φ : a.coordRing ⟶ c.coordRing⟩, hφ : X.map φ a.point = c.point⟩,
    ⟨ψ : b.coordRing ⟶ c.coordRing⟩, hψ : X.map ψ b.point = c.point⟩ := hc.le _ c.point_mem_locus
  obtain ⟨cut, _, local_eq⟩ : IsLocalSymbol ξ c.point (ComesFromPoints {z}) (φ ∘ g) (n z) := by
    simpa only [hφ] using hξ.map φ
  obtain ⟨cut₀, _, local_eq₀⟩ : IsLocalSymbol ξ₀ c.point (ComesFromPoints {z}) (ψ ∘ g₀) 1 := by
    simpa only [hψ, Pi.one_apply] using hξ₀.map ψ
  -- Both families cut out `z` on `c`, so they have the same symbol.
  rw [c.symbolClass_eq_of_cutsOutLocus cut cut₀, ← local_eq₀.trans (one_smul ..), ← map_smul]
    at local_eq
  -- By excision, restriction to the chart `c` is injective on classes with support `z`.
  obtain rfl : ξ = n z • ξ₀ := (hodge_excision c.isOpenSubfunctor
    (exists_isOpenSubfunctor_le_offPoints (hc.ge _ ⟨hz, hz₀⟩)) rfl d).injective local_eq
  exact map_smul ..

/-- On a separated `X`, a class with support in a finite set `s` of `k`-points and
multiplicities `n` maps to `∑ z ∈ s, n z • pointClass d z` in the Hodge cohomology of `X`. -/
lemma IsPointSum.map_eq_sum_pointClass {s : Finset (X (CommAlgCat.of k k))}
    {n : X.obj (CommAlgCat.of k k) → k} (h_mult : IsPointSum s n ξ) (hU : U = offPoints s) :
    HodgeH.map (π U) ξ = ∑ z ∈ s, n z • pointClass d z := by
  classical
  induction s using Finset.induction generalizing U with
  | empty =>
    -- no point lies in the empty set, so every class is `0` relative to `offPoints ∅`
    have h_zero : π U = 0 := freeAb.hom_ext fun _ _ ↦ mk_eq_zero (hU.ge _ nofun)
    simp [h_zero]
  | insert z s hz ih => ?_
  obtain rfl : U = offPoints {z} ⊓ offPoints s := by
    aesop (add simp [offPoints, fieldLocus]) (add simp ComesFromPoints)
  -- Mayer–Vietoris: `ξ` is the sum of classes `x` with support `z` and `y` with support `s`.
  -- Excision gives `x` that agrees with `ξ` on `V = offPoints s`.
  let V : Subfunctor X := offPoints s
  have hV_open : IsOpenSubfunctor (Subfunctor.range V.ι) := by simp [V, isOpenSubfunctor_offPoints]
  have hz_V : z ∈ (Subfunctor.range V.ι).obj (CommAlgCat.of k k) := by
    simpa [V, toIsField, mem_offPoints_iff, ComesFromPoints]
  have h_restrict : (offPoints {z} ⊓ V).preimage V.ι = (offPoints {z}).preimage V.ι :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun p ↦ and_iff_left p.property)
  obtain ⟨x : HodgeH (relFreeAb (offPoints {z})) d,
      hx : x.map (map V.ι h_restrict.le) = ξ.map (map V.ι le_rfl)⟩ :=
    (hodge_excision hV_open (exists_isOpenSubfunctor_le_offPoints hz_V) h_restrict d).2 _
  -- `ξ - x` restricts to `0` on `V`, so by the long exact sequence of the triple
  -- `offPoints {z} ⊓ V ≤ V ≤ X` it comes from a class `y` relative to `V`.
  have h_diff : (ξ - x.map (map (𝟙 X) (by simp))).map (map V.ι le_rfl) = 0 :=
    (HodgeH.map _).sub_mem_ker_iff.mpr (by simpa using! hx.symm)
  obtain ⟨y : HodgeH .., hy : y.map (relFreeAb.map _ (by simp)) = _⟩ :=
    ((LongExactSeq.contravariant ((shortExact_triple ..).2.map_of_exact (restrictAlong _))
      _).exact_f_g d _).1 h_diff
  -- In such a sum, a class with support `t'` vanishes on the chart at a point `w ∉ t'`, as that
  -- chart misses `t'`; so the other summand has the multiplicity of `ξ` at `w`.
  have h_isPointSum_of_eq_add {t : Set (X (CommAlgCat.of k k))} {A B : Subfunctor X}
      {l : offPoints {z} ⊓ V ≤ A.preimage (𝟙 X)} {l' : offPoints {z} ⊓ V ≤ B.preimage (𝟙 X)}
      {x : HodgeH (relFreeAb A) d} {y : HodgeH (relFreeAb B) d} (t' : Set (X (CommAlgCat.of k k)))
      (h_sum : ξ = .map (map (𝟙 X) (U := A) l) x + .map (map (𝟙 X) (U := B) l') y)
      (hB : B = offPoints t') (ht : t = ↑(insert z s) \ t') : IsPointSum t n x := by
    subst hB ht
    rintro w ⟨hw, hw'⟩
    obtain ⟨a, g, ha, cut, h_le_chart, local_eq⟩ := h_mult w hw
    have h_vanish : map _ h_le_chart ≫ map _ l' = 0 := by
      refine hom_ext fun C σ ↦ mk_eq_zero fun K φ hK ↦ (mem_offPoints_iff hK).mp ?_
      -- a point of the chart in `t'` is not `w`, so by `h_le_chart` and `l'` it lies in
      -- `offPoints t'`
      change X.map φ (X.map σ.down a.point) ∈ (offPoints t').obj K
      rw [← X.map_comp_apply]
      by_contra h_notMem
      have hw_mem : w ∈ (offPoints t').obj (CommAlgCat.of k k) := by
        aesop (add simp [mem_offPoints_iff, ComesFromPoints, toIsField])
      obtain ⟨O, -, h_mem_O, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints hw_mem hK h_notMem
      tauto
    exact ⟨a, g, ha, cut, _, by simpa [h_sum, h_vanish] using local_eq⟩
  obtain rfl := add_eq_of_eq_sub' hy
  -- The case of one point applies to `x`, the induction hypothesis to `y`.
  have hx_sum : IsPointSum {z} n x := h_isPointSum_of_eq_add s rfl (by simp [V]) (by grind)
  have hy_sum : IsPointSum s n y := h_isPointSum_of_eq_add {z} (add_comm ..) rfl (by grind)
  simp [V, hz, ← ih hy_sum, ← hx_sum.map_eq_smul_pointClass, π_map]

end PointClass

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.DiagonalClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.EtaleChart end GRHReadable.New.Variety.EtaleChart
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Hodge class of the diagonal of a variety with an atlas, with its local description

The class of the diagonal in Hodge cohomology, for a functor of points `X` on `k`-algebras.

* `New.Variety.exists_diagonal_class`: if `k` has characteristic zero and `X` has an atlas of
  dimension `d`, there is a class `δ` of degree `d` on `X × X` relative to the complement of the
  diagonal that is, near the diagonal, the symbol `[df / f]` of the differences of chart
  coordinates. It is glued from such symbols.

`New.Variety.HasAtlas d X`: `X` is separated and its field points lie in finitely many affine charts
`New.Variety.EtaleChart d X` with `d` étale coordinates. `HodgeH (relFreeAb U) q` is Hodge
cohomology relative to the subfunctor `U`. `New.Variety.IsLocalSymbol ξ y P g m` says three things:
`g` cuts out `P` at the point `y`; `y` maps the part of `Spec R` off the preimage of `P` into `U`;
and `ξ` pulls back along `y` to `m • [dg / g]`. Here `[dg / g]` is the pull-back of
`New.Variety.symbolClass` along `g`. `P` is a predicate on points, not the subfunctor that `ξ` is
relative to; that subfunctor is the implicit `U`. For the diagonal class, `P` is the diagonal
`x.1 = x.2`, while `δ` is relative to its complement.

Notions from other files:
* `New.Variety.CutsOutLocus`: The elements `f i` of `R` cut out the locus where the point `x` of
  `X(R)` satisfies `P`: a map `α : R ⟶ C` kills every `f i` exactly when the image of `x` in `X(C)`
  satisfies `P`.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.
* `New.Variety.EtaleChart`: A chart of X: a k-algebra R with finitely many étale coordinates and a
  point y in X(R) that embeds Spec R as an open subfunctor, its `locus`.
* `New.Variety.offDiagonal`: The complement of the diagonal in X × X: pairs of points whose values
  in every field are distinct.
* `New.Variety.relFreeAb`: For a subfunctor U of a set-valued functor V, the functor to abelian
  groups ℤ[V]/ℤ[U].
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety.EtaleChart

variable {k : Type} [Field k] {X : CommAlg k ⥤ Type 1} {d : ℕ}

/-- Excision to a chart. Let `c` be a chart of `X` whose image `c.locus` is `W`, and `U` a
subfunctor of `X`. Pull-back along the point of `c`, seen as a point of `W`, is a bijection on Hodge
cohomology relative to `U`: classes on `W` relative to `U` are determined by, and may be prescribed
through, their pull-back to `c.point`. `pointMap` sends `χ : c.coordRing ⟶ B` to the image of
`c.point`; `IsCohomEquiv hodgeCoeff` (on functors whiskered by `HodgeTest.sqZeroExt`) means
bijective in every degree. -/
lemma EtaleChart.isCohomEquiv_relFreeAb_map_pointMap (c : EtaleChart d X) (U : Subfunctor X)
    {W : Subfunctor X} (hc : c.locus = W) :
    IsCohomEquiv hodgeCoeff (HodgeTest.sqZeroExt.whiskerLeft (relFreeAb.map (U := U.preimage W.ι)
      (pointMap (A := c.coordRing) ⟨c.point, hc.le c.coordRing c.point_mem_locus⟩) le_rfl)) := by
  refine hodge_excision (c.comap W.ι ⟨c.point, hc.le c.coordRing c.point_mem_locus⟩
    rfl).isOpenSubfunctor ?_
    rfl
  -- every point of `W` lies in the range of the chart
  subst hc
  rintro K - ⟨_, χ, rfl⟩ h_not_mem
  exact absurd ⟨χ, rfl⟩ h_not_mem

/-- Let `c` be a chart of `X × X` on which the differences of the first `d` and the last `d`
coordinates cut out the diagonal. Then the Hodge cohomology of its image relative to the
complement of the diagonal vanishes in degrees below `d`. -/
lemma EtaleChart.subsingleton_hodgeH_offDiagonal (c : EtaleChart (d + d) (X ⊗ X))
    (h_cut : CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd) c.point
      (c.coordinate ∘ Fin.castAdd d - c.coordinate ∘ Fin.natAdd d))
    {m : ℕ} (hm : m < d) :
    Subsingleton (HodgeH (relFreeAb ((offDiagonal X).preimage c.locus.ι)) m) := by
  -- pull-back to the universal point of `c` is injective, and there the cohomology vanishes
  obtain ⟨μ, -, hμ⟩ := c.exists_section_isCohomEquiv
  -- `h_univ`: pull-back along `μ` and restriction to where some difference is a unit is a bijection
  -- on cohomology
  obtain ⟨h_le, h_univ⟩ := hμ h_cut.preimage_fieldLocus_not
  have h_vanish : Subsingleton (H (relFreeAb (someUnitLocus (c := ⟨c.coordRing, Fin (d + d)⟩)
      (c.coordinate ∘ Fin.castAdd d - c.coordinate ∘ Fin.natAdd d))) hodgeCoeff m) :=
    hodge_vanishing_along_diagonal c.etale hm
  -- `h_vanish` enters as the instance that makes the target of this injection subsingleton
  exact (h_univ.comp_iff.mpr (c.isCohomEquiv_relFreeAb_map_pointMap (offDiagonal X) rfl)
    m).injective.subsingleton

/-- On the subfunctor `O` of `X × X`, the class `δ` is the symbol of the differences of the
coordinates of the chart `a`: every point of `O` is a pair of points `φ`, `ψ` of the chart, the
differences `f i = φ (a.coordinate i) - ψ (a.coordinate i)` cut out the diagonal there, and `δ`
pulls back to `[df / f]`. -/
structure IsDiagonalSymbolOn [CharZero k]
    (δ : HodgeH (relFreeAb (offDiagonal X)) d) (a : EtaleChart d X)
    (O : Subfunctor (X ⊗ X)) : Prop where
  /-- The first component of a point of `O` lies in the chart `a`. -/
  fst_mem_locus {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) : p.fst ∈ a.locus.obj B
  /-- The second component of a point of `O` lies in the chart `a`. -/
  snd_mem_locus {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) : p.snd ∈ a.locus.obj B
  /-- At a point `p` of `O` given by `φ` and `ψ` in the chart, the differences of the coordinates
  cut out the diagonal and `δ` is their symbol. -/
  isLocalSymbol {B : CommAlg k} {p : (X ⊗ X).obj B} (hp : p ∈ O.obj B) {φ ψ : a.coordRing ⟶ B}
    (hφ : X.map φ a.point = p.fst) (hψ : X.map ψ a.point = p.snd) :
    IsLocalSymbol δ p (fun (C : CommAlg k) (q : (X ⊗ X).obj C) ↦ q.fst = q.snd)
      (fun i : Fin d ↦ φ (a.coordinate i) - ψ (a.coordinate i)) 1

/-- A chart `a` of `X` gives a chart `V` of `X × X` near the diagonal. The point of `V` is a pair of
points `φ`, `ψ` of `a`, its coordinates are those of `φ` and `ψ`, their differences cut out the
diagonal, and `V` contains `(z, z)` for every point `z` of `a`. -/
lemma EtaleChart.exists_chart_near_diagonal (a : EtaleChart d X) :
    ∃ (V : EtaleChart (d + d) (X ⊗ X)) (φ ψ : a.coordRing ⟶ V.coordRing),
      V.point = (X.map φ a.point, X.map ψ a.point) ∧
      V.coordinate ∘ Fin.castAdd d = φ ∘ a.coordinate ∧
      V.coordinate ∘ Fin.natAdd d = ψ ∘ a.coordinate ∧
      CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd) V.point
        (V.coordinate ∘ Fin.castAdd d - V.coordinate ∘ Fin.natAdd d) ∧
      ∀ (K : CommAlg k), ∀ z ∈ a.locus.obj K, (z, z) ∈ V.locus.obj K := by
  -- `h_eq_iff`: a pair of points of `a` is diagonal iff `e` is a unit at it and the two points
  -- have the same coordinates. Take for `V` the part of `a × a` where `e` is a unit.
  obtain ⟨e, h_eq_iff⟩ := a.exists_eq_iff_coordinate_eq
  let V : EtaleChart (d + d) (X ⊗ X) := (a.prod a).away e
  let l : a.coordRing ⊗ a.coordRing ⟶ V.coordRing := CommAlg.toAway e
  have h_fst : V.coordinate ∘ Fin.castAdd d = (tensorInl ≫ l : a.coordRing ⟶ V.coordRing) ∘
    a.coordinate :=
    funext fun j ↦ congrArg l
      (Fin.append_left (fun i ↦ a.coordinate i ⊗ₜ 1) (fun i ↦ 1 ⊗ₜ a.coordinate i) j)
  have h_snd : V.coordinate ∘ Fin.natAdd d = (tensorInr ≫ l : a.coordRing ⟶ V.coordRing) ∘
    a.coordinate :=
    funext fun j ↦ congrArg l
      (Fin.append_right (fun i ↦ a.coordinate i ⊗ₜ 1) (fun i ↦ 1 ⊗ₜ a.coordinate i) j)
  refine ⟨V, tensorInl ≫ l, tensorInr ≫ l, ?_, h_fst, h_snd, fun C α ↦ ?_, fun K z hz ↦ ?_⟩
  · rw [X.map_comp_apply, X.map_comp_apply]
    -- the point of `V` is the image under `l` of the pair of points of `a × a`
    rfl
  · -- `e` is a unit on `V`, so there equal coordinates mean equal points
    have h_unit : IsUnit ((l ≫ α) e) := (CommAlg.exists_toAway_comp_iff e (l ≫ α)).mp ⟨α, rfl⟩
    have h_diff : V.coordinate ∘ Fin.castAdd d - V.coordinate ∘ Fin.natAdd d =
        fun j ↦ l (a.coordinate j ⊗ₜ 1 - 1 ⊗ₜ a.coordinate j) := by
      rw [h_fst, h_snd]
      exact funext fun j ↦ (map_sub l.hom _ _).symm
    rw [h_diff]
    -- `using!`: the point of `V` is the image of the point of `a × a` under `l` by definition.
    simpa [span_le, -map_sub, range_subset_iff] using! ((h_eq_iff C (l ≫ α)).trans (and_iff_right
      h_unit)).symm
  · -- `e` is a unit at a diagonal pair
    obtain ⟨⟨χ : a.coordRing ⊗ a.coordRing ⟶ K⟩, hχ : (X ⊗ X).map χ (a.prod a).point = (z, z)⟩ :
        (z, z) ∈ (a.prod a).locus.obj K :=
      (range_pointMap_prod a a).ge K ⟨hz, hz⟩
    have h_eq : X.map χ (a.prod a).point.fst = X.map χ (a.prod a).point.snd :=
      (congrArg Prod.fst hχ).trans (congrArg Prod.snd hχ).symm
    have h_unit : IsUnit (χ e) := ((h_eq_iff K χ).mp h_eq).left
    rw [← hχ]
    exact ((a.prod a).mem_locus_away e χ).mpr h_unit

/-- Let `X` be separated (`IsSeparatedFunctor`; here it makes `offDiagonal X` open), and let `V i`
be finitely many étale charts of `X ⊗ X` with `d + d` coordinates, such that every diagonal point
`(z, z)` with values in a field lies in some `V i`. Suppose that on each `V i` the differences of
the first `d` and last `d` coordinates cut out the diagonal. Then there is a class `δ` in degree-`d`
Hodge cohomology of `X ⊗ X` relative to `offDiagonal X` which, for every `i`, is a local symbol
(`IsLocalSymbol`) with multiplicity `1` at the point of `V i` for these coordinate differences. -/
lemma exists_isLocalSymbol_of_charts_near_diagonal [IsSeparatedFunctor X] {r : ℕ}
    (V : Fin r → EtaleChart (d + d) (X ⊗ X))
    (h_cut : ∀ i : Fin r,
      CutsOutLocus (X ⊗ X) (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd)
      (V i).point ((V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d))
    (h_near : ∀ K : CommAlg k, IsField K.carrier →
      ∀ z : X.obj K, ∃ i : Fin r, (z, z) ∈ (V i).locus.obj K) :
    ∃ δ : HodgeH (relFreeAb (offDiagonal X)) d, ∀ i : Fin r,
      IsLocalSymbol δ (V i).point (fun (C : CommAlg k) (p : (X ⊗ X).obj C) ↦ p.fst = p.snd)
        ((V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d) 1 := by
  -- The symbols of the `f i` agree on overlaps and lower cohomology vanishes, so
  -- `relFreeAb.exists_glued_class` glues them to a class on `X ⊗ X`.
  let f (i : Fin r) : Fin d → (V i).coordRing :=
    (V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d
  -- for each `i`, a class `ξ` on `V i` whose value at the point of the chart is the symbol of `f i`
  have h_class (i : Fin r) : ∃ ξ : HodgeH (relFreeAb ((offDiagonal X).preimage (V i).locus.ι)) d,
      IsLocalSymbol ξ ⟨(V i).point, (V i).point_mem_locus⟩
        (fun C (p : (V i).locus.toFunctor.obj C) ↦ p.val.fst = p.val.snd) (f i) 1 := by
    -- by excision, a class on `V i` may be prescribed through its pull-back to the point
    obtain ⟨ξ, hξ⟩ := ((V i).isCohomEquiv_relFreeAb_map_pointMap (offDiagonal X) rfl d).surjective
      ((1 : k) • symbolClass.map (relFreeAb.map _ (h_cut i).preimage_fieldLocus_not.le))
    exact ⟨ξ, h_cut i, le_rfl, hξ⟩
  choose ξ hξ using h_class
  -- hence the same description of `ξ i` at every point of `V i`
  have h_local {i : Fin r} {B : CommAlg k} {p : (X ⊗ X).obj B} {χ : (V i).coordRing ⟶ B}
      (hp : (pointMap (V i).point).app B ⟨χ⟩ = p) :
      IsLocalSymbol (ξ i) ⟨p, ⟨χ⟩, hp⟩
        (fun C (q : (V i).locus.toFunctor.obj C) ↦ q.val.fst = q.val.snd) (χ ∘ f i) 1 := by
    subst hp
    exact (hξ i).map χ
  obtain ⟨δ, hδ⟩ : ∃ δ : HodgeH (relFreeAb (offDiagonal X)) d,
      ∀ i, δ.map (relFreeAb.map (V i).locus.ι le_rfl) = ξ i := by
    refine relFreeAb.exists_glued_class ((offDiagonal X).whisker HodgeTest.sqZeroExt)
      {W | ∃ i, ∃ c : EtaleChart (d + d) (X ⊗ X),
        c.locus.whisker HodgeTest.sqZeroExt = W ∧ c.locus ≤ (V i).locus}
      ?_ ?_ (fun i ↦ (V i).locus.whisker HodgeTest.sqZeroExt) (fun i ↦ ⟨i, V i, rfl, le_rfl⟩) ?_ ξ
      fun i j ↦ ?_
    · -- the charts inside some `V i` are closed under intersection
      rintro _ ⟨i, c, rfl, hc⟩ _ ⟨_, b, rfl, -⟩
      obtain ⟨c', hc'⟩ := c.exists_locus_eq_inf b
      refine ⟨i, c', ?_, hc'.trans_le (inf_le_left.trans hc)⟩
      rw [hc']
      rfl
    · -- such a chart `c`, with the coordinates of `V i`, has differences that cut out the diagonal
      rintro _ ⟨i, c, rfl, hc⟩ m hm
      obtain ⟨⟨χ : (V i).coordRing ⟶ c.coordRing⟩, hχ⟩ := hc c.coordRing c.point_mem_locus
      have h_diff : χ ∘ f i =
          (χ ∘ (V i).coordinate) ∘ Fin.castAdd d - (χ ∘ (V i).coordinate) ∘ Fin.natAdd d :=
        funext fun j ↦ map_sub χ.hom _ _
      obtain ⟨h_cut_c, -, -⟩ := h_local hχ
      rw [h_diff] at h_cut_c
      exact ((V i).restrict hχ c.injective c.isOpenSubfunctor).subsingleton_hodgeH_offDiagonal
        h_cut_c hm
    · -- the `V i` and the complement of the diagonal are open and cover all field points
      refine hasZariskiDescent_hodgeCoeff (isZariskiLocallyTop_of_open_cover fun K hK ⟨z, w⟩ ↦ ?_)
      obtain rfl | h_ne := eq_or_ne z w
      · obtain ⟨i, hi⟩ := h_near K hK z
        exact ⟨(V i).locus, (V i).isOpenSubfunctor, hi, le_sup_of_le_left (le_sSup ⟨i, rfl⟩)⟩
      · exact ⟨offDiagonal X, isOpenSubfunctor_offDiagonal, mem_offDiagonal_of_ne hK h_ne,
        le_sup_right⟩
    · -- the overlap is a chart `c`; both sequences cut out the diagonal at `c.point`, so their
      -- symbols agree there (`EtaleChart.symbolClass_eq_of_cutsOutLocus`)
      obtain ⟨c, hc⟩ := (V i).exists_locus_eq_inf (V j)
      obtain ⟨⟨⟨χ⟩, hχ⟩, ⟨χ'⟩, hχ'⟩ := hc.le c.coordRing c.point_mem_locus
      obtain ⟨h_cut_i, h_le, h_symb⟩ := h_local hχ
      obtain ⟨h_cut_j, h_le', h_symb'⟩ := h_local hχ'
      -- `erw`: the points of `(V i).locus` are a subtype here and values of the subfunctor there.
      erw [c.symbolClass_eq_of_cutsOutLocus h_cut_i h_cut_j, ← h_symb'] at h_symb
      -- a class on the overlap is determined by its value at `c.point`; on each side, restriction
      -- to the overlap followed by that value is the value in `h_symb`
      refine (c.isCohomEquiv_relFreeAb_map_pointMap (offDiagonal X) hc d).injective
        (.trans ?_ (h_symb.trans (.symm ?_)))
      · refine (HodgeH.map_comp _ (relFreeAb.restrict _ (by simp)) (ξ i)).symm.trans ?_
        rw [relFreeAb.map_comp_map]
        rfl
      · refine (HodgeH.map_comp _ (relFreeAb.restrict _ (by simp)) (ξ j)).symm.trans ?_
        rw [relFreeAb.map_comp_map]
        rfl
  -- `δ` restricts to `ξ i` on `V i`, so it has the local description of `ξ i` there
  refine ⟨δ, fun i ↦ ⟨h_cut i, le_rfl, ?_⟩⟩
  obtain ⟨h_cut_i, h_le, h_symb⟩ := hξ i
  rwa [← hδ, ← δ.map_comp _ (relFreeAb.map _ le_rfl), relFreeAb.map_comp_map] at h_symb

/-- The class of the diagonal. If `X` has an atlas of dimension `d`, there is a Hodge class `δ` of
degree `d` on `X × X` relative to the complement of the diagonal, such that every point `z` of
`X` in a field has a chart `a` and an open `O ∋ (z, z)` on which `δ` is the symbol of the
differences of the coordinates of `a`. -/
lemma exists_diagonal_class [CharZero k] (hX : HasAtlas d X) :
    ∃ δ : HodgeH (relFreeAb (offDiagonal X)) d,
      ∀ (K : CommAlg k) (z : X.obj K), IsField K.carrier →
        ∃ (a : EtaleChart d X) (O : Subfunctor (X ⊗ X)),
          IsOpenSubfunctor O ∧
          (z, z) ∈ O.obj K ∧
          IsDiagonalSymbolOn δ a O := by
  -- Each chart `a i` of the atlas gives a chart `V i` of `X × X` near the diagonal. Glue the
  -- symbols of the differences of the coordinates on the `V i`.
  obtain ⟨r, a, h_cover⟩ := hX.exists_finite_charts
  choose V φ₀ ψ₀ h_point h_fst h_snd h_cut h_diag using fun i ↦ (a i).exists_chart_near_diagonal
  have h_near (K : CommAlg k) (hK : IsField K.carrier) (z : X.obj K) :
      ∃ i, (z, z) ∈ (V i).locus.obj K :=
    (h_cover K hK z).imp fun i hz ↦ h_diag i K z hz
  obtain ⟨δ, hδ⟩ := exists_isLocalSymbol_of_charts_near_diagonal V h_cut h_near
  refine ⟨δ, fun K z hK ↦ ?_⟩
  obtain ⟨i, hi⟩ := h_near K hK z
  -- a point `χ` of `V i` is the pair of the points `φ₀ i ≫ χ` and `ψ₀ i ≫ χ` of `a i`
  have h_pair {B : CommAlg k} (χ : (V i).coordRing ⟶ B) : (pointMap (V i).point).app B ⟨χ⟩ =
      (X.map (φ₀ i ≫ χ) (a i).point, X.map (ψ₀ i ≫ χ) (a i).point) := by
    rw [h_point, X.map_comp_apply, X.map_comp_apply]
    rfl
  refine ⟨a i, (V i).locus, (V i).isOpenSubfunctor, hi, ?_, ?_, ?_⟩
  · rintro B _ ⟨⟨χ⟩, rfl⟩
    exact ⟨⟨φ₀ i ≫ χ⟩, (congrArg Prod.fst (h_pair χ)).symm⟩
  · rintro B _ ⟨⟨χ⟩, rfl⟩
    exact ⟨⟨ψ₀ i ≫ χ⟩, (congrArg Prod.snd (h_pair χ)).symm⟩
  · rintro B _ ⟨⟨χ : (V i).coordRing ⟶ B⟩, rfl⟩ φ ψ hφ hψ
    obtain rfl : φ = φ₀ i ≫ χ := (a i).injective B (hφ.trans (congrArg Prod.fst (h_pair χ)))
    obtain rfl : ψ = ψ₀ i ≫ χ := (a i).injective B (hψ.trans (congrArg Prod.snd (h_pair χ)))
    have h_diff : (fun j ↦ (φ₀ i ≫ χ) ((a i).coordinate j) - (ψ₀ i ≫ χ) ((a i).coordinate j)) =
        χ ∘ ((V i).coordinate ∘ Fin.castAdd d - (V i).coordinate ∘ Fin.natAdd d) := by
      rw [h_fst, h_snd]
      exact funext fun j ↦ (map_sub χ.hom _ _).symm
    rw [h_diff]
    exact (hδ i).map χ

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Hodge.FixedPointFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HodgeTest end GRHReadable.New.Variety.HodgeTest
namespace GRHReadable.New.Variety.SqZeroExt end GRHReadable.New.Variety.SqZeroExt
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reduced coincidences and the fixed point formula in Hodge cohomology

Let `W`, `X` be functors from `k`-algebras to sets (`New.Variety.CommAlg k ⥤ Type 1`), standing for
schemes, and let `u c : W ⟶ X` be two maps. A coincidence is a point `x` of `W` with `c x = u x`.
The file proves the fixed point formula in Hodge cohomology `Hdg^d(W)`, that is
`HodgeH (freeAb.obj W) d`, computed on square-zero extensions `A ⊕ M`: a pulled-back diagonal class
is a sum of point classes `New.Variety.pointClass d w` over the coincidences, weighted by Jacobian
determinants. If `k` is algebraically closed, `X` is separated, every `k[ε]`-valued coincidence is
constant and finitely many charts of `W` contain all field-valued coincidences, then the
coincidences form a finite set of rational points, which carry these local terms.

## Main definitions and results

* `New.Variety.ConstIfCoincident`, `New.Variety.IsCoincidenceSet`: reduced coincidences, and a
  finite set of rational points that lists them all.
* `New.Variety.HasJacobianRatio`: the local term, the determinant of `(t du - dc) (du - dc)⁻¹`.
* `New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`: a tangent polynomial `P` with `P 1 ≠ 0`
  gives this term as `P t / P 1`; by `New.Variety.IsTangentPoly.constIfCoincident` the coincidences
  at that point are then reduced.
* `New.Variety.scaledGraph`: the graph of `(u, c)` twisted by the scaling of `M` by `t` in the first
  factor.
* `New.Variety.exists_diagonal_local_terms`: the class `δ` of the diagonal, pulled back along this
  twisted graph, is `∑ n w • pointClass d w` over the coincidences `w` of `u` and `c`, where `n w`
  is the determinant of a matrix `N` with `t du - dc = N (du - dc)` at `w`
  (`New.Variety.HasJacobianRatio`).
* `New.Variety.IsPointSum.cup_pointClass`: the external product of the class of a point of `X` and
  the class of a point of a curve is the class of the product point.

Notions from other files:
* `New.Variety.HodgeH`: Hodge cohomology: for a functor N from k-algebras to abelian groups, Ext^q
  from (A, M) ↦ N(A ⊕ M) to (A, M) ↦ ⋀_A M, in functors on pairs.
* `New.Variety.symbolClass`: The Grothendieck symbol [dT/T] in Hdg^d(𝔸^d, 𝔸^d ∖ 0); its pull-back
  along a tuple f of functions is the symbol [df/f].
* `New.Variety.IsPointSum`: A relative class has multiplicity n z at each z in s: on some chart
  containing z it restricts to n z times the symbol [dg / g] of functions g that cut out z.
* `New.Variety.IsTangentPoly`: at a point `y ∈ W(k)`, the tangent map `dc` on the tangent space of
  dimension `d` is injective, `du = dc ∘ B`, and `P t = P 0 * det (1 - t B)`.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.offPoints`: for a set s of k-points of X, the subfunctor of the points none of whose
  values in fields comes from s.
* `New.Variety.exteriorAlg`, `CategoryTheory.Functor.mulPairing`: the exterior algebra ⋀_A M of a
  pair (A, M), and the pairing given by its multiplication (the wedge product of coefficients in the
  cup product).
* `New.Variety.freeAb.prod`: for set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y], [(x,
  y)] ↦ [x] ⊗ [y].

## Relation to the literature

Known result: the fixed point formula in Hodge cohomology, with local terms computed by
Grothendieck symbols. Here the setting is characteristic 0 and smooth separated varieties with a
finite atlas, with cohomology taken as Ext of functors. The class of the diagonal and Künneth
surjectivity for X×X are not proved here; they come from `exists_diagonal_class` and `kunneth` in
other files. Here the point classes are multiplied for a product with a curve, and the pull-back of
the diagonal class along reduced coincidences is given as a weighted sum of point classes. Source:
Stacks Project, tags 0BEC (Künneth) and 0G82 (Gysin maps); A. Chatzistamatiou, K. Rülling, Higher
direct images of the structure sheaf in positive characteristic, Algebra & Number Theory 5 (2011)
693-775, sections 2-3; V. Srinivas, Gysin maps and cycle classes for Hodge cohomology, Proc. Indian
Acad. Sci. Math. Sci. 103 (1993) 209-247; Hartshorne, Residues and Duality (1966) III.9 for the
symbol.

See also `Lib.Cohomology.WoodsHole` and `Lib.Cohomology.PointClass.LinearIndependence`.
-/

namespace New.Variety

/-!
## Reduced coincidences and their Jacobian determinants

A chart `New.Variety.EtaleChart d X` is an affine open of `X` with `d` étale coordinates, given by a
ring `R` and a point of `X` in `R`; its locus `New.Variety.EtaleChart.locus` is the open subfunctor
of the points that come from `R`. Tangent vectors are `k[ε]`-points; `New.Variety.SqZeroExt.fst` is
the map `k ⊕ M → k` (so `k[ε] → k`) and `New.Variety.structureMap` the structure map of a
`k`-algebra.
-/

section IsolatedCoincidences

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.TrivSqZeroExt _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Variety.SqZeroExt _root_.CategoryTheory.NatTrans _root_.DualNumber _root_.Module _root_.Matrix.Module

variable {k E : Type} {d : ℕ} [Field k] {W X : CommAlg k ⥤ Type 1} [Field E] [Algebra E k]

/-- For a scalar `t` of `k`, the number `n` is `det ((t du - dc) (du - dc)⁻¹)` at `w`: in every
chart `A` of `X` that contains `c w` there is a matrix `N` of determinant `n` with
`t du v - dc v = N (du v - dc v)` for all tangent vectors `v` at `w`, where `ξ` gives the
coordinates of a tangent vector in `A`. Here `X` is a functor on `E`-algebras, and `u`, `c` map
`W` to `X` read on `k`-algebras (`restrictAlg E k ⋙ X`). -/
def HasJacobianRatio {X : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg E k ⋙ X) (d : ℕ) (t n : k)
    (w : W.obj (CommAlgCat.of k k)) : Prop :=
  ∀ A : EtaleChart d X,
    c.app (CommAlgCat.of k k) w ∈ A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)) →
    let ξ (γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])) (i : Fin d) : k :=
      (γ (A.coordinate i)).snd
    ∃ N : Matrix (Fin d) (Fin d) k, N.det = n ∧
      ∀ (v : W.obj (CommAlgCat.of k k[ε]))
        (α γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
        W.map SqZeroExt.fst v = w →
        X.map α A.point = u.app (CommAlgCat.of k k[ε]) v →
        X.map γ A.point = c.app (CommAlgCat.of k k[ε]) v →
        t • ξ α - ξ γ = N *ᵥ (ξ α - ξ γ)

end IsolatedCoincidences

/-!
## Local terms of the diagonal class at simple coincidences

The pull-back of the diagonal class along the twisted graph `scaledGraph t u c` is a sum of point
classes over the coincidences of `u` and `c`. Near one coincidence the computation is the
transformation law `New.Variety.symbolClass_transformation` for Grothendieck symbols.
-/

section FixedPointFormula

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.RingHom _root_.GRHReadable.Ideal _root_.Ideal _root_.TrivSqZeroExt _root_.CommAlgCat _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.HodgeTest _root_.Field

variable {k : Type} [Field k] [CharZero k] {d : ℕ} {W X : CommAlg k ⥤ Type 1}

/-- The graph of the pair `(u, c)` twisted by `t` in the first factor. For a scalar `t` of `k`
and maps `u c : W ⟶ X`, it is the natural map `W(A ⊕ M) → X(A ⊕ M) × X(A ⊕ M)` on square-zero
extensions, `w ↦ (u (s_t w), c w)`, where `s_t : A ⊕ M → A ⊕ M` is `(a, m) ↦ (a, t m)`. -/
def scaledGraph (t : k) (u c : W ⟶ X) : sqZeroExt ⋙ W ⟶ sqZeroExt ⋙ X ⊗ sqZeroExt ⋙ X :=
  CartesianMonoidalCategory.lift (scaleModule t (HodgeTest.sqZeroExt ⋙ W) ≫ sqZeroExt.whiskerLeft u)
    (sqZeroExt.whiskerLeft c)

end FixedPointFormula

end New.Variety

/-!
## The product of a point class with a point class of a curve

`New.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`New.Variety.HodgeH`) the external
product (`New.Variety.cup`) of the classes `New.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`New.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.PointClass.ProjectiveSpace
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Projective `d`-space over `k`: the functor sending `A` to the unimodular vectors in
`A ^ (d + 1)` modulo units of `A`. These are the points of the scheme `ℙ^d` whose line bundle is
trivial; no sheafification is made. -/
def New.Variety.projSpace : CommAlg k ⥤ Type 1 where
  -- Unimodular vectors of length `d + 1`, up to scaling by a unit.
  obj A := Quot ((MulAction.orbitRel Aˣ (Fin (d + 1) → A)).comap
    (·.1.1 : @unimodular k _ (d + 1) A → Fin (d + 1) → A))
  -- Vectors that differ by the unit `u` are sent to vectors that differ by the unit `f u`.
  map f := ↾Quot.map (unimodular.toFunctor.map f) fun _ _ ⟨u, h⟩ ↦ ⟨u.map _, by
    simpa [Units.smul_def, _root_.funext_iff] using! congr(f ∘ $h)⟩
  map_id _ := by
    ext ⟨⟩
    rfl
  map_comp _ _ := by
    ext ⟨⟩
    rfl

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


