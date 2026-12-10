-- Prove2me | Definitions.hex_21.hex_fe.Def_GRHReadableT063
-- name    : GRHReadableT063
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:21:53.122257+00:00
-- url     : https://prove2.me/theorems/21fe4840-3056-5ed8-af10-e77fadc3d3c1
-- title:
--   Definitions bundle GRHReadableT063 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 137 declarations of that development: 5 definitions, 2 inductive types or structures, 1 instance, 128 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.CMLattice.IsComplexMultiplicationData`, `GRHReadable.New.CMLattice.IsIntegralEvenExpansion`, `GRHReadable.New.CMLattice.integralSeriesRing`, `GRHReadable.New.Filling.termDisc`, `GRHReadable.New.Filling.unipotentChar`, `GRHReadable.New.QuadField.latticeEquiv`, `GRHReadable.New.congruencePart`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Reduction.DefiniteClassSums`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.CM.ChowlaSelberg`, `Lib.CM.ConjugateCurve`, `Lib.CM.FiniteLattices`, `Lib.CM.FormalGroup.IntegralParameter`, `Lib.CM.GoodReduction`, `Lib.CM.Integrality.Doubling`, `Lib.CM.Integrality.IntegralSections`, `Lib.CM.Integrality.TorsionValues`, `Lib.CM.Sigma.ThetaSections`, `Lib.ClassField.HeckeL.ContinuationAtOne`, `Lib.GLn.SchurModule.WeylKernel`, `Lib.General.Algebra.SeriesBounds`, `Lib.LocalGL.Iwahori.QuadraticRelation`, `Lib.Weil.Construction.VacuumProjections`, `Lib.Weil.MixedModel.NamedData`, `New.Spanning.Unfolding.Setup`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047`, `GRHReadableT048` and `GRHReadableT049` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT079`, `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT084` and `GRHReadableT090`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048
import Definitions.hex_e7.hex_88.Def_GRHReadableT049

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Transference, first minima and short bases of lattices of hermitian spaces

Minkowski's bound and weak transference in a Euclidean space `E` of dimension `m` give short vectors
and a covering radius for a subgroup `Λ` whose dual has no nonzero vectors shorter than `ρ > 0`. For
a hermitian space `V` with a point, the lattice of `V` defines a first minimum, cut off at `1`, and
a height on the adelic unitary group, against which growth and decay are measured.

## Main definitions and results

* `New.weak_transference`: if `m ≥ 1`, `Λ` has a nonzero vector shorter than `2 m / ρ`.
* `New.weak_transference_covering_radius`: every vector is within `m ^ 2 / ρ` of `Λ`.
* `New.Space.archCoords`, `New.Space.firstMinimum`, `New.Space.height`: the archimedean coordinates
  of a rational vector, the first minimum of the lattice cut off at `1`, and the inverse of the
  first minimum of the moved space `V.move g`, the height at `g`.
* `New.Space.IsModerate`, `New.Space.IsRapid`: moderate growth and rapid decay against the height.
* `New.Space.form_eq_zero_of_norm_mul_lt_one`, `New.Space.firstMinimum_move_eq_one`,
  `New.Space.firstMinimum_pos`: lattice vectors whose lengths have product below `1` are orthogonal;
  the minimum is `1` in a definite space, and positive in any space as the lattice is discrete. The
  comparison of heights on `Γ g Ξ` for compact `Ξ` is `New.Space.exists_height_le_mul` in
  `Lib.Adelic.AutomorphicForms.Basic`.
* `New.Space.exists_short_basis`: the lattice contains a basis of vectors of length at most a
  constant over the first minimum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over a CM field E (class
  `CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(s) at the infinite places and 1 at the finite
  places; `V.move g` is (J, xg).
* `New.G`: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places.
* `New.Space.vecAtPoint`: for a space (J, x), the adelic coordinates x⁻¹y of a vector y in E^n.
* `New.Space.baseLattice`: for a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of
  E^n.
* `New.Space.sum`: for spaces V, W with signs s, t, the space with concatenated signs whose matrix
  and point are the block diagonal sums of those of V and W.

## Relation to the literature

Known result: Transference theorem for the covering radius of a lattice against its dual's first
minimum. The constant here is m squared in dimension m, where the sharp forms have a constant linear
in m. The result holds for any subgroup of a Euclidean space whose dual has no short nonzero vector,
and is proved by projecting along a short vector. Source: Lagarias-Lenstra-Schnorr, Korkin-Zolotarev
bases and successive minima of a lattice and its reciprocal lattice, Combinatorica 10 (1990); sharp
forms in Banaszczyk, Math. Ann. 296 (1993), and Miller-Stephens-Davidowitz, Kissing numbers and
transference theorems from generalized tail bounds, SIAM J. Discrete Math. 33 (2019).

See also `Lib.Adelic.AutomorphicForms.Cuspidality` and `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-!
## Weak transference: Minkowski's bound and the covering radius

Geometry of numbers in a Euclidean space `E` of dimension `m`, for a subgroup `Λ` whose dual has no
nonzero vectors shorter than `ρ > 0`. This hypothesis forces `Λ` to span `E`, but `Λ` need not be
discrete.
-/

/-!
## Dilations, first minimum, height, moderate and rapid functions

* `New.dilationGroup`: pairs `(g, c)` of a unitary matrix `g` and a unit `c` such that `g` scales
  the columns of a matrix `A` by `c` and satisfies `wᴴ J (g v) = wᴴ J v` for `v`, `w` orthogonal to
  `A`, that is, acts trivially on the orthogonal complement modulo its radical.
-/

/-!
## The first minimum: bounds, positivity, orthogonality of short vectors

A space `V` (`New.Space`) with point `x` gives a lattice `New.Space.baseLattice` in `E ^ n` and a
length `‖V.archCoords y‖` (`New.Space.archCoords`), from the finite and the infinite part of the
coordinates `x⁻¹ y` (`New.Space.vecAtPoint`) respectively.

* `New.Space.form_eq_zero_of_norm_mul_lt_one`: lattice vectors with product of lengths below `1` are
  orthogonal, as the value of the form is an algebraic integer (`New.Space.isIntegral_form`) that
  is small at every infinite place (`New.Space.norm_form_le_norm_archCoords_mul`).
-/

section FirstMinimum

open _root_.EuclideanSpace _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

/-! ### The first minimum and comparison of lengths -/

/-- If the coordinates of `ξ` in `V` are `N • k` times those of `η` in `W`, with `k` of operator
norm at most `c` at each infinite place, then `ξ` is a lattice vector if `η` is one and `N * k` is
integral at the finite places, and the length of `ξ` is at most `N * c` times that of `η`. -/
lemma mem_and_norm_le_of_vecAtPoint [DecidableEq m] (ξ : n → E)
    {t : m → ℤˣ} (W : Space E m t) (η : m → E) (k : Matrix n m (𝔸 E)) (N : ℕ) {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ((∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ :=
  ⟨mem_baseLattice_of_vecAtPoint_eq h_crd, norm_archCoords_le_of_vecAtPoint_eq hk_norm h_crd⟩

/-! ### Lower bounds for the first minimum -/

end New.Space

end FirstMinimum

/-!
## Short bases of lattices by transference

The lattice `L` of a hermitian space `V` contains a basis of `E ^ n` whose lengths are bounded by a
constant over the first minimum. For a nonzero `d` in the different, the dual of `2 d⁻¹ L` has no
nonzero vector shorter than the first minimum, as `L` is unimodular. So transference applies to
`2 d⁻¹ L`.
-/

section ShortBasis

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.RealInnerProductSpace _root_.Prod

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

/-- Let `V` be a hermitian space with a point, `d` a nonzero element of the different of `E`, and
`x` a nonzero vector of the Euclidean space indexed by the infinite places and `n`. Suppose the
real inner product of `x` with `V.archCoords ((2 / d) ξ)` is an integer for every `ξ` in
`V.baseLattice = E^n ∩ x_f Ô^n`. Here `V.archCoords` sends a vector to the archimedean components of
its image under the inverse of the point. Then `‖x‖ ≥ V.firstMinimum`, which is
`min(1, least length of a nonzero lattice vector)`. -/
lemma firstMinimum_le_norm_of_inner_int {d : 𝓞 E} (hd : d ≠ 0)
    (h_diff : d ∈ differentIdeal ℤ (𝓞 E)) {x : EuclideanSpace ℂ (InfinitePlace E × n)}
    (hx_ne : x ≠ 0)
    (h_int : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ = k) :
    V.firstMinimum ≤ ‖x‖ := by
  -- With `t = (x_V⁻¹)ᴴ (x / star d)` at the infinite places (x_V the point of `V`), pairing with
  -- `x` becomes a dot product with `t`. It will turn out that `t = J a` at the infinite places,
  -- with `d • a` in the lattice and as long as `x`.
  let t : n → 𝔸 E := V.x⁻¹.1ᴴ *ᵥ fun i : n ↦
    (fun w : InfinitePlace E ↦ x ⟨w, i⟩ / star (Φ w d), 0)
  have h_pair (ξ : n → E) :
      ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ =
        ∑ w : InfinitePlace E, 2 * ((star (toAdele ∘ ξ) ⬝ᵥ t).1 w).re := by
    rw [inner_archCoords_two_div_smul]
    simp [t, ↓← star_mulVec_dotProduct, vecAtPoint, dotProduct, fst_sum]
  -- Every rational vector has a multiple in the lattice, so the coordinates of `t` pair rationally
  -- with `E`. Hence they come from `E`: `t` is `V.J *ᵥ a` at the infinite places.
  have h_rat (i : n) (b : E) : ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = q := by
    obtain ⟨M, hM, h_mem⟩ := V.exists_smul_mem_baseLattice (Pi.single i (star b))
    obtain ⟨k, hk⟩ := h_int _ h_mem
    have h_eq : (M : ℝ) * ∑ w : InfinitePlace E, 2 * (Φ w b * (t i).1 w).re = k := by
      rw [smul_comm, map_nsmul, inner_smul_right_eq_smul, h_pair, nsmul_eq_mul] at hk
      simpa [dotProduct, Pi.single_apply, apply_ite] using hk
    exact ⟨k / M, by simp [← h_eq, hM]⟩
  choose c hc using fun i : n ↦ exists_eq_Φ_of_forall_sum_re_rat (h_rat i)
  obtain ⟨a, rfl⟩ : ∃ a : n → E, V.J *ᵥ a = c := mulVec_surjective_iff_isUnit.2 V.isUnit_J c
  -- Apply `(x_V)ᴴ` to `t = J a` at `w`: by `map_J` the sides agree up to the factor `d` and the
  -- signs `s`.
  have h_abs (w : InfinitePlace E) (i : n) :
      ‖x ⟨w, i⟩‖ = ‖Φ w d.val * (V.vecAtPoint a i).1 w‖ := by
    have h_left : ((V.x.1ᴴ *ᵥ t) i).1 w = x ⟨w, i⟩ / star (Φ w d) := by
      simp [t, ← conjTranspose_mul]
    have h_right : ((V.x.1ᴴ *ᵥ t) i).1 w = (s i : ℤ) * (V.vecAtPoint a i).1 w := by
      trans ((V.x.1ᴴ *ᵥ V.J.map toAdele *ᵥ toAdele ∘ a) i).1 w
      · simp [mulVec, hc, dotProduct, fst_sum]
      · simp [map_J, ← mul_assoc, ← conjTranspose_mul, ← (diagonal _).mulVec_mulVec, vecAtPoint,
          stdForm, mulVec_diagonal]
    rw [h_left, div_eq_iff (by simp [hd])] at h_right
    simp [h_right, abs_unit_intCast, mul_comm]
  have h_norm : ‖x‖ = ‖V.archCoords (d.val • a)‖ := by
    simp [PiLp.norm_eq_of_L2, archCoords, h_abs, -algebraMap_smul]
  rw [h_norm]
  refine V.firstMinimum_le (fun i ↦ ?_) fun h0 ↦ hx_ne (by simpa [h0] using h_norm)
  -- It remains to see that `d • a` is in the lattice, which holds as ξᴴJa has integral trace for
  -- ξ in the lattice.
  refine V.smul_mem_baseLattice_of_trace_int h_diff (fun ξ hξ ↦ ?_) i
  obtain ⟨k, hk⟩ := h_int ξ hξ
  refine ⟨k, ?_⟩
  calc (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ)
    _ = ∑ w : InfinitePlace E, 2 * (Φ w (star ξ ⬝ᵥ V.J *ᵥ a)).re := trace_eq_sum_Φ _
    _ = ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ := by simp [h_pair, hc, dotProduct, fst_sum]
    _ = k := hk

/-- Approximation by lattice vectors. Let `d` be a nonzero element of the different of `E`. Every
point `u` of the archimedean coordinate space lies within `(2 f n)² / λ` of the archimedean
coordinates of `(2 / d) a` for some `a` in the lattice `V.baseLattice`. Here `n` in the bound means
`Fintype.card n`, and `f` is the number of infinite places. `λ` is the first minimum
`V.firstMinimum` of `V`, cut off at `1`. -/
lemma exists_norm_sub_archCoords_le {d : 𝓞 E} (hd : d ≠ 0) (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    (u : EuclideanSpace ℂ (InfinitePlace E × n)) :
    ∃ a ∈ V.baseLattice, ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
      (2 * (Core.numInfPlaces E * Fintype.card n)) ^ 2 / V.firstMinimum := by
  -- Transference for `2 d⁻¹ L` in the coordinate space, of real dimension `2 f n`; a nonzero
  -- vector of its dual has length at least `V.firstMinimum`.
  let Λ : Submodule ℤ (EuclideanSpace ℂ (InfinitePlace E × n)) :=
    (V.baseLattice.map
      (.mk' (fun ξ : n → E ↦ V.archCoords ((2 / d.val) • ξ)) (by simp))).toIntSubmodule
  have h_dual (x : EuclideanSpace ℂ (InfinitePlace E × n))
      (hx : x ∈ LinearMap.BilinForm.dualSubmodule (innerₗ _) Λ) (hx_ne : x ≠ 0) :
      V.firstMinimum ≤ ‖x‖ :=
    V.firstMinimum_le_norm_of_inner_int hd h_diff hx_ne fun ξ hξ ↦
      let ⟨k, hk⟩ := hx _ ⟨ξ, hξ, rfl⟩
      ⟨k, by simpa using hk.symm⟩
  simpa [Λ, ← mem_toAddSubgroup, finrank_real_of_complex] using
    weak_transference_covering_radius Λ V.firstMinimum_pos h_dual u

/-- Short bases. `V` is a hermitian space with a point: a matrix `J` over `E` and `x ∈ GL_n(𝔸)` with
`xᴴJx` equal to `diag(s)` at the infinite places and `1` at the finite places. Let `N ≠ 0` be a
natural number in the different of `E`. The lattice `V.baseLattice` contains a basis of `E ^ n`, the
columns of `Y`, whose vectors `y` have length `‖V.archCoords y‖` at most `6 N (f n)² / λ`. Here `n`
in the bound means `Fintype.card n`, `f` is the number of infinite places and `λ` the first minimum
of `V`, cut off at `1`. The constant `shortBasisConst E n N` is `N / 2` times the transference bound
`3 (2 f n)²` in real dimension `2 f n`. -/
lemma exists_short_basis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum) := by
  -- The vectors `(2 / N) a`, for `a` in the lattice, come within `r` of every point. So those of
  -- length at most `3 r` span, and then `a` has length at most `3 r N / 2`.
  suffices h_top : span E (V.latticeBall (shortBasisConst E n N / V.firstMinimum)) = ⊤ from
    exists_GL_col_mem_of_span _ h_top.ge
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  let r : ℝ := (2 * (Core.numInfPlaces E * card n)) ^ 2 / V.firstMinimum
  have hr : 0 < r := div_pos (by positivity) V.firstMinimum_pos
  have h_scale (a : n → E) :
      V.archCoords ((2 / (N : 𝓞 E).val) • a) = (2 / N : ℝ) • V.archCoords a := by
    simp [div_eq_inv_mul, mul_smul, map_inv_natCast_smul _ E ℝ, two_smul]
  have hN : (0 : ℝ) < N := mod_cast NeZero.pos N
  have h_span : span ℝ {x ∈ (fun a : n → E ↦ (2 / N : ℝ) • V.archCoords a) '' V.baseLattice |
      ‖x‖ ≤ 3 * r} = ⊤ :=
    span_norm_le_eq_top_of_covering hr fun u ↦
      let ⟨a, ha, h_near⟩ := V.exists_norm_sub_archCoords_le NeZero.out h_diff u
      ⟨_, ⟨a, ha, (h_scale a).symm⟩, h_near⟩
  refine V.span_eq_top_of_span_archCoords (top_unique (h_span.ge.trans (span_le.2 ?_)))
  rintro _ ⟨⟨a, ha, rfl⟩, h_short⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h_short
  refine smul_mem _ _ (subset_span ⟨a, ⟨ha, ?_⟩, rfl⟩)
  calc ‖V.archCoords a‖
    _ ≤ (2 / N : ℝ)⁻¹ * (3 * r) := (le_inv_mul_iff₀ (by positivity)).2 h_short
    _ = shortBasisConst E n N / V.firstMinimum := by
      simp [r, shortBasisConst]
      field

end New.Space

end ShortBasis

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mahler's criterion for hermitian spaces and class sums for definite spaces

For a hermitian space `V : New.Space E n s`, the rational unitary group embeds in the adelic unitary
group `New.G E s` with image `V.Γ`, and in its finite part with image `V.Γf`. Mahler's criterion
follows from short bases, whose Gram matrices take finitely many values. It gives compactness modulo
the rational points when all signs agree. For the signs `1`, it also gives finiteness of classes.
For such a space, the integral over `Γ \ G` of a suitable invariant function is then a class
sum. Here `K₀` is `New.stdLevel`, and `New.classSum` sums over the double cosets `Γf \ G_f / K` with
weights `1 / #(Γf ∩ g K g⁻¹)`.

## Main definitions and results

* `New.Space.mahler_criterion`: Mahler's criterion; the `g` of bounded height lie in `V.Γ * C` for
  one compact set `C`.
* `New.Space.isCocompact_of_definite`: if all signs agree, the adelic group is compact modulo
  `V.Γ`. `New.Space.isCocompact_Gamma` is the case of the signs `1`.
* `New.Space.isCocompact_finitePart`: for the signs `1`, the finite part of the group is
  compact modulo `V.Γf`.
* `New.Space.hasFiniteType_of_isLevel`: for the signs `1`, finitely many classes with finite
  stabilisers.
* `New.Space.integral_quotMeasure_eq_classSum`: take a space with signs `1` and a continuous, left
  `Γ`-invariant function on `G`. Suppose that its average over the infinite places is fixed under
  right translation by an open `K ≤ K₀`. Then its integral over `Γ \ G` is `[K₀ : K]⁻¹` times the
  class sum of this average. `New.Space.classIntegral_eq_integral` is the case of functions of the
  finite part.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), with s the signs, at the infinite places and 1 at the finite places.
* `New.Space.move`: the space `V.move g` is the space with the same J and the point x g; its lattice
  `baseLattice` is the lattice at `g`, and the norm of `archCoords u` is the length of u at `g`.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.IsLevel`: an open subgroup of `K₀`, with index `New.stdLevelIndex` in `K₀`.

## Relation to the literature

Known; see `Lib.Adelic.Reduction.FiniteVolume` and `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-!
## Mahler compactness, and finiteness of classes in the definite case

`V` is a matrix `J` over `E` with an adelic point `x`. `New.G E s` is the unitary group of the
standard form. `V.ratEmbed γ = x⁻¹ γ x` embeds `U(J)(E)` in it with image `V.Γ` (finite parts:
`V.Γf`), and `V.toRatCoords g = x g x⁻¹`.
-/

section MahlerSpace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.QuotientGroup _root_.PiLp _root_.ConjAct
open scoped _root_.Pointwise

namespace New.Space

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

/-- For a hermitian space `V` with a point, there is a constant `c` such that for every `g` in
`G E s` some basis of `Eⁿ`, the columns of `Y`, lies in `(V.move g).latticeBall (c * V.height g)`.
That is, each column is a vector of the base lattice of the moved space `V.move g` (the same form
with the point `V.x * g`) whose length `‖archCoords y‖` in that space is at most `c * V.height g`.
Here `V.height g = 1 / λ`, where `λ` is the first minimum of `V.move g` cut off at `1`. -/
lemma exists_short_basis_matrix :
    ∃ c : ℕ, ∀ g : G E s, ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ (V.move g).latticeBall (c * V.height g) :=
  ⟨shortBasisConst E n (Ideal.absNorm (differentIdeal ℤ (𝓞 E))),
    fun g ↦ (V.move g).exists_short_basis (Ideal.absNorm_mem (differentIdeal ℤ (𝓞 E)))⟩

/-- One half of the Mahler–Godement compactness criterion, for the unitary group of a hermitian
space: for each real `R` there is a compact subset `C` of the adelic unitary group `G E s` such that
every `g` with `V.height g ≤ R` has `γ * g ∈ C` for some `γ` in the group `V.Γ` of rational points
(the elements `x⁻¹γx`, with `x` the point of `V` and `γ` in the rational unitary group of `V.J`).
Here `V.height g = 1/λ`, where `λ` is the first minimum of the moved space `V.move g` cut off at `1`
(`firstMinimum`). -/
lemma mahler_criterion (R : ℝ) :
    ∃ C : Set (G E s), IsCompact C ∧ ∀ g : G E s, V.height g ≤ R → ∃ γ ∈ V.Γ, γ * g ∈ C := by
  -- At a point `g` of height at most `R` the lattice holds a basis `Y` of length at most `c * R`.
  -- So `(x g)⁻¹ Y`, with `x` the point of `V`, lies in a compact box, and `Y` is a bounded rational
  -- frame in the sense of `exists_isCompact_of_bounded_frame`.
  obtain ⟨c, h_short⟩ := V.exists_short_basis_matrix
  let box : Set (Matrix n n (𝔸 E)) := Set.matrix (Metric.closedBall 0 (c * R) ×ˢ Ô E)
  obtain ⟨K, hK, h_frame⟩ := V.exists_isCompact_of_bounded_frame
    ((Core.isCompact_closedBall_prod_integral (c * R)).matrix.smul V.x) ⊤
  refine ⟨K, hK, fun g hg ↦ ?_⟩
  obtain ⟨Y, hY⟩ := h_short g
  have h_box : (V.move g).x⁻¹.val * Y.val.map toAdele ∈ box := fun i j ↦ by
    -- the finite part is integral as the column lies in the lattice; `w` is an infinite place
    refine ⟨?_, (hY j).1 i⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty]
    exact fun w ↦ (norm_apply_le ((V.move g).archCoords (Y.val.col j)) (w, i)).trans
      (by grw [(hY j).2, hg])
  have h_frame_eq : V.x • ((V.move g).x⁻¹.val * Y.val.map toAdele) =
      (V.toRatCoords g⁻¹).val.val * Y.val.map toAdele := by
    simp [move, toRatCoords, mul_assoc, Units.smul_def]
  obtain ⟨γ, hγ, -⟩ := h_frame g ⟨Y, Subgroup.mem_top Y⟩ ⟨_, h_box, h_frame_eq⟩
  exact ⟨V.ratEmbed γ, ⟨γ, rfl⟩, hγ⟩

/-- If all signs `s i` are equal (the space is definite), then the adelic unitary group `G E s` is
compact modulo the group `V.Γ` of rational points: there is a compact `C` such that every `g` has
`γ * g ∈ C` for some `γ ∈ V.Γ`. The hypothesis `h_definite` may be omitted when `simp` proves it,
as for constant `s`.

A special case of the compactness theorem for anisotropic groups (Borel–Harish-Chandra,
Mostow–Tamagawa), part of the reduction theory. -/
lemma isCocompact_of_definite (h_definite : ∀ i j : n, s i = s j := by simp) :
    V.Γ.IsCocompact := by
  obtain ⟨C, hC, h_cover⟩ := V.mahler_criterion 1
  -- In a definite space all heights are `1`.
  refine ⟨C, hC, fun g ↦ h_cover g ?_⟩
  simp [height, firstMinimum_move_eq_one h_definite]

/-- If all the signs of `V` are `1`, then `G E 1` is compact modulo the group `V.Γ` of rational
points: some compact set meets every coset `V.Γ g`. -/
lemma isCocompact_Gamma (V : Space E n 1) : V.Γ.IsCocompact :=
  V.isCocompact_of_definite fun _ _ ↦ rfl

variable (V : Space E n 1)

/-- For a space with all signs `1`, the subgroup `V.Γf` of finite parts of the rational points is
cocompact in the finite adelic unitary group: some compact set meets every coset `V.Γf g`. -/
lemma isCocompact_finitePart : V.Γf.IsCocompact := by
  -- Project the compact set of `isCocompact_Gamma` to the finite places.
  obtain ⟨C, hC, h_cover⟩ := V.isCocompact_Gamma
  refine ⟨Prod.snd '' C, hC.image continuous_snd, fun g ↦ ?_⟩
  obtain ⟨-, ⟨(γ : U V.J), rfl⟩, hγ⟩ := h_cover (1, g)
  exact ⟨V.embFin γ, ⟨γ, rfl⟩, V.ratEmbed γ * (1, g), hγ, rfl⟩

/-- For a space with all signs `1` and a level `K` (an open subgroup of `stdLevel E n`), the pair
`(Γf, K)` has finite type (`HasFiniteType`): there are finitely many double cosets `Γf \ Gf / K`,
the stabilisers `Γf ∩ g K g⁻¹` are finite, and `K` is open and compact.

A special case of Borel's finiteness of class numbers. Only forms with an adelic orthonormal frame
are covered, at open subgroups of the standard level. -/
instance hasFiniteType_of_isLevel {K : Subgroup (Gf E n)} [hK : IsLevel K] :
    HasFiniteType V.Γf K := by
  refine ⟨?_, fun g ↦ ?_, hK.isOpen, hK.isCompact⟩
  · -- A compact set `C` with `Γf C = Gf` meets finitely many cosets of the open group `K`.
    obtain ⟨C, hC, hcover⟩ := V.isCocompact_finitePart
    refine (finite_quotient_image_of_isCompact hK.isOpen hC).of_surjective
      (fun c ↦ ⟦c.val.out⟧) (Quot.ind fun g ↦ ?_)
    -- the class of `g` comes from the coset of `γ * g ∈ C`
    obtain ⟨γ, hγ, (hγg : γ * g ∈ C)⟩ := hcover g
    obtain ⟨k, hk⟩ := mk_out_eq_mul K (γ * g)
    have h_class : DoubleCoset.mk V.Γf K g = DoubleCoset.mk V.Γf K (⟦γ * g⟧ : Gf E n ⧸ K).out :=
      (DoubleCoset.eq ..).mpr ⟨γ, hγ, k, k.prop, hk⟩
    exact ⟨⟨γ * g, γ * g, hγg, rfl⟩, h_class.symm⟩
  · -- The discrete closed group `Γf` meets the compact set `g K g⁻¹` in a finite set.
    exact ((hK.isCompact.preimage_smul (toConjAct g⁻¹)).inter_left
      V.Γf.isClosed_of_discreteTopology).finite (IsDiscrete.mono ⟨mod_cast inferInstance⟩
        inf_le_left)

end New.Space

end MahlerSpace

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.ThetaSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions of a CM elliptic curve: Weierstrass equation and spanning monomials

Let `C : New.CMLattice d` be a CM datum with lattice Λ, point t of order two and constant a₁. Let
H(l, z) = π l̄ z / area(Λ), and let σ be the sigma function of Λ. Let θ be the twisted translate of
σ by t with θ(0) = 1 and multiplier χ = `New.CMLattice.multiplier`. Write x(z) = ℘(z + t) − ℘(t),
y(z) = ½(℘′(z + t) − a₁x(z)) and G = `New.CMLattice.translatedYThetaCube`; `New.CMLattice.sections`
m is the space of theta functions for Λ, the form mH and χ^m. The file proves an addition formula
for θ and the Weierstrass equation for x, y and for σ², θ, G, shows that the monomials θ^a σ^{2b}
G^c with c ≤ 1 span the sections of each degree, and transfers the identities to the Taylor series
of x and y at 0.

## Main definitions and results

* `New.CMLattice.theta_add_mul_theta_sub`, `New.CMLattice.theta_sq`: the addition formula for
  θ(z + w)θ(z − w) with z off t + Λ, and θ² = (℘ − ℘(t))σ² off Λ.
* `New.CMLattice.deriv_translatedX_sq`, `New.CMLattice.weierstrass_equation`,
  `New.CMLattice.deriv_translatedY_eq`: off t + Λ, x′² = x(4x² + a₁²x + 4), y² + a₁xy = x³ + x and
  y′ = 1 + 3x² − a₁y.
* `New.CMLattice.translatedYThetaCube_sq_add`: G² + a₁σ²θG = σ⁶ + σ²θ⁴ everywhere.
* `New.CMLattice.comp_mul_mem_sections`, `New.CMLattice.twistedTranslate_comp_mem`: for d a
  prime ≡ 7 mod 8, sections pull back along isogenies z ↦ az, and z ↦ (T_uθ)(δ̄z) is a section of
  degree N when z ↦ δ̄z is a degree-N isogeny of C to itself and δu lies in Λ.
* `New.CMLattice.exists_mul_eq_of_mem_sections`: division by a section z ↦ (T_uθ)(az) with a ≠ 0,
  where T_u = `D.twistedTranslate 1 u` and θ belong to a CM datum D. The zeros of such a section are
  simple (`New.CMLattice.deriv_twistedTranslate_theta_comp_mul_ne_zero`).
* `New.CMLattice.monomialDeg`, `New.CMLattice.monomialSection`: the degree a + 2b + 3c of a triple
  (a, b, c) and the monomial θ^a σ^{2b} G^c.
* `New.CMLattice.sections_le_span_monomialSection`: the monomials with c ≤ 1, a + 2b + 3c = m (the
  triples in `New.CMLattice.spanningExponents` m) span the sections of degree m.

Notions from other files:
* `New.CMLattice`: A lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`. The conditions on `ℚ(√-d)` and `ω` are void for `d = 0`.
* `PeriodPair.σ`: the sigma function of the lattice, a chosen odd theta function for the form H and
  the multiplier `New.sigmaSign`, with derivative 1 at 0.
* `New.sigmaSign`: The multiplier of σ: 1 at w if w/2 lies in Λ, and −1 otherwise.
* `New.IsAppellHumbert` B χ, for a form B on a lattice L: Re B is symmetric, and on L one has
  |χ| = 1 and χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B.
* `New.CMLattice.translatedYThetaCube`: The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as
  a pointwise product of functions.

## Relation to the literature

Known results: sigma and theta functions of a lattice, their addition formulas, the Weierstrass
equation and the elliptic functions with poles at one point are classical. See `Lib.CM.Sigma.Basic`
for the sigma function used here and for sources.
-/

section CurveTheta

open _root_.Complex _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.GRHReadable.Set _root_.Set

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {z : ℂ}

/-! ### The function θ: multiplier, zeros, parity and square -/

/-! ### The curve in the coordinates x, y, and the addition formula for θ -/

/-- Let ℘ be the Weierstrass function of the lattice `Λ` of `C`, and let `t` be its point of order
two modulo `Λ`, normalised so that ℘''(t) = 2. For `x(z) = ℘(z + t) - ℘(t)`, the identity
`x(z) x(z + t) = 1` holds away from the zeros `Λ` and the poles `t + Λ` of `x`. -/
lemma translatedX_mul_translatedX_add_t {z : ℂ} (hz : z ∉ C.Λ) (hzt : z + C.t ∉ C.Λ) :
    C.translatedX z * C.translatedX (z + C.t) = 1 := by
  -- Multiply θ² = x(z + t)σ² and σ² = x(z)θ².
  have hθ : C.θ z ^ 2 = C.translatedX (z + C.t) * C.σ z ^ 2 := by
    rw [C.theta_sq hz, translatedX, add_assoc, C.weierstrassP_add_coe z ⟨C.t + C.t, C.two_t_mem⟩]
  refine mul_right_cancel₀ (pow_ne_zero 2 (mt C.theta_eq_zero_iff.1 hzt)) ?_
  linear_combination -hθ - C.translatedX (z + C.t) * C.sigma_sq_eq_translatedX_mul_theta_sq hzt

/-! ### Isogenies and the multiplier of θ -/

end New.CMLattice

end CurveTheta

/-!
## Monomials spanning the sections of each degree; division of sections

With θ of degree 1, σ² of degree 2 and G of degree 3 (G is the entire function equal to yθ³ off
t + Λ), the spanning result is proved by repeated division by θ.

`New.CMLattice.twistedTranslate m u` is the translation by u twisted by
exp(−m(H(u, z) + H(u, u)/2)). θ is the section of degree 1 with θ(0) = 1; it vanishes exactly on
t + Λ.
-/

/-!
## Taylor series of x and y: Weierstrass equation and derivatives

The functions x (`New.CMLattice.translatedX`) and y (`New.CMLattice.translatedY`) are holomorphic
at `0`. Their Taylor series, moved to a field `K` along a ring homomorphism `ι : ℂ →+* K`
(`New.taylorVia`), satisfy the same identities as the functions.

* `New.CMLattice.taylorVia_curve_eq`: the Weierstrass equation `y² + a₁ x y = x³ + x`.
* `New.CMLattice.derivative_taylorVia_translatedX`,
  `New.CMLattice.derivative_taylorVia_translatedY`: `x' = 2 y + a₁ x` and
  `y' = 1 + 3 x² - a₁ y`.
-/

section FormalCurve

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K)

/-- The Taylor series at `0` of `x = C.translatedX` and `y = C.translatedY`, moved to `K` along
`ι`, satisfy the Weierstrass equation `y² + a₁ x y = x³ + x`. -/
lemma taylorVia_curve_eq :
    taylorVia ι C.translatedY ^ 2 +
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX * taylorVia ι C.translatedY =
      taylorVia ι C.translatedX ^ 3 + taylorVia ι C.translatedX := by
  -- The curve equation holds off the poles, so it holds for the Taylor series.
  simpa (disch := fun_prop) using
    congrArg (map ι) (C.taylorAtZero_congr fun z hz ↦ C.weierstrass_equation hz)

end New.CMLattice

end FormalCurve
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.GoodReduction
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# CM lattices as multiples of fractional ideals, and good reduction of CM curves

Let `K = ℚ(√-d) ⊂ ℂ` (`New.QuadField`), where `d` is a prime `≡ 7 mod 8` (`New.PrimeSevenModEight`).
We show that the lattice of every datum `New.CMLattice d` is a multiple `u 𝔞` of a fractional ideal
of `K` and that every ideal gives one, and we compute the covolumes. We then follow isogenies of
degree two through the class group. This shows that the discriminant of a CM lattice, normalised by
`℘''(t) = 2`, is a unit at every prime, as it is for a curve with good reduction.

## Main definitions and results

* `New.CMLattice.latticeModule`: the lattice of a datum as an `𝓞 K`-module;
  `New.QuadField.scaledIdeal`: `(u, 𝔞) ↦ u 𝔞`.
* `New.CMLattice.exists_latticeModule_eq_scaledIdeal`: the lattice of every datum has the form
  `u 𝔞`.
* `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal`: every `𝔞` has a multiple `u 𝔞` that
  is the lattice of a datum.
* `New.QuadField.area_eq_of_eq_scaledIdeal`: the covolume of `u 𝔞` is `|u|² N(𝔞) √d / 2`.
* `PeriodPair.IsOrderTwo.scaledDisc_sum_prod`, `PeriodPair.IsOrderTwo.scaledDisc_mul_of_isogeny`:
  identities for the discriminants `s(u)` of a lattice scaled to `℘''(u) = 2` at the points `u` of
  order two.
* `New.CMLattice.norm_scaledDisc_le_one`, `New.CMLattice.prod_scaledDisc_t`: for a family of data,
  one in each ideal class, the numbers `s(u)` are integral, and those at the points `t` have the
  product `±1`.
* `New.CMLattice.norm_disc_eq_one`: the discriminant `a₁⁴ - 64` of a CM lattice is a unit at every
  prime.

Notions from other files:
* `New.CMLattice d`: a period lattice `Λ` stable under `𝓞 K`, with a point `t` of order two and a
  number `a₁`.
* `PeriodPair.area`: the area `|Im(ω̄₁ω₂)|` of the fundamental parallelogram spanned by the periods
  `ω₁`, `ω₂` of a period pair.

## Relation to the literature

Known result: lattices stable under `𝓞 K` are the multiples of fractional ideals. Source: Silverman,
Advanced topics in the arithmetic of elliptic curves.

Known result: Siegel units. For a torsion point `u`, the twelfth power of Klein's form at `u` times
the discriminant is an algebraic integer, and a unit if two different primes of `K` divide the
annihilator of `u`. The file proves the case of the point `t`, whose annihilator is `(2)`; there the
number is the discriminant `a₁⁴ - 64`. Source: Kubert, Lang, Modular Units. Up to sign the numbers
`s(u)` are the 24-th powers of Weber's functions. Source: Birch, Weber's class invariants, 1969.
-/

noncomputable section

/-!
## CM lattices and multiples of fractional ideals

A datum `New.CMLattice d` is a lattice `Λ` stable under `𝓞 K` with a point `t` of order two such
that `ω t, ω̄ t ∉ Λ`, scaled to `℘''(t) = 2`, and a square root `a₁` of `12 ℘(t)`. The number
`ω = (1 + √-d) / 2` is `New.quadGen` in `ℂ` and `New.QuadField.betaK` in `𝓞 K`; `quadInt d` is the
image of `𝓞 K` in `ℂ`.
-/

namespace New

open _root_.Complex _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.NumberField _root_.Module _root_.FractionalIdeal _root_.nonZeroDivisors _root_.Submodule _root_.GRHReadable.New.CMLattice _root_.GRHReadable.New.QuadField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.NeZero _root_.Basis _root_.Module.Basis

variable {d : ℕ}

variable {C : CMLattice d}
  {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}

/-- If the fractional ideal 𝔠 has trivial class, then every 𝓞_K-submodule N of ℂ equals u𝔠N for
some u ∈ ℂ^×. -/
lemma QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (h𝔠 : ClassGroup.mk (QuadField d) 𝔠 = 1) (N : Submodule (𝓞 (QuadField d)) ℂ) :
    ∃ u : ℂˣ, N = scaledIdeal d (u, 𝔠) * N := by
  -- `𝔠` is principal, generated by `γ`; take `u = γ⁻¹`.
  obtain ⟨γ, hγ⟩ :
      ∃ γ : (QuadField d)ˣ, toPrincipalIdeal (𝓞 (QuadField d)) (QuadField d) γ = 𝔠 := by
    simpa using congrArg (ClassGroup.equiv (QuadField d)) h𝔠
  use γ⁻¹.map (QuadField d).val
  simp [scaledIdeal, ← hγ, map_span, span_mul_span, ← one_eq_span]

variable [PrimeSevenModEight d]

/-- If the lattice Λ of C is u𝔞, with x = (u, 𝔞), then multiplication by u is an additive
isomorphism 𝔞 ≅ Λ. -/
def QuadField.latticeEquiv (h : latticeModule C = scaledIdeal d x) : x.2 ≃+ C.Λ :=
  AddEquiv.ofBijective
    (AddHom.mk (fun y ↦ ⟨x.1 * y, h.ge (mem_scaledIdeal.2 ⟨y, y.2, rfl⟩)⟩)
      (fun y z ↦ Subtype.ext (by simp [mul_add])))
    ⟨fun y z hyz ↦ Subtype.ext (by simpa using congrArg Subtype.val hyz),
      fun z ↦ by simpa [mem_scaledIdeal, Subtype.ext_iff] using h.le z.2⟩

/-- Let d be a prime ≡ 7 mod 8. If the lattice of C equals u𝔞, with x = (u, 𝔞), u ∈ ℂ^× and 𝔞 a
nonzero fractional ideal of K = ℚ(√−d), then its area is |u|²·N(𝔞)·√d/2. -/
lemma QuadField.area_eq_of_eq_scaledIdeal {C : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (hC : latticeModule C = scaledIdeal d x) :
    C.area = ‖x.1.val‖ ^ 2 * absNorm x.2.val * √d / 2 := by
  -- `1, betaK d` is a `ℤ`-basis `B` of the ring of integers.
  obtain ⟨P, hP_gen, hP_dim⟩ : ∃ P : PowerBasis ℤ (𝓞 (QuadField d)), P.gen = betaK d ∧ P.dim = 2 :=
    ⟨.ofAdjoinEqTop' (.of_finite ..) (different_eq_span_and_adjoin_betaK d).2,
      by simp [← PowerBasis.finrank, RingOfIntegers.rank, finrank_eq_two]⟩
  let B : Basis (Fin 2) ℤ (𝓞 (QuadField d)) := P.basis.reindex (finCongr hP_dim)
  have hB (i : Fin 2) : B i = betaK d ^ (i : ℕ) := by simp [B, hP_gen]
  let BK : Basis (Fin 2) ℚ (QuadField d) := B.localizationLocalization ℚ ℤ⁰ (QuadField d)
  -- `f` is division by `u = x.1`; it carries the lattice basis to a basis of the ideal `x.2`,
  -- whose determinant against `B` is the norm of the ideal up to sign.
  let f : C.Λ ≃+ x.2 := (latticeEquiv hC).symm
  have h_norm : |BK.det (Subtype.val ∘ C.latticeBasis.map f.toIntLinearEquiv)| = absNorm x.2.1 :=
    abs_det_basis_change B x.2.1 _
  have h_equiv (y : x.2.val) : (latticeEquiv hC y : ℂ) = x.1 * y := rfl
  have h_coord (z : C.Λ) : z.1 = x.1 * (BK.repr (f z) 0 + BK.repr (f z) 1 * quadGen d) := by
    have h_sum : z.1 = x.1 * ((∑ i, BK.repr (f z) i • BK i : QuadField d) : ℂ) := by
      rw [BK.sum_repr, ← h_equiv, AddEquiv.apply_symm_apply]
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Fin.sum_univ_two, BK, hB, Rat.smul_def, h_two, quadGen] using h_sum
  rw [area, ← latticeBasis_zero, ← latticeBasis_one, ← h_norm, ← sq_eq_sq₀ (by simp) (by bound)]
  -- Compare squares. In coordinates `zⱼ = u (aⱼ + bⱼ ω)` one has
  -- `im (conj z₀ * z₁) = |u|² (a₀ b₁ - a₁ b₀) im ω`, and `im ω = √d / 2`.
  simp [h_coord, BK, det, Matrix.det_succ_row_zero, toMatrix, div_eq_mul_inv, field, quadGen,
    normSq, Complex.sq_norm, -Real.sq_sqrt]
  ring

end New

/-!
## Good reduction of the CM curve

For a point `u` of order two, `s(u)` is the discriminant of the lattice scaled to `℘''(u) = 2`. Here
`t` is the point `C.t` of a datum `C`, and `ω = (1 + √-d) / 2` is `quadGen d`.
-/

section GoodReduction

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.nonZeroDivisors

namespace New

open _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.GRHReadable.New.QuadField _root_.Submodule
variable {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {D : CMLattice d} {b : ℂ}

variable [PrimeSevenModEight d]

/-- For a CM lattice with point `t`, the points `ω t` and `ω̄ t` have order two; here
`ω = (1 + √-d) / 2` is `quadGen d`. -/
lemma isOrderTwo_mul_t (hb : b = quadGen d ∨ b = conj (quadGen d)) : C.IsOrderTwo (b * C.t) where
  notMem := by
    obtain rfl | rfl := hb
    exacts [C.quadGen_mul_t_notMem.1, C.quadGen_mul_t_notMem.2]
  add_self_mem := by
    rw [← mul_add]
    exact C.mul_mem_of_quadInt (mem_quadInt_of_eq_quadGen_or_conj hb) C.two_t_mem

/-- For `b = ω` or `ω̄`, where `ω = (1 + √-d) / 2`, the points of order two of a CM lattice are
`b t`, `(1 - b) t` and `t`. So their numbers `scaledDisc` have the sum `-48` and the product
`-2¹²`. -/
lemma scaledDisc_sum_prod (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    C.scaledDisc (b * C.t) + C.scaledDisc ((1 - b) * C.t) + C.scaledDisc C.t = -48 ∧
    C.scaledDisc (b * C.t) * C.scaledDisc ((1 - b) * C.t) * C.scaledDisc C.t = -2 ^ 12 :=
  (C.isOrderTwo_mul_t hb).scaledDisc_sum_prod
    (C.isOrderTwo_mul_t (one_sub_eq_quadGen_or_conj hb)) C.isOrderTwo_t
    (by simpa only [← add_mul, add_sub_cancel, one_mul] using C.two_t_mem)

/-- Let `b` be `ω` or `ω̄`, given by the integer `e` of `ℚ(√-d)`. If the lattice `Λ'` of `D` is `c`
times the product of `halfIdeal e = (1, b / 2)` and the lattice `Λ` of `C`, then `c z ∈ Λ'` if and
only if `z + b t` or `z` lies in `Λ`: indeed `Λ + (b / 2) Λ = Λ + ℤ b t`. Here
`ω = (1 + √-d) / 2`, `t` is the distinguished point of order two of `C` and `scaledIdeal d (c, 𝔞)`
is the module `c 𝔞`. -/
lemma mul_mem_iff_of_halfIdeal (hb : b = quadGen d ∨ b = conj (quadGen d)) {e : 𝓞 (QuadField d)}
    (he : ((e : QuadField d) : ℂ) = b) {c : ℂˣ}
    (hD : D.latticeModule = scaledIdeal d (c, halfIdeal e) * C.latticeModule) (z : ℂ) :
    c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ := by
  trans ∃ l ∈ C.Λ, ∃ m ∈ C.Λ, l + b / 2 * m = z
  · have h_mem : c * z ∈ D.Λ ↔ c * z ∈ scaledIdeal d (c, halfIdeal e) * C.latticeModule :=
      SetLike.ext_iff.1 hD (c * z)
    -- `using!`, as `latticeModule` has by definition the points of the lattice as elements
    simpa [scaledIdeal, halfIdeal, map_span, one_eq_span, Submodule.sup_mul, mul_assoc,
      mem_span_singleton_mul, he, -map_div₀] using! h_mem
  constructor
  · rintro ⟨l, hl, m, hm, rfl⟩
    -- Modulo `Λ`, multiplication by `b` sends the point `m / 2` to `0` or to `b t`.
    obtain h | h := C.mul_mem_or_mul_sub_t_mem hb (m / 2) (by rwa [add_halves])
    · exact .inr (by simpa [div_mul_eq_mul_div, mul_div_assoc] using add_mem hl h)
    · have h_eq : l + b / 2 * m + b * C.t =
          l + b * (m / 2 - C.t) + (b * C.t + b * C.t) := by ring
      rw [h_eq]
      exact .inl (add_mem (add_mem hl h) (C.isOrderTwo_mul_t hb).add_self_mem)
  · rintro (h | h)
    · exact ⟨z + b * C.t, h, -(C.t + C.t), neg_mem C.two_t_mem, by ring⟩
    · exact ⟨z, h, 0, zero_mem C.Λ, by ring⟩

/-- Let `b` be `ω` or `ω̄` and let multiplication by `c` be an isogeny of degree two from `C` to `D`
with kernel generated by `b t`, that is, `c z` is in the lattice of `D` if and only if `z + b t` or
`z` is in that of `C`. Then `s_C(b t) s_D((1 - b) t) = 2¹²` and `s_D(b t) s_D(t) = -s_C(b t)`,
where `s` is `scaledDisc` and `t` denotes the point of the datum in question. -/
lemma scaledDisc_two_isogeny (hb : b = quadGen d ∨ b = conj (quadGen d)) {c : ℂ} (hc : c ≠ 0)
    (hD : ∀ z : ℂ, c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ) :
    C.scaledDisc (b * C.t) * D.scaledDisc ((1 - b) * D.t) = 2 ^ 12 ∧
    D.scaledDisc (b * D.t) * D.scaledDisc D.t = -C.scaledDisc (b * C.t) := by
  have hb' : 1 - b = quadGen d ∨ 1 - b = conj (quadGen d) := one_sub_eq_quadGen_or_conj hb
  have h₂ : C.IsOrderTwo ((1 - b) * C.t) := C.isOrderTwo_mul_t hb'
  have h_notMem : c * ((1 - b) * C.t) ∉ D.Λ := by
    simp [hD, ← add_mul, C.t_notMem, h₂.notMem]
  -- The point `(1 - b) t` of `C` goes to the point `(1 - b) t` of `D`.
  have h_point : c * ((1 - b) * C.t) - (1 - b) * D.t ∈ D.Λ := by
    have h_two : c * C.t + c * C.t ∈ D.Λ := by
      simpa only [← mul_add, hD] using Or.inr C.two_t_mem
    have h_cases : (1 - b) * (c * C.t) ∈ D.Λ ∨ (1 - b) * (c * C.t - D.t) ∈ D.Λ :=
      D.mul_mem_or_mul_sub_t_mem hb' (c * C.t) h_two
    simpa only [mul_sub (1 - b), mul_left_comm (1 - b) c, h_notMem, false_or] using h_cases
  have h_dual : C.scaledDisc (b * C.t) * D.scaledDisc ((1 - b) * D.t) = 2 ^ 12 := by
    rw [← scaledDisc_congr h_notMem h_point]
    exact (C.isOrderTwo_mul_t hb).scaledDisc_mul_of_isogeny h₂ C.isOrderTwo_t
      (by simpa only [← add_mul, add_sub_cancel, one_mul] using C.two_t_mem) hc hD
  have h_ne : D.scaledDisc ((1 - b) * D.t) ≠ 0 :=
    right_ne_zero_of_mul (h_dual.trans_ne (by norm_num))
  -- The second identity follows from the product of the three numbers of `D`.
  refine ⟨h_dual, mul_right_cancel₀ h_ne ?_⟩
  have h_prod : D.scaledDisc (b * D.t) * D.scaledDisc ((1 - b) * D.t) * D.scaledDisc D.t =
      -2 ^ 12 := (D.scaledDisc_sum_prod hb).2
  linear_combination h_prod + h_dual

/-- There is a family of CM lattices indexed by the ideal classes, with the lattice of index `𝒞`
a multiple of an ideal in the class `𝒞` (`IsInClass`), that contains the given lattice `C`. -/
lemma exists_forall_isInClass : ∃ D : ClassGroup (𝓞 (QuadField d)) → CMLattice d,
    (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞) ∧
    ∃ 𝒞 : ClassGroup (𝓞 (QuadField d)), D 𝒞 = C := by
  obtain ⟨⟨c, 𝔞⟩, hC⟩ := C.exists_latticeModule_eq_scaledIdeal
  classical
  have h_choice (𝒞 : ClassGroup (𝓞 (QuadField d))) : ∃ D : CMLattice d, D.IsInClass 𝒞 := by
    refine ClassGroup.induction (QuadField d) (fun 𝔟 ↦ ?_) 𝒞
    obtain ⟨D, u, hD⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal 𝔟
    exact ⟨D, u, 𝔟, rfl, hD⟩
  choose D hD using h_choice
  -- Replace the datum in the class of `C` by `C`.
  refine ⟨Function.update D (ClassGroup.mk (QuadField d) 𝔞) C, ?_, _, Function.update_self ..⟩
  exact (Function.forall_update_iff D fun 𝒞 D' ↦ D'.IsInClass 𝒞).2
    ⟨⟨c, 𝔞, rfl, hC⟩, fun 𝒞 _ ↦ hD 𝒞⟩

variable {C} in
/-- If the ideal class of the CM lattice `D` (in the sense of `IsInClass`) is that of `C` times the
class of the fractional ideal `𝔟`, then the lattice of `D` is a multiple of `𝔟` times the lattice
of `C`. -/
lemma IsInClass.exists_eq_scaledIdeal_mul {𝒞 : ClassGroup (𝓞 (QuadField d))}
    {𝔟 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (hC : C.IsInClass 𝒞)
    (hD : D.IsInClass (ClassGroup.mk (QuadField d) 𝔟 * 𝒞)) :
    ∃ c : ℂˣ, D.latticeModule = scaledIdeal d (c, 𝔟) * C.latticeModule := by
  -- `u 𝔞` is the lattice of `C` and `v 𝔞'` that of `D`.
  obtain ⟨u, 𝔞, rfl, hC⟩ := hC
  obtain ⟨v, 𝔞', h𝔞', hD⟩ := hD
  have h_class : ClassGroup.mk (QuadField d) (𝔟 * 𝔞 / 𝔞') = 1 := by
    rw [map_div, map_mul, h𝔞', div_self']
  -- The ideal `𝔟 𝔞 / 𝔞'` is principal, so a multiple of it fixes the lattice of `D`.
  obtain ⟨w, hw⟩ := exists_eq_scaledIdeal_mul_of_mk_eq_one h_class D.latticeModule
  refine ⟨w * v / u, ?_⟩
  calc D.latticeModule
      = scaledIdeal d (w, 𝔟 * 𝔞 / 𝔞') * scaledIdeal d (v, 𝔞') := by
        rw [← hD]
        exact hw
    _ = scaledIdeal d (w * v, 𝔟 * 𝔞) := by
        rw [← map_mul, Prod.mk_mul_mk, div_mul_cancel]
    _ = scaledIdeal d (w * v / u, 𝔟) * C.latticeModule := by
        rw [hC, ← map_mul, Prod.mk_mul_mk, div_mul_cancel]

/-- For `b = ω` or `ω̄`, with `ω = (1 + √-d) / 2`, there is an ideal class `𝔤` such that, for any CM
lattices `C` in a class `𝒞` and `D` in the class `𝔤 𝒞`, we have `s_C(b t) s_D((1 - b) t) = 2¹²` and
`s_D(b t) s_D(t) = -s_C(b t)`, where `s` is `scaledDisc` and `t` is the point of order two of the
datum in question. -/
lemma exists_class_scaledDisc_mul (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    ∃ 𝔤 : ClassGroup (𝓞 (QuadField d)), ∀ {C D : CMLattice d} {𝒞 : ClassGroup (𝓞 (QuadField d))},
      C.IsInClass 𝒞 → D.IsInClass (𝔤 * 𝒞) →
      C.scaledDisc (b * C.t) * D.scaledDisc ((1 - b) * D.t) = 2 ^ 12 ∧
      D.scaledDisc (b * D.t) * D.scaledDisc D.t = -C.scaledDisc (b * C.t) := by
  obtain ⟨e, he⟩ : ∃ e : 𝓞 (QuadField d), ((e : QuadField d) : ℂ) = b :=
    mem_quadInt_of_eq_quadGen_or_conj hb
  -- The isogeny of degree two with kernel generated by `b t` multiplies the class by that of
  -- `halfIdeal e`.
  refine ⟨ClassGroup.mk (QuadField d) (halfIdeal e), fun {C D 𝒞} hC hD ↦ ?_⟩
  obtain ⟨c, hc⟩ := hC.exists_eq_scaledIdeal_mul hD
  exact C.scaledDisc_two_isogeny hb c.ne_zero (C.mul_mem_iff_of_halfIdeal hb he hc)

section Family

variable {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d}

/-- Let `d` be a prime `≡ 7 mod 8`, `ι : ℂ →+* ℂ_[p]` an embedding for a prime `p`, and `D 𝒞` a CM
lattice in each ideal class `𝒞`, with its point `t` of order two. Then
`scaledDisc u = 288 ℘(u)² / ℘''(u) - 64` for the lattice of `D 𝒞` satisfies `‖ι (scaledDisc u)‖ ≤ 1`
at the three points `u = ω t, ω̄ t, t` of order two, where `ω = (1 + √-d) / 2`. At a point of order
two, `scaledDisc` is the discriminant of the lattice after rescaling so that `℘''(u) = 2`. -/
lemma norm_scaledDisc_le_one {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]
    {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞)
    (ι : ℂ →+* ℂ_[p]) (𝒞 : ClassGroup (𝓞 (QuadField d))) :
    (∀ b : ℂ, b = quadGen d ∨ b = conj (quadGen d) →
      ‖ι ((D 𝒞).scaledDisc (b * (D 𝒞).t))‖ ≤ 1) ∧
    ‖ι ((D 𝒞).scaledDisc (D 𝒞).t)‖ ≤ 1 := by
  have h48 : ‖ι (-48)‖ ≤ 1 := by
    simpa [map_ofNat] using IsUltrametricDist.norm_natCast_le_one ℂ_[p] 48
  have h2 : ‖ι (2 ^ 12)‖ ≤ 1 := by
    simpa [map_ofNat] using
      pow_le_one₀ (n := 12) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] 2)
  have h_int (b : ℂ) (hb : b = quadGen d ∨ b = conj (quadGen d)) :
      ‖ι ((D 𝒞).scaledDisc (b * (D 𝒞).t))‖ ≤ 1 := by
    obtain ⟨𝔤, h𝔤⟩ := exists_class_scaledDisc_mul (d := d) hb
    let s (a : ℂ) (𝒞' : ClassGroup (𝓞 (QuadField d))) : ℂ_[p] :=
      ι ((D 𝒞').scaledDisc (a * (D 𝒞').t))
    let s₀ (𝒞' : ClassGroup (𝓞 (QuadField d))) : ℂ_[p] := ι ((D 𝒞').scaledDisc (D 𝒞').t)
    have h_sum (𝒞') : ‖s b 𝒞' + s (1 - b) 𝒞' + s₀ 𝒞'‖ ≤ 1 := by
      simpa only [s, s₀, ← map_add, ((D 𝒞').scaledDisc_sum_prod hb).1] using h48
    have h_dual (𝒞') : ‖s b 𝒞' * s (1 - b) (𝔤 * 𝒞')‖ ≤ 1 := by
      simpa only [s, ← map_mul, (h𝔤 (hD 𝒞') (hD _)).1] using h2
    have h_step (𝒞') : s b (𝔤 * 𝒞') * s₀ (𝔤 * 𝒞') = -s b 𝒞' := by
      simp only [s, s₀, ← map_mul, (h𝔤 (hD 𝒞') (hD _)).2, map_neg]
    exact norm_le_one_of_cycle 𝔤 h_sum h_dual h_step 𝒞
  refine ⟨h_int, ?_⟩
  have hω : quadGen d = quadGen d ∨ quadGen d = conj (quadGen d) := .inl rfl
  -- `s(t) = -48 - s(ω t) - s((1 - ω) t)`
  rw [eq_sub_of_add_eq' ((D 𝒞).scaledDisc_sum_prod hω).1, ← sub_sub, map_sub, map_sub]
  exact norm_sub_le_one (norm_sub_le_one h48 (h_int _ hω))
    (h_int _ (one_sub_eq_quadGen_or_conj hω))

/-- For a family `D` of CM lattices, the lattice `D 𝒞` being a multiple of an ideal in the class `𝒞`
(`IsInClass`), the numbers `s = scaledDisc` at their distinguished points `t` of order two
have the product `±1`, the sign being `(-1)` to the class number. -/
lemma prod_scaledDisc_t (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞) :
    ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).scaledDisc (D 𝒞).t =
      (-1) ^ Fintype.card (ClassGroup (𝓞 (QuadField d))) := by
  -- Multiply `s_D(ω t) s_D(t) = -s_C(ω t)` over all classes; the numbers at the `ω t` cancel.
  obtain ⟨𝔤, h𝔤⟩ := exists_class_scaledDisc_mul (d := d) (b := quadGen d) (.inl rfl)
  set s : ClassGroup (𝓞 (QuadField d)) → ℂ := fun 𝒞 ↦ (D 𝒞).scaledDisc (quadGen d * (D 𝒞).t)
  set s₀ : ClassGroup (𝓞 (QuadField d)) → ℂ := fun 𝒞 ↦ (D 𝒞).scaledDisc (D 𝒞).t
  have h_dual (𝒞 : ClassGroup (𝓞 (QuadField d))) :
      s 𝒞 * (D (𝔤 * 𝒞)).scaledDisc ((1 - quadGen d) * (D (𝔤 * 𝒞)).t) = 2 ^ 12 :=
    (h𝔤 (hD 𝒞) (hD _)).1
  have h_step (𝒞 : ClassGroup (𝓞 (QuadField d))) : s (𝔤 * 𝒞) * s₀ (𝔤 * 𝒞) = -s 𝒞 :=
    (h𝔤 (hD 𝒞) (hD _)).2
  have h_ne : ∏ 𝒞, s 𝒞 ≠ 0 := prod_ne_zero_iff.2 fun 𝒞 _ ↦
    left_ne_zero_of_mul ((h_dual 𝒞).trans_ne (by norm_num))
  apply mul_left_cancel₀ h_ne
  calc (∏ 𝒞, s 𝒞) * ∏ 𝒞, s₀ 𝒞
      = ∏ 𝒞, s (𝔤 * 𝒞) * s₀ (𝔤 * 𝒞) := by
        rw [← prod_mul_distrib]
        exact (Equiv.prod_comp (Equiv.mulLeft 𝔤) fun 𝒞 ↦ s 𝒞 * s₀ 𝒞).symm
    _ = (∏ 𝒞, s 𝒞) * (-1) ^ Fintype.card (ClassGroup (𝓞 (QuadField d))) := by
        simp [h_step, prod_neg, mul_comm]

end Family

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, normalised so that its point `t` of order two
has `℘''(t) = 2`, and let `ι` be a ring homomorphism `ℂ → ℂ_[p]`. Then `a₁⁴ - 64`, where
`a₁² = 12 ℘(t)`, has norm `1`. This number is the discriminant `g₂³ - 27 g₃²` of the lattice
(`disc_eq`).

This is the unit property of Siegel units (Ramachandra, Robert) at the point `t` of order two only,
expressed as norm 1 of the normalised discriminant under every ring homomorphism `ℂ → ℂ_[p]`. -/
lemma norm_disc_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]
    (ι : ℂ →+* ℂ_[p]) : ‖ι C.a₁ ^ 4 - 64‖ = 1 := by
  -- The discriminants of a family of CM lattices, one in each ideal class, are integral and have
  -- the product `±1`.
  obtain ⟨D, hD, 𝒞₀, rfl⟩ := C.exists_forall_isInClass
  have h_le (𝒞) : ‖ι ((D 𝒞).scaledDisc (D 𝒞).t)‖₊ ≤ 1 := (norm_scaledDisc_le_one hD ι 𝒞).2
  have h_prod : ∏ 𝒞, ‖ι ((D 𝒞).scaledDisc (D 𝒞).t)‖₊ = 1 := by
    simp [← nnnorm_prod, ← map_prod, prod_scaledDisc_t hD]
  have h_unit : ‖ι ((D 𝒞₀).scaledDisc (D 𝒞₀).t)‖₊ = 1 :=
    (prod_eq_one_iff_of_le_one' fun 𝒞 _ ↦ h_le 𝒞).1 h_prod 𝒞₀ (mem_univ _)
  simpa [scaledDisc_t, ← coe_nnnorm, map_ofNat] using h_unit

end CMLattice

end New

end GoodReduction

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ConjugateCurve
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Galois conjugates of CM curves: conjugate sections, isogenies and translates of θ

Let `σ` be a field automorphism of `ℂ`, and let `C`, `C'` be CM data (`New.CMLattice`) with
`C'.a₁ = σ C.a₁`, so that their cubics y² + a₁xy = x³ + x are conjugate under `σ`. Write `θ`, `θ'`
for their theta functions, and `New.taylorVia σ f` for the Taylor series of `f` at 0 with `σ`
applied to its coefficients. The bare letter `σ` is the automorphism, while `C.σ` is the sigma
function of the lattice of `C`. For `σ ∈ Aut(ℂ/K)` with `K = ℚ(√-d)` (`quadInt d` is the image of
`𝓞_K` in `ℂ`, fixed by `σ`), a conjugate CM datum exists, and conjugation extends to isogenies and
to translates of `θ`; this is a step towards `New.CMLattice.complex_multiplication_theta`.

## Main definitions and results

* `New.thetaQuotient`: the quotient `θ' / σ θ` of power series, by which the theta functions differ.
* `New.taylorAtZero_monomialSection`, `New.exists_conjugate_section`: monomial sections, and hence
  all sections `f` of degree `m` of `C`, have conjugates with Taylor series `(θ' / σ θ) ^ m * σ f`;
  the second lemma transports points as well.
* `New.CMLattice.exists_galConjugate_of_g₂_g₃`, `New.CMLattice.galConjugate`: a lattice with the
  invariants `σ g₂`, `σ g₃` carries a CM datum with the number `σ a₁`, and one such datum is chosen.
* `New.CMLattice.thetaQuotient_eq_one`, `New.CMLattice.taylorAtZero_theta_eq_taylorVia`: for a CM
  datum `D` with invariant `σ a₁`, the Taylor series of the theta function is the conjugate of that
  of `θ`.
* `New.CMLattice.exists_taylorVia_twistedTranslate_theta`: when the lattice of `C` is `Ω 𝓞_K` and
  `S` is a finite subset of `K`, there is a period `v` of `D` such that, for all `s ∈ S`, the Taylor
  series of the translate by `s v` of the theta function of `D` is the conjugate of that of the
  translate of `θ` by `s Ω`.

Notions from other files:
* `New.CMLattice.θ`: The twisted translate (`twistedTranslate 1 u f` is
  `z ↦ exp(−π(zū + |u|²/2)/area Λ) f(z + u)`) of the sigma function `C.σ` by the point t of order
  two, normalised to 1 at 0; it vanishes exactly on t + Λ.
* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: The coordinates x(z) = ℘(z + t) − ℘(t)
  and y(z) = ½(℘′(z + t) − a₁x(z)) of the curve.
* `New.CMLattice.sections`: The sections of degree m: theta functions for the lattice Λ with
  hermitian form mH and multiplier χ^m, for the hermitian form H and multiplier χ of `θ`.
* `PeriodPair.IsIsogeny`: L.IsIsogeny M a N says that a maps the periods of L to those of M and that
  a·ā·area(L) = N·area(M).
* `New.CMLattice.monomialSection`: For j = (a, b, c), the section θ^a·(C.σ²)^b·G^c of degree
  a + 2b + 3c, with C.σ the sigma function and G = `New.CMLattice.translatedYThetaCube`.

## Relation to the literature

Part of a known result: Main theorem of complex multiplication for elliptic curves, soft form. See
`Lib.CM.ChowlaSelberg`. No reciprocity law is used: the conjugate lattice comes from uniformisation,
and points are matched by transporting sections.
-/

/-!
## Transport of sections and points to a conjugate curve

The series of `x` and `y` are conjugate because they solve the same differential system.
-/

section ConjugateCurve

namespace New

open _root_.GRHReadable.New.CMLattice _root_.GRHReadable.PowerSeries _root_.PowerSeries

variable {d d' : ℕ} {C D : CMLattice d} {a : ℂ} [PrimeSevenModEight d] (σ : Gal(ℂ/QuadField d))

/-! ### Conjugate isogenies -/

/-! ### The conjugate CM datum -/

/-! ### The theta function of a conjugate datum -/

omit [PrimeSevenModEight d] in
/-- A section is fixed by its zeros up to a constant. Let `a ≠ 0` and let `g(z) = (T_u θ)(a z)`,
with `θ` and the twisted translation `T_u` formed for a CM datum `E`, be a section of degree `m` of
`C`. A section `f` of degree `m` of `C` that vanishes at the zeros of `g` is a constant multiple of
`g`. -/
lemma CMLattice.exists_eq_const_mul_twistedTranslate_theta (C : CMLattice d) {e m : ℕ}
    (E : CMLattice e) {f : ℂ → ℂ} {u a : ℂ} (ha : a ≠ 0)
    (hg : (fun z : ℂ ↦ E.twistedTranslate 1 u E.θ (a * z)) ∈ C.sections m) (hf : f ∈ C.sections m)
    (h_zero : ∀ z : ℂ, E.twistedTranslate 1 u E.θ (a * z) = 0 → f z = 0) :
    ∃ c : ℂ, ∀ z : ℂ, f z = c * E.twistedTranslate 1 u E.θ (a * z) := by
  -- The quotient `q`, with `q * g = f`, is a section of degree `0`, hence constant.
  obtain ⟨q, hq_const, hq⟩ := C.exists_mul_eq_of_mem_sections E u C.sections_zero_le_const hg hf ha
    rfl h_zero
  obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hq_const
  exact ⟨c, fun z ↦ by simp [← hq]⟩

/-- Let `a ≠ 0` be an isogeny from `C` to `D` of degree `N`, let the invariants `a₁` of `C'`, `D'`
be the `σ`-conjugates of those of `C`, `D`, and let `σ a` be an isogeny from `C'` to `D'` of
degree `N` (the classes `PrimeSevenModEight` say that `d`, `d'` are primes ≡ 7 mod 8). Then the
quotient `θ' / σ θ` of Taylor series of theta functions (`thetaQuotient`) for `D` and `D'`, taken
at `σ a * z`, is the `N`-th power of that for `C` and `C'`. -/
lemma rescale_thetaQuotient_of_conj_isogeny [PrimeSevenModEight d'] {C' D' : CMLattice d'} {N : ℕ}
    (hC : C'.a₁ = σ C.a₁) (hD : D'.a₁ = σ D.a₁) (ha : C.IsIsogeny D.periodPair a N) (ha₀ : a ≠ 0)
    (h_isog : C'.IsIsogeny D'.periodPair (σ a) N) :
    rescale (σ a) (thetaQuotient D σ D') = thetaQuotient C σ C' ^ N := by
  obtain ⟨A, -, B, hB, -, hB_zero, -, hB_ser, h_quot⟩ := exists_conj_isogeny_sections σ hC hD ha
  -- `B` and `D'.θ (σ a * z)` are sections of degree `N` and the first vanishes at the zeros of
  -- the second, so their quotient is constant; both are 1 at 0, so they are equal.
  have h_zero (z : ℂ) (hz : D'.θ (σ a * z) = 0) : B z = 0 := by
    have h_notMem : σ a * z ∉ D'.Λ := fun h ↦
      D'.t_notMem ((add_mem_cancel_left h).1 (D'.theta_eq_zero_iff.1 hz))
    simpa [hz, h_notMem] using h_quot z
  have hB_eq : B = fun z ↦ D'.θ (σ a * z) := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ z : ℂ, B z = c * D'.θ (σ a * z) := by
      simpa using C'.exists_eq_const_mul_twistedTranslate_theta D' (u := 0) (a := σ a)
        (by simpa using ha₀) (by simpa using C'.comp_mul_mem_sections h_isog D'.theta_mem) hB
        (by simpa using h_zero)
    obtain rfl : 1 = c := by simpa [hB_zero] using hc 0
    simpa [funext_iff] using hc
  have hθ : taylorAtZero D'.θ = thetaQuotient D σ D' * taylorVia (↑σ) D.θ := by
    simpa [monomialSection] using taylorAtZero_monomialSection σ hD (1, 0, 0)
  -- Compare the two forms of the series of `B` and cancel the conjugate series of `D.θ (a * z)`.
  have h_series : rescale (σ a) (taylorAtZero D'.θ) =
      thetaQuotient C σ C' ^ N * rescale (σ a) (taylorVia σ D.θ) := by
    simpa [taylorVia, ← rescale_map, hB_eq] using hB_ser
  rw [hθ, map_mul] at h_series
  exact mul_right_cancel₀ (ne_of_apply_ne (coeff 0) (by simp)) h_series

/-- For a prime `d ≡ 7 (mod 8)` the number `ω = (1 + i√d) / 2` has modulus greater than 1. -/
lemma one_lt_norm_quadGen : 1 < ‖quadGen d‖ := by
  have hd : (3 : ℝ) < d := mod_cast (by grind [PrimeSevenModEight] : 3 < d)
  have h_sq : ‖quadGen d‖ ^ 2 = (1 + d) / 4 := by
    norm_num [quadGen, div_pow, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg (quadGen d)]

namespace CMLattice

/-- Let `d` be a prime `≡ 7 (mod 8)` and `σ` an automorphism of `ℂ` over `ℚ(√-d)`. Let `C`, `D` be
CM lattices, each a lattice stable under `𝓞_K` with a point `t` of order two scaled so that
`℘''(t) = 2`, a square root `a₁` of `12 ℘(t)`, and a theta function. If `D.a₁ = σ C.a₁`, the Taylor
series of the theta function of `D` is the `σ`-conjugate of that of `C`: the quotient `θ' / σ θ` is
1. -/
lemma thetaQuotient_eq_one (hD : D.a₁ = σ C.a₁) : thetaQuotient C σ D = 1 := by
  -- Write `q = thetaQuotient C σ D`, `ω = quadGen d`, and suppose `q - 1 = X ^ n * W` with
  -- `W 0 ≠ 0`. The relation `q (ω z) = q ^ (ω ω̄)` gives `ω ^ n = ω ω̄` in degree `n`; moduli give
  -- `n = 2`, so `ω` would be real.
  by_contra h_ne
  obtain ⟨n, W, hW, h_fac⟩ :
      ∃ (n : ℕ) (W : ℂ⟦X⟧), ¬X ∣ W ∧ thetaQuotient C σ D - 1 = X ^ n * W :=
    WfDvdMonoid.max_power_factor (sub_ne_zero.2 h_ne) X_irreducible
  let ω : ℂ := quadGen d
  have hω_mem : ω ∈ quadInt d := quadGen_mem_quadInt
  have hω_norm : 1 < ‖ω‖ := one_lt_norm_quadGen
  have hω_ne : ω ≠ 0 := norm_pos_iff.1 (one_pos.trans hω_norm)
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt hω_mem)
  have h_norm : ω * star ω = N := by simpa [(area_pos C.periodPair).ne'] using hN.2
  have h_rescale : rescale ω (thetaQuotient C σ D - 1) = thetaQuotient C σ D ^ N - 1 := by
    have h_isog : D.IsIsogeny D.periodPair (σ ω) N := by
      simpa [hω_mem] using ⟨D.mul_mem_of_quadInt hω_mem, by simp [← h_norm]⟩
    simpa [hω_mem] using rescale_thetaQuotient_of_conj_isogeny σ hD hD hN hω_ne h_isog
  -- The coefficients of `X ^ n` are `ω ^ n * W 0` and `W 0 * N`, as `q` has constant term 1.
  have h_pow : ω ^ n = ω * star ω := by
    have h_series : rescale ω (X ^ n * W) =
        X ^ n * (W * ∑ i ∈ Finset.range N, thetaQuotient C σ D ^ i) := by
      rw [← mul_assoc, ← h_fac, mul_geom_sum, h_rescale]
    have h_coeff : ω ^ n * constantCoeff W = constantCoeff W * N := by
      simpa [coeff_X_pow_mul', thetaQuotient] using
        (coeff_rescale ..).symm.trans (congrArg (coeff n) h_series)
    rw [h_norm]
    exact mul_right_cancel₀ (mt X_dvd_iff.2 hW) (h_coeff.trans (mul_comm _ _))
  obtain rfl : n = 2 := by
    have h_moduli : ‖ω‖ ^ n = ‖ω‖ ^ 2 := by rw [← norm_pow, h_pow, norm_mul, norm_star, sq]
    exact pow_right_injective₀ (by positivity) hω_norm.ne' h_moduli
  -- This is absurd: `ω = (1 + i√d) / 2` has a nonzero imaginary part.
  have h_real : ω = star ω := mul_left_cancel₀ hω_ne (by rw [← h_pow, sq])
  simp [ω, quadGen, Complex.ext_iff, NeZero.ne, eq_neg_iff_add_eq_zero] at h_real

/-- If `D.a₁ = σ C.a₁` for an automorphism `σ` of `ℂ` over `K`, the Taylor series at 0 of every
monomial section of `D` is the `σ`-conjugate of that of `C`. -/
lemma taylorAtZero_monomialSection_eq_taylorVia {C D : CMLattice d} (hD : D.a₁ = σ C.a₁)
    (j : ℕ × ℕ × ℕ) : taylorAtZero (D.monomialSection j) = taylorVia σ (C.monomialSection j) := by
  simpa [thetaQuotient_eq_one σ hD] using taylorAtZero_monomialSection σ hD j

/-- If `D.a₁ = σ C.a₁` for an automorphism `σ` of `ℂ` over `K`, the Taylor series at 0 of the
theta function of `D` is the `σ`-conjugate of that of `C`. -/
lemma taylorAtZero_theta_eq_taylorVia (hD : D.a₁ = σ C.a₁) :
    taylorAtZero D.θ = taylorVia σ C.θ := by
  simpa [monomialSection] using taylorAtZero_monomialSection_eq_taylorVia σ hD (1, 0, 0)

/-! ### Translates of θ by torsion points -/

variable (C D)

section

omit [PrimeSevenModEight d]

/-- The twisted translate of `θ` by `u + u` takes the value `θ u` at `-u`. -/
lemma twistedTranslate_add_self_apply_neg (u : ℂ) :
    C.twistedTranslate 1 (u + u) C.θ (-u) = C.θ u := by
  -- `hermitianForm` stays folded: the exponent of the translate vanishes by linearity alone.
  simp [thetaShift_apply, -hermitianForm_apply]

/-- If `θ u = 0`, the twisted translate of `θ` by `u + u` takes the value `-1` at 0. -/
lemma twistedTranslate_add_self_apply_zero {u : ℂ} (hu : C.θ u = 0) :
    C.twistedTranslate 1 (u + u) C.θ 0 = -1 := by
  -- Here `u + C.t` is a period, hence so are `u + u` and `u - C.t`, and the sign is `-1`.
  have h_add : u + C.t ∈ C.Λ := C.theta_eq_zero_iff.1 hu
  have h_two : u + u ∈ C.Λ := by simpa using add_mem h_add (sub_mem h_add C.two_t_mem)
  have h_half : (u + u) / 2 - C.t ∈ C.Λ := by simpa using sub_mem h_add C.two_t_mem
  rw [(C.twistedTranslate_theta_eq_neg_iff h_two).mpr h_half, Pi.neg_apply, theta_zero]

/-- Let `N u` be a period of `C` for a natural number `N`, and let `l` be a period. Then the
twisted translate `z ↦ exp (-π (z ū + |u|² / 2) / area Λ) * θ (z + u)` of the theta function by the
point `u + 2 N l` is its twisted translate by `u`. -/
lemma twistedTranslate_theta_add_two_mul (C : CMLattice d) {u l : ℂ} {N : ℕ}
    (hu : (N : ℂ) * u ∈ C.Λ) (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 (u + 2 * N * l) C.θ = C.twistedTranslate 1 u C.θ := by
  -- Moving by the period `2 N l` multiplies the translate by the multiplier there, which is `1`,
  -- and by `exp (-π i E(u, 2 N l)) = exp (-2 π i E(N u, l)) = 1`, as `E(N u, l)` is an integer.
  have h_Nl : (N : ℂ) * l ∈ C.Λ := by simpa using nsmul_mem hl N
  have h_period : 2 * N * l ∈ C.Λ := by simpa [two_mul, add_mul] using add_mem h_Nl h_Nl
  have h_multiplier : C.multiplier (2 * N * l) = 1 := by
    have h_eq : (C.t + C.t + 2 * N * l) / 2 = C.t + N * l := by ring
    simp [C.multiplier_eq_neg_sigmaSign h_period, sigmaSign, h_eq, add_mem_cancel_right h_Nl,
      C.t_notMem]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, C.hermitianForm.riemannForm (N * u) l = k :=
    C.isAppellHumbert_multiplier.le_dualLattice hu l hl
  have h_form : (1 • C.hermitianForm).riemannForm u (2 * N * l) = 2 * k := by
    simp [← hk, riemannForm_hermitianForm]
    ring
  have h_phase : Complex.exp
      (-(Real.pi * Complex.I * (1 • C.hermitianForm).riemannForm u (2 * N * l))) = 1 := by
    rw [h_form, Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  rw [CMLattice.twistedTranslate, IsAppellHumbert.thetaShift_add_eq_smul_of_mem C.theta_mem u
    h_period,
    h_phase, pow_one, h_multiplier, one_mul, one_smul]

end

/-- Let `e` and `m` be nonzero natural numbers such that `Ω e` and `m s Ω` are periods of `C`, and
let `(s' - s) / (2 m e)` be integral. Then the translate of `θ` by `s' Ω` is its translate by
`s Ω`. -/
lemma twistedTranslate_theta_eq_of_isIntegral (C : CMLattice d) {Ω : ℂ} {e m : ℕ}
    {s s' : QuadField d} (he : e ≠ 0) (hm : m ≠ 0) (hΩ : Ω * e ∈ C.Λ) (hs : (m : ℂ) * (s * Ω) ∈ C.Λ)
    (h_int : IsIntegral ℤ ((s' - s) / ((2 * m * e : ℕ) : QuadField d))) :
    C.twistedTranslate 1 (s' * Ω) C.θ = C.twistedTranslate 1 (s * Ω) C.θ := by
  -- `s' Ω = s Ω + 2 m l` with the period `l = k Ω e`, where `k = (s' - s) / (2 m e)`.
  let k : QuadField d := (s' - s) / ((2 * m * e : ℕ) : QuadField d)
  have hl : (k : ℂ) * (Ω * e) ∈ C.Λ := C.mul_mem_of_quadInt ⟨⟨k, h_int⟩, rfl⟩ hΩ
  have h_split : (s' : ℂ) * Ω = s * Ω + 2 * m * (k * (Ω * e)) := by
    push_cast [k, show ((2 : QuadField d) : ℂ) = 2 from map_ofNat (QuadField d).val 2]
    field
  rw [h_split, C.twistedTranslate_theta_add_two_mul hs hl]

/-- Let `n` be an integer with `n s ∈ 𝓞_K`, and let `v` be a period of `C`. The translate of
`θ` by `s v`, taken at `n z`, is a section of degree `n²`. -/
lemma twistedTranslate_theta_comp_intCast_mul_mem (C : CMLattice d) {n : ℤ} {s v : ℂ}
    (hs : n * s ∈ quadInt d) (hv : v ∈ C.Λ) :
    (fun z : ℂ ↦ C.twistedTranslate 1 (s * v) C.θ (n * z)) ∈ C.sections (1 * (n * n).natAbs) := by
  have h_per : n * (s * v) ∈ C.Λ := by simpa [mul_assoc] using C.mul_mem_of_quadInt hs hv
  have h_isog : C.IsIsogeny C.periodPair (starRingEnd ℂ n) (n * n).natAbs :=
    ⟨fun l hl ↦ by simpa using zsmul_mem hl n, by simp⟩
  simpa using C.twistedTranslate_comp_mem h_isog h_per

/-- Suppose that for all `m`, every section `f` of `D` of degree `m` has a `σ`-conjugate section of
`C` with value `μ ^ m * σ (f u')` at `u`, `σ` being an automorphism of `ℂ` over `K`. Then for
`a ∈ quadInt d` there is one `N` such that, for all `m` and all such `f`, every entire function with
Taylor series conjugate to that of `f` takes the value `μ ^ (m N) * σ (f (a u'))` at `a u`. -/
lemma exists_forall_apply_mul_eq_pow_mul {C D : CMLattice d} {a u u' μ : ℂ} (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u')) :
    ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ D.sections m → taylorAtZero g = taylorVia σ f →
      Differentiable ℂ g → g (a * u) = μ ^ (m * N) * σ (f (a * u')) := by
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (D.mul_mem_of_quadInt ha)
  refine ⟨N, fun {m f g} hf hfg hg ↦ ?_⟩
  -- Transport `f (a z)`; by uniqueness of Taylor series the result is `g (a z)`.
  obtain ⟨G, hG, hG_ser, hG_val⟩ := transport (D.comp_mul_mem_sections hN hf)
  have hf_diff : Differentiable ℂ f := hf.1
  obtain rfl : G = fun z : ℂ ↦ g (a * z) := by
    refine eq_of_taylorAtZero_eq hG.1 (by fun_prop) ?_
    simp (disch := fun_prop) [hG_ser, hfg, taylorVia, ← rescale_map,
      map_eq_self_of_mem_quadInt σ ha]
  exact hG_val

/-- In the situation of `exists_forall_apply_mul_eq_pow_mul` (each section `f` of degree `m` of `D`
gives a section of `C` with conjugate series and value `μ ^ m * σ (f u')` at `u`; `a ∈ quadInt d`)
let `μ ≠ 0`. If the Taylor series of the entire function `g` is conjugate to that of the section `f`
of `D`, then `g` vanishes at `a u` exactly when `f` vanishes at `a u'`. -/
lemma apply_mul_eq_zero_iff_of_transport {C D : CMLattice d} {a u u' μ : ℂ} {m : ℕ} {f g : ℂ → ℂ}
    (hμ : μ ≠ 0) (ha : a ∈ quadInt d)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g u = μ ^ m * σ (f u'))
    (hf : f ∈ D.sections m) (hfg : taylorAtZero g = taylorVia σ f) (hg : Differentiable ℂ g) :
    g (a * u) = 0 ↔ f (a * u') = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_apply_mul_eq_pow_mul σ ha transport
  simp [hN hf hfg hg, hμ]

/-- If `n ≠ 0`, the lattice of `C` is `2 n² w 𝓞_K` and the translate of `θ` by `2 n² s w` vanishes
at `n z`, then `z = (b - 2 n s) w` for some `b ∈ quadInt d`. -/
lemma exists_quadInt_of_twistedTranslate_theta_eq_zero (C : CMLattice d) {n : ℤ} {s w z : ℂ}
    (hn : n ≠ 0) (hΛ : ∀ {l : ℂ}, l ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, 2 * n ^ 2 * w * a = l)
    (hz : C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z) = 0) :
    ∃ b ∈ quadInt d, z = (b - (n * s + n * s)) * w := by
  replace hz : n * z + s * (2 * n ^ 2 * w) + C.t ∈ C.Λ := by simpa [thetaShift_apply] using hz
  -- Twice a point congruent to `C.t` modulo the lattice is a period.
  obtain ⟨b, hb, hb_eq⟩ : ∃ b ∈ quadInt d, 2 * n ^ 2 * w * b =
      n • (n * z + s * (2 * n ^ 2 * w) + C.t + (n * z + s * (2 * n ^ 2 * w) + C.t -
        (C.t + C.t))) :=
    hΛ.1 (zsmul_mem (add_mem hz (sub_mem hz C.two_t_mem)) n)
  refine ⟨b, hb, mul_left_cancel₀ (a := (2 * n ^ 2 : ℂ)) (by simp [hn]) ?_⟩
  rw [zsmul_eq_mul] at hb_eq
  linear_combination -hb_eq

/-- `sections m` are the theta functions with form `m H` and multiplier `χ^m`;
`twistedTranslate m y f` is `z ↦ exp(−mπ(zȳ + |y|²/2)/A) f(z + y)`, `A` the area of `Λ`; `quadInt d`
is the image of `𝓞_K` in `ℂ`. Suppose the Taylor series of `C.θ` at 0 is the `σ`-conjugate of that
of `D.θ`. Suppose also that each degree-`m` section `f` of `D` gives a section `g` of `C` with
conjugate series and `g w = μ^m σ(f w')`, where `μ ≠ 0`. Let `n s ∈ quadInt d` and `2 n² w' ∈ D.Λ`.
If `c` times the degree-1 translate of `C.θ` by `s 2n² w`, at `n z`, is a degree-`n²` section whose
series is the conjugate of that of the translate of `D.θ` by `s 2n² w'` at `n z`, then `c = 1`. -/
lemma eq_one_of_taylorVia_twistedTranslate_theta {C D : CMLattice d} {n : ℤ} {s w w' c μ : ℂ}
    (hμ : μ ≠ 0) (hs : n * s ∈ quadInt d) (hv : 2 * n ^ 2 * w' ∈ D.Λ)
    (hθ : taylorAtZero C.θ = taylorVia σ D.θ)
    (transport : ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m →
      ∃ g ∈ C.sections m, taylorAtZero g = taylorVia σ f ∧ g w = μ ^ m * σ (f w'))
    (hg : (fun z : ℂ ↦ c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) ∈
      C.sections (1 * (n * n).natAbs))
    (hg_ser : taylorAtZero (fun z : ℂ ↦
        c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z)) =
      taylorVia σ (fun z : ℂ ↦ D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (n * z))) :
    c = 1 := by
  -- The translate is by `2 p`, `p = n² s w`. At `n z = -p` its exponential factor is 1, so its
  -- value is `θ_C p`, as is that of `θ_C (n z)`; likewise for `D`. If `θ_C p = 0`, both translates
  -- take the value `-1` at 0.
  have h_scaled_mem (E : CMLattice d) :
      (fun z : ℂ ↦ E.θ (n * z)) ∈ E.sections (1 * (n * n).natAbs) := by
    simpa using E.twistedTranslate_theta_comp_intCast_mul_mem hs (zero_mem _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ {m : ℕ} {f g : ℂ → ℂ}, f ∈ D.sections m →
      taylorAtZero g = taylorVia σ f → Differentiable ℂ g →
      g (-(n * s) * w) = μ ^ (m * N) * σ (f (-(n * s) * w')) :=
    exists_forall_apply_mul_eq_pow_mul σ (neg_mem hs) transport
  have h_shift : c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (-(n * (n * s * w))) =
      μ ^ ((n * n).natAbs * N) *
        σ (D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (-(n * (n * s * w')))) := by
    simpa using hN (D.twistedTranslate_theta_comp_intCast_mul_mem hs hv) hg_ser hg.1
  have h_plain : C.θ (n * (n * s * w)) =
      μ ^ ((n * n).natAbs * N) * σ (D.θ (n * (n * s * w'))) := by
    have h_scaled : taylorAtZero (fun z : ℂ ↦ C.θ (n * z)) =
        taylorVia σ (fun z : ℂ ↦ D.θ (n * z)) := ext (by simp [hθ])
    simpa using hN (h_scaled_mem D) h_scaled (h_scaled_mem C).1
  have h_origin : c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ 0 =
      σ (D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ 0) := by
    simpa using congrArg constantCoeff hg_ser
  have h_double (v : ℂ) : s * (2 * n ^ 2 * v) = n * (n * s * v) + n * (n * s * v) := by ring
  rw [h_double, h_double] at h_shift h_origin
  by_cases hp : C.θ (n * (n * s * w)) = 0
  · have hq : D.θ (n * (n * s * w')) = 0 := by simpa [hp, hμ] using h_plain
    rw [C.twistedTranslate_add_self_apply_zero hp,
      D.twistedTranslate_add_self_apply_zero hq] at h_origin
    simpa using h_origin
  · rw [twistedTranslate_add_self_apply_neg, twistedTranslate_add_self_apply_neg,
      ← h_plain] at h_shift
    exact (mul_eq_right₀ hp).1 h_shift

/-- Let `d` be a prime `≡ 7 (mod 8)` and `K = ℚ(√-d)`. Let `C`, `D` be CM lattices, each a lattice
stable under `𝓞_K` with a point `t` of order two scaled so that `℘''(t) = 2`, a square root `a₁` of
`12 ℘(t)`, and a theta function `θ`. Suppose `D.a₁ = σ C.a₁` for an automorphism `σ` of `ℂ` over
`K`, and the lattice of `C` is `Ω 𝓞_K`. Then for every finite set `S ⊆ K` there is a period `v` of
`D` such that, for all `s ∈ S`, applying `σ` to the Taylor coefficients at 0 of the translate of `θ`
by `s Ω` gives those of the translate by `s v` of the theta function of `D`. The translate by `u` is
the twisted one, `z ↦ exp (-π (z ū + |u|² / 2) / area Λ) * θ (z + u)`. -/
lemma exists_taylorVia_twistedTranslate_theta (hD : D.a₁ = σ C.a₁) (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z) (S : Finset (QuadField d)) :
    ∃ v ∈ D.latticeModule, ∀ s ∈ S, taylorVia σ (C.twistedTranslate 1 (s * Ω) C.θ) =
      taylorAtZero (D.twistedTranslate 1 (s * v) D.θ) := by
  -- Take `n ≠ 0` with `n S ⊆ 𝓞_K`, write `Ω = 2 n² w` and transport by `σ.symm` from `D` to `C`;
  -- a point `w'` of `D` matches `w`, and `v = 2 n² w'`. The transport of `(T_{s v} θ_D)(n z)`
  -- vanishes at the zeros of `(T_{s Ω} θ_C)(n z)`, so it is a multiple of it, and comparing
  -- values gives the factor 1.
  obtain ⟨n, hn, hS⟩ : ∃ n : ℤ, n ≠ 0 ∧ ∀ s ∈ S, IsIntegral ℤ (n • s) :=
    exists_integral_multiples ℤ ℚ S
  obtain ⟨w, rfl⟩ : (2 * n ^ 2 : ℂ) ∣ Ω := by simp [hn]
  have hC : C.a₁ = σ.symm D.a₁ := by simp [hD]
  have hΩ : 2 * n ^ 2 * w ∈ C.Λ := hΛ.2 ⟨1, by simp, mul_one _⟩
  -- As `thetaQuotient D σ.symm C = 1`, the transported series are plainly conjugate.
  obtain ⟨w', μ, hμ, transport⟩ : ∃ w' : ℂ, ∃ μ ≠ (0 : ℂ),
      ∀ {m : ℕ} {f : ℂ → ℂ}, f ∈ D.sections m → ∃ g ∈ C.sections m,
        taylorAtZero g = taylorVia σ.symm f ∧ g w = μ ^ m * σ.symm (f w') := by
    obtain ⟨w', μ, hμ, -, h_section⟩ := exists_conjugate_section σ.symm hC w
    simp only [thetaQuotient_eq_one σ.symm hC, one_pow, one_mul] at h_section
    exact ⟨w', μ, hμ, h_section⟩
  have h_mon_zero {a : ℂ} (ha : a ∈ quadInt d) (j : ℕ × ℕ × ℕ) :
      C.monomialSection j (a * w) = 0 ↔ D.monomialSection j (a * w') = 0 :=
    apply_mul_eq_zero_iff_of_transport σ.symm hμ ha transport (D.monomialSection_mem j)
      (taylorAtZero_monomialSection_eq_taylorVia σ.symm hC j) (C.monomialSection_mem j).1
  -- The zeros of `C.σ ^ 2` and `D.σ ^ 2` are the periods.
  have hv : 2 * n ^ 2 * w' ∈ D.Λ := by
    simpa [monomialSection] using (h_mon_zero (mod_cast intCast_mem _ (2 * n ^ 2)) (0, 1, 0)).1
      (by simpa [monomialSection] using hΩ)
  refine ⟨2 * n ^ 2 * w', hv, fun s hsS ↦ ?_⟩
  have hs : n * (s : ℂ) ∈ quadInt d :=
    ⟨⟨n * s, by simpa [zsmul_eq_mul, mem_integralClosure_iff] using hS s hsS⟩, rfl⟩
  have h_sec := D.twistedTranslate_theta_comp_intCast_mul_mem hs hv
  -- `g` is the transport of the translate by `s v` of `D.θ`, taken at `n z`.
  obtain ⟨g, hg, hg_ser⟩ : ∃ g ∈ C.sections (1 * (n * n).natAbs), taylorAtZero g =
      taylorVia σ.symm (fun z ↦ D.twistedTranslate 1 (s * (2 * n ^ 2 * w')) D.θ (n * z)) :=
    (transport h_sec).imp fun _ h ↦ h.imp_right And.left
  have h_vanish (z : ℂ) (hz : C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z) = 0) :
      g z = 0 := by
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ quadInt d, z = (b - (n * s + n * s)) * w :=
      C.exists_quadInt_of_twistedTranslate_theta_eq_zero hn hΛ hz
    have h_point (u : ℂ) :
        n * ((b - (n * s + n * s)) * u) + s * (2 * n ^ 2 * u) = n * b * u := by ring
    have h_theta : n * b * w + C.t ∈ C.Λ ↔ n * b * w' + D.t ∈ D.Λ := by
      simpa [monomialSection] using h_mon_zero (zsmul_mem hb n) (1, 0, 0)
    have hbw : n * b * w + C.t ∈ C.Λ := by simpa [thetaShift_apply, h_point] using hz
    refine (apply_mul_eq_zero_iff_of_transport σ.symm hμ (sub_mem hb (add_mem hs hs)) transport
      h_sec hg_ser hg.1).2 ?_
    simpa [thetaShift_apply, h_point] using h_theta.1 hbw
  obtain ⟨c, hc⟩ := C.exists_eq_const_mul_twistedTranslate_theta C (Int.cast_ne_zero.2 hn)
    (C.twistedTranslate_theta_comp_intCast_mul_mem hs hΩ) hg h_vanish
  obtain rfl : g = fun z : ℂ ↦ c * C.twistedTranslate 1 (s * (2 * n ^ 2 * w)) C.θ (n * z) :=
    funext hc
  obtain rfl : c = 1 := eq_one_of_taylorVia_twistedTranslate_theta σ.symm hμ hs hv
    (taylorAtZero_theta_eq_taylorVia σ.symm hC) transport hg hg_ser
  -- Apply `σ` to the `k`-th coefficient of `hg_ser` and undo the scaling by `n`.
  ext k
  simpa [hn] using congrArg σ (PowerSeries.ext_iff.1 hg_ser k)

end CMLattice

end New

end ConjugateCurve
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.Doubling
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Doubling formulas for θ and σ and the quartic forms of doubling

The file expresses `θ(2 z)` and `σ(2 z) ^ 2` in `θ(z)` and `σ(z)`. The quartic forms of doubling,
`doublingForms c`, are defined over any commutative ring; over `ℂ` with `c = a₁`, their values at
`(θ², σ²)` are the square of the formula for `θ(2 z)` and the formula for `σ(2 z) ^ 2`. These facts
serve to prove the cases of the theorem on Siegel units (integrality and units at torsion points)
that are used; see `Lib.CM.Integrality.TorsionValues` and `Lib.CM.Integrality.IntegralSections`.

Notions from other files:
* `C : CMLattice d`: a lattice `Λ = C.Λ` in `ℂ` with a point `t = C.t` of order two modulo `Λ`,
  scaled so that `℘''(t) = 2`, and a square root `a₁ = C.a₁` of `12 ℘(t)`.
* `C.σ`, `C.θ`: the sigma function of `Λ`, and its twisted translate by `t` normalised to `1` at
  `0`; the zeros of `θ` are the `z` with `z + t ∈ Λ`.
* `C.translatedX`: the function `x(z) = ℘(z + t) - ℘(t)`, equal to `σ² / θ²` off `t + Λ`.
* `C.twistedTranslate m y`: the translation `T_y` by `y`, twisted by the exponential factor of
  degree `m`.

## Main definitions and results

* `New.doublingForms c`: the pair of quartic forms of doubling.
* `New.CMLattice.sigma_two_mul_eq`: `σ(2 z) = x' θ ^ 4` off `t + Λ`.
* `New.CMLattice.theta_two_mul`, `New.CMLattice.sigma_two_mul_sq`: `θ(2 z)` and `σ(2 z) ^ 2` as
  polynomials in `θ` and `σ`.
* `New.norm_doublingForms`: if `c` is integral and `c ^ 4 - 64` is a unit, the forms raise the
  maximum norm of a pair to the fourth power.
* `New.norm_det_eq_one_of_iterate_doublingForms`: a criterion for two pairs to reduce to distinct
  points of the projective line over the residue field.

## Relation to the literature

Known result: the duplication formulas for theta and sigma functions. Source: DLMF, Chapters 20 and
23.

Known result: good reduction of the duplication map on the `x`-coordinate of an elliptic curve.
Source: Silverman, *The Arithmetic of Dynamical Systems* (GTM 241, Springer, 2007), Chapters 2 and
6.
-/

/-!
## Doubling formulas for θ and σ

The formula `θ(2 z) = θ ^ 4 - σ ^ 4` is the addition formula for `θ` on the diagonal. The formula
`σ(2 z) = x' θ ^ 4` is the duplication formula of `σ` at `z + t`; it uses that the number
`c₀ = (T_t σ)(0)` is a fourth root of unity.
-/

section Doubling

open _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.PeriodPair _root_.PeriodPair

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- For a CM lattice `C` with point `t` of order two, the number `c₀ = (T_t σ)(0)` is a fourth root
of unity: `c₀ ^ 4 = 1`. Here `T_t` is the twisted translation of degree `1` by `t`, so
`c₀ = exp(−π |t|² / (2A)) σ(t)`, where `A` is the area of `Λ`. -/
lemma twistedTranslate_t_sigma_zero_pow_four : C.twistedTranslate 1 C.t C.σ 0 ^ 4 = 1 := by
  -- Translation by `t` turns `x θ² = σ²` into `x(z + t) σ² = c₀ ^ 4 θ²`, so that
  -- `c₀ ^ 4 = x(z) x(z + t) = 1`. We take `z = t / 2`.
  set c₀ : ℂ := C.twistedTranslate 1 C.t C.σ 0
  let z : ℂ := C.t / 2
  have hz : z ∉ C.Λ := fun h ↦ C.t_notMem (by simpa only [z, add_halves] using add_mem h h)
  have hzt : z + C.t ∉ C.Λ := fun h ↦ C.t_notMem <| by
    have ht : C.t = z + C.t + (z + C.t) - (C.t + C.t) := by
      simp only [z]
      ring
    rw [ht]
    exact sub_mem (add_mem h h) C.two_t_mem
  have hztt : z + C.t + C.t ∉ C.Λ := by rwa [add_assoc, add_mem_cancel_right C.two_t_mem]
  set e : ℂ := exp (C.hermitianForm C.t z + C.hermitianForm C.t C.t / 2)
  have h_translate : C.translatedX (z + C.t) * C.σ z ^ 2 = c₀ ^ 4 * C.θ z ^ 2 := by

    have h_sq : C.σ (z + C.t) ^ 2 = C.translatedX (z + C.t) * C.θ (z + C.t) ^ 2 :=
      C.sigma_sq_eq_translatedX_mul_theta_sq hztt
    have hσ : C.σ (z + C.t) = e * (c₀ * C.θ z) := C.sigma_add_t z
    have hθ : c₀ * C.θ (z + C.t) = -e * C.σ z := C.theta_add_t z
    refine mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero _ : e ≠ 0)) ?_
    calc e ^ 2 * (C.translatedX (z + C.t) * C.σ z ^ 2)
        = C.translatedX (z + C.t) * (-e * C.σ z) ^ 2 := by ring
      _ = c₀ ^ 2 * (C.translatedX (z + C.t) * C.θ (z + C.t) ^ 2) := by
        rw [← hθ]
        ring
      _ = e ^ 2 * (c₀ ^ 4 * C.θ z ^ 2) := by
        rw [← h_sq, hσ]
        ring
  have hθ_ne : C.θ z ≠ 0 := mt C.theta_eq_zero_iff.1 hzt
  refine mul_right_cancel₀ (pow_ne_zero 2 hθ_ne) ?_
  calc c₀ ^ 4 * C.θ z ^ 2 = C.translatedX z * C.translatedX (z + C.t) * C.θ z ^ 2 := by
        rw [← h_translate, C.sigma_sq_eq_translatedX_mul_theta_sq hzt]
        ring
    _ = 1 * C.θ z ^ 2 := by rw [C.translatedX_mul_translatedX_add_t hz hzt]

/-- Doubling for the normalised twisted translate `θ` of the sigma function `σ` of `C`:
`θ(2 z) = θ(z) ^ 4 - σ(z) ^ 4`. -/
lemma theta_two_mul (z : ℂ) : C.θ (2 * z) = C.θ z ^ 4 - C.σ z ^ 4 := by
  -- Both sides are entire. Off `t + Λ` this is the addition formula for `θ` at `(z, z)`, with
  -- `x θ² = σ²`.
  revert z
  refine C.eq_of_eq_off_lattice C.t (by fun_prop) (by fun_prop) fun z hz ↦ ?_
  have h_add : C.θ (z + z) * C.θ (z - z) =
      C.θ z ^ 2 * (C.θ z ^ 2 - C.translatedX z * C.σ z ^ 2) :=
    C.theta_add_mul_theta_sub hz z
  have hσ : C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := C.sigma_sq_eq_translatedX_mul_theta_sq hz
  rw [sub_self, theta_zero, mul_one, ← two_mul] at h_add
  linear_combination h_add + C.σ z ^ 2 * hσ

/-- Doubling for the sigma function `σ` of `C`: `σ(2 z) = x'(z) θ(z) ^ 4` away from the poles
`t + Λ` of `x(z) = ℘(z + t) - ℘(t)`, where `θ` is the normalised twisted translate of `σ` by `t`. -/
lemma sigma_two_mul_eq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ (2 * z) = deriv C.translatedX z * C.θ z ^ 4 := by
  -- This is the duplication formula `σ(2 w) = -℘'(w) σ(w) ^ 4` at `w = z + t`. The exponential
  -- factors cancel, the period `2 t` gives a sign, and `c₀ ^ 4 = 1` for `c₀ = (T_t σ)(0)`.
  set e : ℂ := exp (C.hermitianForm C.t z + C.hermitianForm C.t C.t / 2)
  have h_period : C.σ (2 * (z + C.t)) = -e ^ 4 * C.σ (2 * z) := by
    have h_exponent : 2 * C.hermitianForm C.t (2 * z) + 2 * C.hermitianForm C.t C.t =
        (4 : ℕ) * (C.hermitianForm C.t z + C.hermitianForm C.t C.t / 2) := by
      rw [two_mul z, map_add]
      push_cast
      ring
    rw [mul_add, two_mul C.t, C.sigma_add_two_t, h_exponent, exp_nat_mul]
  have h_fourth : C.σ (z + C.t) ^ 4 = e ^ 4 * C.θ z ^ 4 := by
    rw [C.sigma_add_t, mul_pow, mul_pow, C.twistedTranslate_t_sigma_zero_pow_four, one_mul]
  have h_deriv : deriv C.translatedX z = ℘'[C.periodPair] (z + C.t) := by
    rw [deriv_translatedX, translatedY]
    ring
  have h_double : C.σ (2 * (z + C.t)) = -℘'[C.periodPair] (z + C.t) * C.σ (z + C.t) ^ 4 :=
    sigma_two_mul C.periodPair hz
  rw [h_period, h_fourth, ← h_deriv] at h_double
  refine mul_left_cancel₀ (pow_ne_zero 4 (exp_ne_zero _ : e ≠ 0)) ?_
  linear_combination -h_double

/-- Doubling for the sigma function `σ` of `C`, in terms of `σ` and its normalised twisted translate
`θ` by `t`: `σ(2 z)² = θ² σ² (4 θ ^ 4 + a₁² θ² σ² + 4 σ ^ 4)` at `z`. -/
lemma sigma_two_mul_sq (z : ℂ) :
    C.σ (2 * z) ^ 2 = C.θ z ^ 2 * C.σ z ^ 2 *
      (4 * C.θ z ^ 4 + C.a₁ ^ 2 * C.θ z ^ 2 * C.σ z ^ 2 + 4 * C.σ z ^ 4) := by
  -- Both sides are entire, so it suffices to compare them off `t + Λ`.
  revert z
  refine C.eq_of_eq_off_lattice C.t (by fun_prop) (by fun_prop) fun z hz ↦ ?_
  have hσ : C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := C.sigma_sq_eq_translatedX_mul_theta_sq hz
  rw [C.sigma_two_mul_eq hz, mul_pow, C.deriv_translatedX_sq hz, hσ, pow_mul (C.σ z) 2 2, hσ]
  ring

end New.CMLattice

end Doubling

/-!
## The quartic forms of doubling over ℂ_p

If `c` is integral and `c ^ 4 - 64` is a unit, the two forms have no nontrivial common zero over
the residue field of `ℂ_p`.
-/

section DoublingForms

open _root_.IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime]

lemma residue_eq_zero_iff_norm_lt_one {a : valRingCp p} :
    residue (valRingCp p) a = 0 ↔ ‖(a : ℂ_[p])‖ < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integer_iff_norm_eq_one, (norm_coe_valRingCp_le_one a).lt_iff_ne]

/-- A pair over the valuation ring `valRingCp p` of `ℂ_p` reduces to `0` over the residue field if
and only if its maximum norm in `ℂ_p × ℂ_p` is less than one. -/
lemma map_residue_eq_zero_iff {v : valRingCp p × valRingCp p} :
    Prod.map (residue (valRingCp p)) (residue (valRingCp p)) v = 0 ↔
      ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ < 1 := by
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, Prod.fst_zero, Prod.snd_zero,
    residue_eq_zero_iff_norm_lt_one, Prod.norm_def, max_lt_iff, Subring.subtype_apply]

/-- A pair over the valuation ring of `ℂ_p` has maximum norm at most one. -/
lemma norm_map_subtype_le_one (v : valRingCp p × valRingCp p) :
    ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ ≤ 1 :=
  max_le (norm_coe_valRingCp_le_one v.1) (norm_coe_valRingCp_le_one v.2)

/-- A pair over the valuation ring of `ℂ_p` has maximum norm `1` in `ℂ_p × ℂ_p` if and only if its
reduction to the residue field is nonzero. -/
lemma norm_map_subtype_eq_one_iff_map_residue_ne_zero {v : valRingCp p × valRingCp p} :
    ‖Prod.map (valRingCp p).subtype (valRingCp p).subtype v‖ = 1 ↔
      Prod.map (residue (valRingCp p)) (residue (valRingCp p)) v ≠ 0 := by
  rw [Ne, map_residue_eq_zero_iff, (norm_map_subtype_le_one v).lt_iff_ne, not_not]

/-- If `c ∈ ℂ_p` is integral and `c ^ 4 - 64` is a unit, the quartic forms `doublingForms c` take
pairs of maximum norm `1` to pairs of maximum norm `1`. -/
lemma norm_doublingForms_eq_one {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (h_disc : ‖c ^ 4 - 64‖ = 1)
    {w : ℂ_[p] × ℂ_[p]} (hw : ‖w‖ = 1) : ‖doublingForms c w‖ = 1 := by
  lift c to valRingCp p using hc
  have h_res : residue (valRingCp p) c ^ 4 - 64 ≠ 0 := by
    have h_norm : ‖((c ^ 4 - 64 : valRingCp p) : ℂ_[p])‖ = 1 := by exact_mod_cast h_disc
    simpa only [map_sub, map_pow, map_ofNat] using
      mt residue_eq_zero_iff_norm_lt_one.1 h_norm.not_lt
  -- A pair of norm `1` has a nonzero reduction, which is not a common zero of the reduced forms.
  obtain ⟨v, rfl⟩ := exists_eq_map_subtype hw.le
  rw [norm_map_subtype_eq_one_iff_map_residue_ne_zero] at hw
  rw [← Subring.subtype_apply c, ← map_doublingForms,
    norm_map_subtype_eq_one_iff_map_residue_ne_zero, map_doublingForms]
  exact mt (eq_zero_of_doublingForms_eq_zero h_res) hw

/-- If `c ∈ ℂ_p` is integral and `c ^ 4 - 64` is a unit, the quartic forms `doublingForms c` raise
the maximum norm of a pair to the fourth power. -/
lemma norm_doublingForms {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (h_disc : ‖c ^ 4 - 64‖ = 1)
    (w : ℂ_[p] × ℂ_[p]) : ‖doublingForms c w‖ = ‖w‖ ^ 4 := by
  -- By homogeneity, divide by the coordinate of larger norm.
  obtain ⟨a, ha⟩ : ∃ a : ℂ_[p], ‖w‖ = ‖a‖ :=
    (max_choice ‖w.1‖ ‖w.2‖).elim (fun h ↦ ⟨w.1, h⟩) (fun h ↦ ⟨w.2, h⟩)
  obtain rfl | ha_ne := eq_or_ne a 0
  · obtain rfl : w = 0 := by simpa using ha
    simp [doublingForms]
  · have h_unit : ‖a⁻¹ • w‖ = 1 := by simp [norm_smul, ha, ha_ne]
    calc ‖doublingForms c w‖ = ‖doublingForms c (a • a⁻¹ • w)‖ := by rw [smul_inv_smul₀ ha_ne]
      _ = ‖a‖ ^ 4 * ‖doublingForms c (a⁻¹ • w)‖ := by rw [doublingForms_smul, norm_smul, norm_pow]
      _ = ‖w‖ ^ 4 := by rw [norm_doublingForms_eq_one hc h_disc h_unit, mul_one, ha]

/-- Let `c ∈ ℂ_p` be integral and let `w`, `w'` be pairs of maximum norm `1`. Let `doublingForms c`
send `(w₀, w₁)` to `((w₀² - w₁²)², w₀ w₁ (4 w₀² + c² w₀ w₁ + 4 w₁²))`. If `j` applications of this
map take `w` to a pair `(0, *)` of norm `1` and `w'` to a pair `(*, 0)`, then `w` and `w'` reduce to
distinct points of the projective line over the residue field, that is, their determinant
`w.1 w'.2 - w.2 w'.1` is a unit. -/
lemma norm_det_eq_one_of_iterate_doublingForms {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) {w w' : ℂ_[p] × ℂ_[p]}
    (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) {j : ℕ} (h_norm : ‖(doublingForms c)^[j] w‖ = 1)
    (h_fst : ((doublingForms c)^[j] w).1 = 0) (h_snd : ((doublingForms c)^[j] w').2 = 0) :
    ‖w.1 * w'.2 - w.2 * w'.1‖ = 1 := by
  lift c to valRingCp p using hc

  let red : valRingCp p × valRingCp p → ResidueField (valRingCp p) × ResidueField (valRingCp p) :=
    Prod.map (residue (valRingCp p)) (residue (valRingCp p))
  -- Both pairs and their iterates come from pairs over the valuation ring.
  obtain ⟨v, rfl⟩ := exists_eq_map_subtype hw.le
  obtain ⟨v', rfl⟩ := exists_eq_map_subtype hw'.le
  rw [← Subring.subtype_apply c, ← map_iterate_doublingForms] at h_norm h_fst h_snd
  let det : valRingCp p := v.1 * v'.2 - v.2 * v'.1
  change ‖(det : ℂ_[p])‖ = 1
  refine le_antisymm (norm_coe_valRingCp_le_one det) (not_lt.1 fun h_lt ↦ ?_)
  -- If the determinant is not a unit, the reduction of `w` is a multiple of that of `w'`.
  obtain ⟨a, ha⟩ : ∃ a : ResidueField (valRingCp p), red v = a • red v' := by
    refine exists_eq_smul_of_det_eq_zero
      (norm_map_subtype_eq_one_iff_map_residue_ne_zero.1 hw') ?_
    simpa [red, det] using residue_eq_zero_iff_norm_lt_one.2 h_lt
  -- The same holds after `j` steps, so both coordinates of the image of `w` reduce to `0`.
  have h_iter : red ((doublingForms c)^[j] v) = a ^ 4 ^ j • red ((doublingForms c)^[j] v') := by
    simp only [red, map_iterate_doublingForms] at ha ⊢
    rw [ha, iterate_doublingForms_smul]
  have h_zero : red ((doublingForms c)^[j] v) = 0 := by
    simp only [Prod.map_fst, Prod.map_snd, Subring.subtype_apply, ZeroMemClass.coe_eq_zero]
      at h_fst h_snd
    ext
    · simp [red, h_fst]
    · simp [h_iter, red, h_snd]
  exact norm_map_subtype_eq_one_iff_map_residue_ne_zero.1 h_norm h_zero

end New

end DoublingForms
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.TorsionValues
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of values of sections at torsion points

The file defines the value `torsionValue` at a point of a function with a degree `n` (the function
value times an exponential factor that depends on `n`), which is used for sections at torsion
points, and the property `HasIntegralValues`. For a prime `d ≡ 7 (mod 8)` the file shows that `a₁`
is integral, that `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points, and that monomials in `θ`, `σ²`
and the section `translatedYThetaCube` have integral torsion values. Here `translatedYThetaCube` is
`y θ³`, where `y` is the coordinate `translatedY` in the cubic `y² + a₁ x y = x³ + x`.

Notions from other files:
* `CMLattice d`: a lattice `Λ` with a point `t` of order two in `ℂ / Λ` and a coefficient `a₁` of
  its cubic. For `d ≠ 0` the lattice has complex multiplication by the integers of `ℚ(√-d)`.
* `σ` and `θ`: the sigma function of `Λ`, normalised so that twisted translation by a period
  multiplies it by a sign, and the theta function that vanishes exactly on `-t + Λ`.
* `twistedTranslate n v G`: the translate of a function `G` by `v`, multiplied by the exponential
  factor of `n` times the Hermitian form `H(l, z) = (π / area Λ) l̄ z`.
* `ιₚ`: the fixed embedding of `ℂ` into `ℂ_p` (`PadicPlace p`); integral means of norm at most `1`,
  that is, lying in `valRingCp p`, the set of elements of `ℂ_p` of norm at most `1`.

## Main definitions and results

* `New.CMLattice.torsionValue`, `New.CMLattice.HasIntegralValues`: the torsion value `G[u]` and the
  property that all of these are integral at torsion points.
* `New.CMLattice.norm_a₁_le_one`: `a₁` is integral, because `a₁ ^ 4 - 64` is a unit.
* `New.CMLattice.torsionValue_mul`, `New.CMLattice.torsionValue_comp_isogeny`,
  `New.CMLattice.torsionValue_twistedTranslate`: the rules for products, pull-backs and translates.
* `New.CMLattice.max_norm_torsionValue`: `max (|σ[u]|_p, |θ[u]|_p) = 1` at torsion points.
* `New.CMLattice.hasIntegralValues_monomialSection`: monomials have integral torsion values.

## Relation to the literature

Known result: the Weber invariants of discriminant `-d` with `d ≡ 7 mod 8` are integral. Source:
Birch, *Weber's class invariants*.

Known result: the integrality of Siegel functions at torsion points. Source: Kubert and Lang,
*Modular Units*.
-/

/-! ## Integrality of the coefficient `a₁` -/

namespace New.CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

/-- For a prime `d ≡ 7 (mod 8)` the coefficient `a₁` of the cubic of a CM lattice is integral in
`ℂ_p`. -/
lemma norm_a₁_le_one [PadicPlace p] : ‖ιₚ C.a₁‖ ≤ 1 := by
  -- `a₁ ^ 4 = (a₁ ^ 4 - 64) + 64` is a sum of two integral elements.
  have h_pow : ιₚ C.a₁ ^ 4 - 64 + 64 ∈ valRingCp p :=
    add_mem (mem_valRingCp_iff_norm_le_one.2 (C.norm_disc_eq_one ιₚ).le) (ofNat_mem _ 64)
  rwa [sub_add_cancel, mem_valRingCp_iff_norm_le_one, norm_pow,
    pow_le_one_iff_of_nonneg (norm_nonneg _) four_ne_zero] at h_pow

end New.CMLattice

/-!
## Torsion values and their norms

The proof of `max_norm_torsionValue` rests on three facts: doubling raises the norm of the nonzero
pair `(θ[u]², σ[u]²)` to the fourth power, this norm depends only on `u` modulo `Λ`, and modulo
`Λ` the orbit of a torsion point under doubling is finite.
-/

section TorsionValues

open _root_.Complex _root_.ComplexConjugate
open scoped _root_.Real

namespace New.CMLattice
variable {d : ℕ} (C : CMLattice d)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- For a torsion point `u` the norm in `ℂ_p × ℂ_p` of `w(u) = (θ[u]², σ[u]²)` depends only on `u`
modulo `Λ`: twisted translation by a period multiplies `θ` and `σ` by a sign. -/
lemma norm_squarePair_add_of_mem {u l : ℂ} (hu : C.IsTorsion u) (hl : l ∈ C.Λ) :
    ‖C.squarePair (p := p) (u + l)‖ = ‖C.squarePair (p := p) u‖ := by
  have h_sign {G : ℂ → ℂ} {s : ℂ} (hs : s = 1 ∨ s = -1) (hG : C.twistedTranslate 1 l G = s • G) :
      ‖ιₚ (C.torsionValue 1 G (u + l))‖ = ‖ιₚ (C.torsionValue 1 G u)‖ := by
    rw [← C.norm_torsionValue_twistedTranslate 1 G hu (.of_mem hl), hG]
    obtain rfl | rfl := hs
    · rw [one_smul]
    · simp [torsionValue_eq]
  have hθ : C.twistedTranslate 1 l C.θ = C.multiplier l • C.θ := C.twistedTranslate_theta_of_mem hl
  have hσ : C.twistedTranslate 1 l C.σ = sigmaSign C.periodPair l • C.σ := by
    simpa only [twistedTranslate, one_smul, pow_one] using thetaShift_of_mem sigma_mem_thetaSpace hl
  have h_sigmaSign (v : ℂ) : sigmaSign C.periodPair v = 1 ∨ sigmaSign C.periodPair v = -1 := by
    unfold sigmaSign
    split_ifs <;> simp
  have hχ : C.multiplier l = 1 ∨ C.multiplier l = -1 := by
    simpa [C.multiplier_eq_neg_sigmaSign hl, neg_eq_iff_eq_neg, or_comm] using h_sigmaSign _
  simp only [squarePair, Prod.norm_mk, norm_pow, h_sign hχ hθ, h_sign (h_sigmaSign l) hσ]

/-- For a prime `d ≡ 7 (mod 8)` the doubling formula for `θ` holds for torsion values:
`θ[2 u] = θ[u] ^ 4 - σ[u] ^ 4`. -/
lemma torsionValue_theta_two_mul [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 1 C.θ (2 * u) = C.torsionValue 1 C.θ u ^ 4 - C.torsionValue 1 C.σ u ^ 4 := by
  rw [torsionValue_two_mul]
  simp only [torsionValue_eq, theta_two_mul]
  ring

/-- For a prime `d ≡ 7 (mod 8)` the doubling formula for `σ²` holds for torsion values:
`σ[2 u]² = θ[u]² σ[u]² (4 θ[u] ^ 4 + a₁² θ[u]² σ[u]² + 4 σ[u] ^ 4)`. -/
lemma torsionValue_sigma_two_mul_sq [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 1 C.σ (2 * u) ^ 2 =
      C.torsionValue 1 C.θ u ^ 2 * C.torsionValue 1 C.σ u ^ 2 *
        (4 * C.torsionValue 1 C.θ u ^ 4 +
          C.a₁ ^ 2 * C.torsionValue 1 C.θ u ^ 2 * C.torsionValue 1 C.σ u ^ 2 +
          4 * C.torsionValue 1 C.σ u ^ 4) := by
  rw [torsionValue_two_mul]
  simp only [torsionValue_eq, mul_pow, sigma_two_mul_sq]
  ring

/-- For a prime `d ≡ 7 (mod 8)`, doubling acts on `w(u) = (θ[u]², σ[u]²)` through `doublingForms`,
the quartic forms `(w₀² - w₁²)²` and `w₀ w₁ (4 w₀² + a₁² w₀ w₁ + 4 w₁²)`. -/
lemma squarePair_two_mul [PrimeSevenModEight d] (u : ℂ) :
    C.squarePair (2 * u) = doublingForms (ιₚ C.a₁) (C.squarePair u) := by
  ext
  · simp only [squarePair, doublingForms, C.torsionValue_theta_two_mul u, map_sub, map_pow,
      ← pow_mul]
  · simpa only [squarePair, doublingForms, map_mul, map_add, map_pow, map_ofNat, ← pow_mul]
      using congrArg ιₚ (C.torsionValue_sigma_two_mul_sq u)

/-- For a prime `d ≡ 7 (mod 8)` the pair `w(2 ^ j u)` is the `j`-th iterate of the map
`doublingForms (ιₚ C.a₁)`, whose two quartic forms are given in `squarePair_two_mul`, at
`w(u) = (θ[u]², σ[u]²)`. -/
lemma squarePair_two_pow_mul [PrimeSevenModEight d] (u : ℂ) (j : ℕ) :
    C.squarePair (2 ^ j * u) = (doublingForms (ιₚ C.a₁))^[j] (C.squarePair u) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ← ih, ← squarePair_two_mul, pow_succ', mul_assoc]

/-- For a prime `d ≡ 7 (mod 8)`, doubling `j` times raises the norm of `w(u) = (θ[u]², σ[u]²)` to
the power `4 ^ j`. -/
lemma norm_squarePair_two_pow_mul [PrimeSevenModEight d] (u : ℂ) (j : ℕ) :
    ‖C.squarePair (2 ^ j * u)‖ = ‖C.squarePair u‖ ^ 4 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, squarePair_two_mul,
      norm_doublingForms C.norm_a₁_le_one (C.norm_disc_eq_one ιₚ), ih, ← pow_mul, pow_succ]

/-- For a prime `d ≡ 7 (mod 8)` the pair `w(u) = (θ[u]², σ[u]²)` has norm `1` in `ℂ_p × ℂ_p` at
every torsion point `u`. -/
lemma norm_squarePair [PrimeSevenModEight d] {u : ℂ} (hu : C.IsTorsion u) :
    ‖C.squarePair (p := p) u‖ = 1 := by
  have ⟨n, hn, hnu⟩ := hu
  -- The points `2 ^ i u` form a finite set modulo `Λ`, so two of them are congruent; doubling
  -- raises the norm to the fourth power, so two different powers of it are equal.
  obtain ⟨i, j, hij, h_mod⟩ := exists_ne_two_pow_modEq hn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 ^ j - 2 ^ i = (n : ℤ) * k := h_mod.dvd
  have h_shift : 2 ^ j * u = 2 ^ i * u + k • (n * u) := by
    rw [zsmul_eq_mul]
    have hk' : (2 ^ j - 2 ^ i : ℂ) = n * k := by exact_mod_cast hk
    linear_combination u * hk'
  have h_pow : ‖C.squarePair u‖ ^ 4 ^ j = ‖C.squarePair u‖ ^ 4 ^ i := by
    rw [← norm_squarePair_two_pow_mul, ← norm_squarePair_two_pow_mul, h_shift,
      C.norm_squarePair_add_of_mem (by exact_mod_cast hu.natCast_mul (2 ^ i)) (zsmul_mem hnu k)]
  by_contra h_ne
  have h_exp : 4 ^ j = 4 ^ i :=
    pow_right_injective₀ (norm_pos_iff.2 (C.squarePair_ne_zero u)) h_ne h_pow
  exact hij (Nat.pow_right_injective (by norm_num) h_exp).symm

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ` and a torsion point `u` (`u ∈ ℚ Λ`),
consider the degree-`1` torsion values `σ[u]` and `θ[u]` of the sigma function `σ` and of `C.θ`.
These are the values at `0` of their twisted translates by `u` for the Hermitian form of the
lattice. The larger of `‖ιₚ σ[u]‖` and `‖ιₚ θ[u]‖` is `1`. This is a form of the integrality of
Siegel functions at torsion points. -/
lemma max_norm_torsionValue [PrimeSevenModEight d] {u : ℂ} (hu : C.IsTorsion u) :
    max ‖ιₚ (C.torsionValue 1 C.σ u)‖ ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1 := by
  have h_sq : max ‖ιₚ (C.torsionValue 1 C.σ u)‖ ‖ιₚ (C.torsionValue 1 C.θ u)‖ ^ 2 = 1 := by
    rw [← C.norm_squarePair hu, max_comm]
    simp only [squarePair, Prod.norm_mk, norm_pow]
    exact pow_left_monotoneOn.map_max (norm_nonneg _) (norm_nonneg _)
  exact (pow_eq_one_iff_of_nonneg (le_max_of_le_left (norm_nonneg _)) two_ne_zero).1 h_sq

/-- For a CM lattice `C` with `d` a prime `≡ 7 (mod 8)`, the sigma function `C.σ` has integral
torsion values in degree `1` at the chosen place `ιₚ` above `p`: for every torsion point `u`, the
image of `σ[u]` under `ιₚ` has norm at most `1` in `ℂ_p`.

This is a local analogue of the integrality of the Siegel function at torsion points (Ramachandra,
Robert): only at the chosen place above `p`, for these CM lattices, and with the normalization of
`torsionValue`. -/
lemma hasIntegralValues_sigma [PrimeSevenModEight d] : C.HasIntegralValues (p := p) 1 C.σ :=
  fun _ hu ↦ le_of_max_le_left (C.max_norm_torsionValue hu).le

/-- For a prime `d ≡ 7 (mod 8)` the theta function has integral torsion values in the degree `1`. -/
lemma hasIntegralValues_theta [PrimeSevenModEight d] : C.HasIntegralValues (p := p) 1 C.θ :=
  fun _ hu ↦ le_of_max_le_right (C.max_norm_torsionValue hu).le

/-- For a prime `d ≡ 7 (mod 8)` the torsion values of `y θ³` (`translatedYThetaCube`) satisfy the
monic quadratic equation that the cubic gives after multiplication by `θ ^ 6`. -/
lemma torsionValue_translatedYThetaCube_sq_add [PrimeSevenModEight d] (u : ℂ) :
    C.torsionValue 3 C.translatedYThetaCube u ^ 2 +
      C.a₁ * C.torsionValue 1 C.θ u * C.torsionValue 1 C.σ u ^ 2 *
        C.torsionValue 3 C.translatedYThetaCube u =
      C.torsionValue 1 C.σ u ^ 6 + C.torsionValue 1 C.θ u ^ 4 * C.torsionValue 1 C.σ u ^ 2 := by
  simp only [torsionValue_eq]
  linear_combination exp (-(π * ‖u‖ ^ 2 / (2 * C.area))) ^ 6 * C.translatedYThetaCube_sq_add u

/-- For a prime `d ≡ 7 (mod 8)` the section `y θ³` has integral torsion values in the degree `3`,
as roots of monic quadratic equations with integral coefficients. -/
lemma hasIntegralValues_translatedYThetaCube [PrimeSevenModEight d] :
    C.HasIntegralValues (p := p) 3 C.translatedYThetaCube := by
  intro u hu
  set θu : ℂ_[p] := ιₚ (C.torsionValue 1 C.θ u)
  set σu : ℂ_[p] := ιₚ (C.torsionValue 1 C.σ u)
  have hθ : ‖θu‖ ≤ 1 := C.hasIntegralValues_theta u hu
  have hσ : ‖σu‖ ≤ 1 := C.hasIntegralValues_sigma u hu
  -- Both coefficients of the quadratic equation for the image in `ℂ_p` are integral.
  have h_linear : ‖ιₚ C.a₁ * θu * σu ^ 2‖ ≤ 1 := by
    grw [norm_mul, norm_mul, norm_pow, C.norm_a₁_le_one, hθ, hσ]
    norm_num
  have h_const : ‖σu ^ 6 + θu ^ 4 * σu ^ 2‖ ≤ 1 := by
    grw [IsUltrametricDist.norm_add_le_max, norm_mul, norm_pow, norm_pow, norm_pow, hθ, hσ]
    norm_num
  exact norm_le_one_of_sq_add_mul_eq h_linear h_const <| by
    simpa only [map_add, map_mul, map_pow] using
      congrArg ιₚ (C.torsionValue_translatedYThetaCube_sq_add u)

/-- For `d` a prime `≡ 7 (mod 8)` and a `p`-adic place `ιₚ`, take a triple `(a, b, c)` and the
monomial `θ^a (σ²)^b G^c` (`monomialSection`), a section of degree `a + 2b + 3c`. Here `σ` is the
sigma function of the lattice and `G = translatedYThetaCube` is the entire function equal to `y θ³`
off `t + Λ`. For every torsion point `u`, the torsion value of this monomial in degree `a + 2b + 3c`
at `u` has `ιₚ`-image of norm at most `1`. -/
lemma hasIntegralValues_monomialSection [PrimeSevenModEight d] (x : ℕ × ℕ × ℕ) :
    C.HasIntegralValues (p := p) (monomialDeg x) (C.monomialSection x) := by
  obtain ⟨a, b, c⟩ := x
  simpa only [monomialDeg, monomialSection, mul_one, add_assoc] using
    (C.hasIntegralValues_theta.pow a).mul <| ((C.hasIntegralValues_sigma.pow 2).pow b).mul
      (C.hasIntegralValues_translatedYThetaCube.pow c)

end New.CMLattice

end TorsionValues
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FormalGroup.IntegralParameter
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral series rings 𝔬[[T]], congruence parts of power series, a functional equation

Let `𝔬` (`New.valRingCp p`) be the valuation ring of `ℂ_[p]`, and let `𝔬[[X]]` be the range of the
inclusion `New.seriesToCp` into `ℂ_[p]⟦X⟧`. For a series `T = X + ⋯`, the file studies the ring
`𝔬[[T]]` of integral series in `T`. For the coordinate `y` of a CM curve, it shows that `𝔬[[y]]`
contains `x` and is stable under `d/dz`. It then treats the part of a series in the degrees of one
class mod `m`, and the integrality of the solutions of a functional equation `Y(π z) = π G(Y)`.

## Main definitions and results

* `New.IsSeriesGenerator A T`: the series `T = X + ⋯` generates `A`, that is, `A = 𝔬[[T]]`. Such a
  ring is closed under integral scalars. It is closed under `f ↦ f(a X)` when it contains `T(a X)`.
  Its elements whose constant term has norm `1` are invertible. Any series `f = X + ⋯` in `A`
  generates it too (`New.IsSeriesGenerator.of_mem`).
* `New.CMLattice.integralSeriesRing C`: the ring `𝔬[[y]]`. Here `y` (`New.CMLattice.translatedY`)
  and `x` (`New.CMLattice.translatedX`) are the coordinates of the CM curve `y² + a₁ x y = x³ + x`.
  `New.taylorVia ιₚ f` is the Taylor series of `f` at `0` with the p-adic place `ιₚ : ℂ →+* ℂ_[p]`
  applied to the coefficients.
* `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing`,
  `New.CMLattice.derivative_mem_integralSeriesRing`: `𝔬[[y]]` contains `x` and is stable under
  `d/dz`.
* `New.congruencePart_eq_sum`: for `m ≠ 0`, the part of a series in the degrees of one class mod `m`
  is a mean over the `m`-th roots of unity; `New.congruencePart_subst`: taking it commutes with the
  substitution of a series `T` with `T(0) = 0` that has only degrees `≡ 1` mod `m`.
* `New.exists_seriesToCp_eq_of_rescale_eq`: for `0 < |π| < 1`, `q > 1` and `E` integral of order at
  least two, a solution `Y = z + ⋯` of `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral, by induction
  on the degree (`New.mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow`), and `Y - Y ^ q ≡ z` modulo
  `π` (`New.C_dvd_sub_pow_sub_X_of_rescale_eq`).
* `New.dvd_coeff_sub_of_C_dvd_sub_pow_sub_X`: let `π` be a non-unit dividing `p` and `q > 1` a power
  of `p`. If `Y(0) = 0` and `Y - Y ^ q ≡ z` modulo `π`, then `Y ≡ ∑ z ^ q ^ j` modulo `π`.

Notions from other files:
* `New.CMLattice d`: a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`.
* `New.PrimeSevenModEight d`: the number `d` is a prime congruent to `7` modulo `8`.

## Relation to the literature

Known result: elementary facts on power series; the induction is that of the functional equation of
a Lubin–Tate group. Source: Lubin–Tate, Formal complex multiplication in local fields.

The statements on the CM curve use only that `a₁` is integral; `x ∈ 𝔬[[y]]` is Hensel's lemma for
the cubic.
-/

/-! ## Rings of integral series in a generating parameter -/

section IntegralParameter

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The linear coefficient of `f(T)` is the product of those of `f` and `T`, if `T(0) = 0`. -/
lemma coeff_one_subst {T : ℂ_[p]⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧} :
    coeff 1 (f.subst T) = f.coeff 1 * T.coeff 1 := by
  -- Only the power `T ^ 1` contributes to degree one, as `T` has no constant term.
  have h_pow (n : ℕ) (hn : n ≠ 1) : coeff 1 (T ^ n) = 0 := by
    rcases n with _ | _ | n <;> simp_all [coeff_one_pow]
  rw [coeff_subst' (.of_constantCoeff_zero' hT₀), finsum_eq_single _ 1, pow_one, smul_eq_mul]
  simp +contextual [h_pow]

/-- For integral series `F`, `G` and a series `T` with `F(0) = T(0) = 0`, the composite `G ∘ F`
formed over `𝔬` satisfies `(G ∘ F)(T) = G(F(T))`. -/
lemma subst_seriesToCp_subst {T : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) {F : (valRingCp p)⟦X⟧}
    (hF₀ : constantCoeff F = 0) (G : (valRingCp p)⟦X⟧) :
    subst T (seriesToCp (subst F G)) = subst (subst T (seriesToCp F)) (seriesToCp G) := by
  rw [map_subst (.of_constantCoeff_zero' hF₀), ← seriesToCp_eq_map, subst_comp_subst_apply
    (.of_constantCoeff_zero' (by simp [constantCoeff_seriesToCp, hF₀]))
    (.of_constantCoeff_zero' hT₀)]

namespace IsSeriesGenerator

variable {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}

/-! ### Properties of `𝔬[[T]]` -/

/-- Let `B = 𝔬[[T]]`, with `𝔬` the valuation ring of `ℂ_[p]`. The generator `T` has a
compositional inverse `Z`, and `f ∈ B` exactly when `f(Z)` has integral coefficients. -/
lemma exists_subst_inverse (hB : IsSeriesGenerator B T) :
    ∃ Z : ℂ_[p]⟦X⟧,
      constantCoeff Z = 0 ∧
      subst Z T = X ∧
      subst T Z = X ∧
      ∀ {f : ℂ_[p]⟦X⟧}, f ∈ B ↔ subst Z f ∈ seriesToCp.range := by
  -- `Z` is the compositional inverse of `T`, so `f = g(T)` if and only if `f(Z) = g`.
  have h_unit : IsUnit (coeff 1 T) := by simp [hB.coeff_one]
  let Z : ℂ_[p]⟦X⟧ := T.substInvOfIsUnit h_unit
  have hZT : subst Z T = X := subst_substInvOfIsUnit_right T hB.constantCoeff_eq_zero h_unit
  have hTZ : subst T Z = X := subst_substInvOfIsUnit_left T hB.constantCoeff_eq_zero h_unit
  have hT : HasSubst T := .of_constantCoeff_zero' hB.constantCoeff_eq_zero
  have hZ : HasSubst Z := .of_constantCoeff_zero' (by simp [Z])
  refine ⟨Z, by simp [Z], hZT, hTZ, fun {f} ↦
    (hB.mem_iff f).trans (exists_congr fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩)⟩
  · rw [hg, subst_comp_subst_apply hT hZ, hZT, X_subst]
  · rw [hg, subst_comp_subst_apply hZ hT, hTZ, X_subst]

lemma generator_mem (hB : IsSeriesGenerator B T) : T ∈ B := by
  exact (hB.mem_iff T).2
    ⟨X, by simp [seriesToCp_eq_map, subst_X (.of_constantCoeff_zero' hB.constantCoeff_eq_zero)]⟩

/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. If
`c` has norm at most one and `f ∈ B`, then `c • f ∈ B`. -/
lemma smul_mem (hB : IsSeriesGenerator B T) {c : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hc : ‖c‖ ≤ 1)
    (hf : f ∈ B) : c • f ∈ B := by
  -- After substituting the inverse `Z` of `T`, membership is a norm bound on each coefficient.
  obtain ⟨Z, hZ₀, -, -, h_mem⟩ := hB.exists_subst_inverse
  rw [h_mem, mem_range_seriesToCp] at hf ⊢
  intro n
  rw [subst_smul (.of_constantCoeff_zero' hZ₀), coeff_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf n)

lemma norm_coeff_one_le_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) :
    ‖f.coeff 1‖ ≤ 1 := by
  -- The linear coefficient of `f = g(T)` is that of the integral series `g`, as `T = X + ⋯`.
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  simpa [coeff_one_subst hB.constantCoeff_eq_zero, hB.coeff_one] using
    mem_range_seriesToCp.1 ⟨g, rfl⟩ 1

/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. Any
`f = X + ⋯` in `B` generates the same ring: `𝔬[[f]] = B`. -/
lemma of_mem (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) (hf₀ : f.constantCoeff = 0)
    (hf₁ : f.coeff 1 = 1) : IsSeriesGenerator B f := by
  -- Write `f = F(T)` with `F` integral. As `T = X + ⋯`, also `F = X + ⋯`, so `F` has a
  -- compositional inverse over `𝔬` and substituting `F` is onto: every `G(T)` is some `G'(f)`.
  have hT₀ : constantCoeff T = 0 := hB.constantCoeff_eq_zero
  obtain ⟨F, rfl⟩ := (hB.mem_iff f).1 hf
  have hF₀ : constantCoeff F = 0 := by simpa [hT₀, constantCoeff_seriesToCp] using hf₀
  have hF₁ : coeff 1 F = 1 := by
    simpa [coeff_one_subst hT₀, hB.coeff_one, coeff_seriesToCp] using hf₁
  have h_surj : (subst F : (valRingCp p)⟦X⟧ → (valRingCp p)⟦X⟧).Surjective := fun G ↦
    ⟨subst (F.substInvOfIsUnit (by simp [hF₁])) G, by
      rw [subst_comp_subst_apply (.of_constantCoeff_zero' (by simp)) (.of_constantCoeff_zero' hF₀),
        subst_substInvOfIsUnit_left F hF₀, X_subst]⟩
  refine ⟨hf₀, hf₁, fun S ↦ ?_⟩
  rw [hB.mem_iff, h_surj.exists]
  simp only [subst_seriesToCp_subst hT₀ hF₀]

/-- An element of `B = 𝔬[[T]]`, the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`,
whose constant term has norm `1` is invertible in `B`. -/
lemma exists_mul_eq_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B)
    (h_norm : ‖f.constantCoeff‖ = 1) : ∃ v ∈ B, f * v = 1 := by
  -- Write `f = g(T)`; the constant term of `g` is a unit of the valuation ring, so `g` is a unit.
  have hT₀ : constantCoeff T = 0 := hB.constantCoeff_eq_zero
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  have hg₀ : IsUnit (constantCoeff g) := by simpa [hT₀, constantCoeff_seriesToCp] using h_norm
  obtain ⟨v, hv : g * v = 1⟩ := (isUnit_iff_constantCoeff.2 hg₀).exists_right_inv
  refine ⟨subst T (seriesToCp v), (hB.mem_iff _).2 ⟨v, rfl⟩, ?_⟩
  simp [← coe_substAlgHom (.of_constantCoeff_zero' hT₀), ← map_mul, hv]

end IsSeriesGenerator

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-! ### The ring `𝔬[[y]]` of a CM curve -/

/-- The subring `𝔬[[y]]` of `ℂ_[p]⟦X⟧` of integral power series in the Taylor series of the
coordinate `y = C.translatedY`, with the `p`-adic place `ιₚ` applied to its coefficients. -/
noncomputable def integralSeriesRing : Subring ℂ_[p]⟦X⟧ :=
  ((substAlgHom (a := taylorVia ιₚ C.translatedY)
    (.of_constantCoeff_zero' (by simp))).toRingHom.comp (seriesToCp (p := p))).range

/-- The elements of `𝔬[[y]]` are the series `g(y)` with `g` integral. -/
lemma mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} : f ∈ C.integralSeriesRing ↔
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) := by
  simp [integralSeriesRing, eq_comm, coe_substAlgHom]

/-- The Taylor series of `y = C.translatedY` in `ℂ_[p]⟦X⟧` begins with `X` and generates
`𝔬[[y]]`. -/
lemma isSeriesGenerator_translatedY :
    IsSeriesGenerator C.integralSeriesRing (taylorVia ιₚ C.translatedY) where
  constantCoeff_eq_zero := by simp
  coeff_one := by simp
  mem_iff _ := C.mem_integralSeriesRing

variable [PrimeSevenModEight d]

omit [PadicPlace p] in
/-- For `a` in the valuation ring `𝔬` of `ℂ_[p]`, the cubic `Y³ + (1 - a X) Y - X²` over `𝔬[[X]]`
has a root without constant term, by Hensel's lemma. -/
lemma _root_.GRHReadable.New.exists_isRoot_cubic_constantCoeff_eq_zero (a : valRingCp p) :
    ∃ y : (valRingCp p)⟦X⟧,
      (⟨1, 0, 1 - .C a * X, -X * X⟩ : Cubic (valRingCp p)⟦X⟧).toPoly.IsRoot y ∧
      constantCoeff y = 0 := by
  set F : Cubic (valRingCp p)⟦X⟧ := ⟨1, 0, 1 - .C a * X, -X * X⟩ with hF
  have h_approx : F.toPoly.eval 0 ∈ Ideal.span {X} := by
    simp [hF, Cubic.toPoly, Ideal.mem_span_singleton]
  have h_simple : IsUnit (Ideal.Quotient.mk (Ideal.span {X}) (F.toPoly.derivative.eval 0)) := by
    simp [hF, Cubic.toPoly]
  obtain ⟨y, hy_root, hy_mem : y - 0 ∈ Ideal.span {X}⟩ :=
    HenselianRing.is_henselian F.toPoly Cubic.monic_of_a_eq_one' 0 h_approx h_simple
  exact ⟨y, hy_root, by simpa [Ideal.mem_span_singleton, X_dvd_iff] using hy_mem⟩

/-- For a `CMLattice` `C`, consisting of a lattice `Λ`, a point `t` of order two modulo `Λ` and `a₁`
with `a₁² = 12 ℘(t)`, let `x(z) = ℘(z + t) − ℘(t)` be `C.translatedX` and `y = C.translatedY` the
companion coordinate, with Taylor series `y = X + ⋯` and `y' = 1 + 3 x² - a₁ y`, so that `(x, y)`
lies on the CM curve `y² + a₁ x y = x³ + x`. Then the Taylor series of `x` at `z = 0`, with the
`p`-adic place `ιₚ` applied to its coefficients, lies in `C.integralSeriesRing`. That is, it is a
power series in the likewise expanded `y` with coefficients in the ring of integers `𝔬` of
`ℂ_[p]`. -/
lemma taylorVia_translatedX_mem_integralSeriesRing :
    taylorVia ιₚ C.translatedX ∈ C.integralSeriesRing := by
  -- The equation of the curve says that `x` is a root of `Y³ + (1 - a₁ y) Y - y²`. The cubic
  -- `Y³ + (1 - a₁ X) Y - X²` has a root `r` in `X 𝔬[[X]]`, and `r(y)` is the same root: over a
  -- local ring two roots that are congruent and simple modulo the maximal ideal agree.
  let a₁ : valRingCp p := ⟨ιₚ C.a₁, C.norm_a₁_le_one⟩
  let F : Cubic (valRingCp p)⟦X⟧ := ⟨1, 0, 1 - .C a₁ * X, -X * X⟩
  obtain ⟨r, hr_root : F.toPoly.IsRoot r, hr₀⟩ := exists_isRoot_cubic_constantCoeff_eq_zero a₁
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY with hy
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX with hx
  have hy₀ : constantCoeff y = 0 := by simp [hy]
  have hy_subst : HasSubst y := .of_constantCoeff_zero' hy₀
  let Φ : (valRingCp p)⟦X⟧ →+* ℂ_[p]⟦X⟧ := (substAlgHom hy_subst).toRingHom.comp seriesToCp
  have hΦ (g : (valRingCp p)⟦X⟧) : Φ g = subst y (seriesToCp g) := by simp [Φ, coe_substAlgHom]
  have hΦr₀ : constantCoeff (Φ r) = 0 := by simp [hΦ, hy₀, constantCoeff_seriesToCp, hr₀]
  have h_map : F.toPoly.map Φ =
      Polynomial.X ^ 3 + .C (1 - .C (ιₚ C.a₁) * y) * Polynomial.X - .C (y * y) := by
    have hΦ_C : Φ (.C a₁) = .C (ιₚ C.a₁) := by
      rw [hΦ, seriesToCp_eq_map, map_C, subst_C]
      rfl
    have hΦ_X : Φ X = y := by rw [hΦ, seriesToCp_eq_map, map_X, subst_X hy_subst]
    simp [F, Cubic.toPoly, hΦ_X, hΦ_C, sub_eq_add_neg]
  have hx_root : (F.toPoly.map Φ).eval x = 0 := by
    have h_curve : x ^ 3 + (1 - .C (ιₚ C.a₁) * y) * x - y * y = 0 := by
      linear_combination -C.taylorVia_curve_eq ιₚ
    simpa [h_map] using h_curve
  have h_congr : ¬IsUnit (Φ r - x) := by simp [isUnit_iff_constantCoeff, hΦr₀, hx, translatedX]
  have h_simple : IsUnit ((F.toPoly.map Φ).derivative.eval (Φ r)) := by
    simp [h_map, isUnit_iff_constantCoeff, hΦr₀, hy₀]
  have h_eq : Φ r = x :=
    IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hr_root.map hx_root h_congr h_simple
  exact C.mem_integralSeriesRing.2 ⟨r, by rw [← hΦ, h_eq]⟩

end CMLattice

end New

end IntegralParameter

/-! ## Congruence parts and integral solutions of a functional equation -/

section SeriesParts

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.GRHReadable.Finset _root_.Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {m r n : ℕ} {f T : ℂ_[p]⟦X⟧}

/-- The part of `f` in degrees `≡ r` mod `m`. -/
noncomputable def congruencePart (m r : ℕ) (f : ℂ_[p]⟦X⟧) : ℂ_[p]⟦X⟧ :=
  mk fun n ↦ if n ≡ r [MOD m] then f.coeff n else 0

lemma coeff_congruencePart (f : ℂ_[p]⟦X⟧) :
    coeff n (congruencePart m r f) = if n ≡ r [MOD m] then coeff n f else 0 := coeff_mk n _

lemma congruencePart_congruencePart (f : ℂ_[p]⟦X⟧) :
    congruencePart m r (congruencePart m r f) = congruencePart m r f := by
  ext n
  simp +contextual [coeff_congruencePart]

/-- If `ζ ^ m = 1`, then replacing `X` by `ζ X` multiplies the part of a series in degrees `≡ r`
mod `m` by `ζ ^ r`. -/
lemma rescale_congruencePart_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ m = 1) (r : ℕ) (f : ℂ_[p]⟦X⟧) :
    rescale ζ (congruencePart m r f) = ζ ^ r • congruencePart m r f := by
  ext n
  simp +contextual [coeff_congruencePart, coeff_rescale, pow_eq_pow_of_modEq (b := r) _ hζ]

/-- For `m ≠ 0` and a primitive `m`-th root of unity `ζ`, the part of `f` in degrees `≡ r` mod `m`
is the mean over `i < m` of the series `η ^ (-r) f(η z)` with `η = ζ ^ i`. -/
lemma congruencePart_eq_sum {m : ℕ} [NeZero m] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ m) (r : ℕ)
    (f : ℂ_[p]⟦X⟧) :
    congruencePart m r f = (m : ℂ_[p])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • rescale (ζ ^ i) f := by
  -- Compare the coefficients of `X ^ n`: the factor of `coeff n f` on the right is the average of
  -- the powers of the `m`-th root of unity `ξ = ζ⁻¹ ^ r * ζ ^ n`, which is `1` iff `n ≡ r [MOD m]`.
  ext n
  have hm : m ≠ 0 := NeZero.ne m
  set ξ : ℂ_[p] := ζ⁻¹ ^ r * ζ ^ n with hξ
  have h_one : ξ = 1 ↔ n ≡ r [MOD m] := by
    rw [hξ, inv_pow, inv_mul_eq_one₀ (pow_ne_zero r (hζ.ne_zero hm)), eq_comm,
      (hζ.isOfFinOrder hm).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
  have h_root : ξ ^ m = 1 := by simp [hξ, mul_pow, pow_right_comm _ _ m, hζ.pow_eq_one]
  have h_avg : (m : ℂ_[p])⁻¹ * ∑ i ∈ range m, ξ ^ i = if n ≡ r [MOD m] then 1 else 0 := by
    split_ifs with h_modEq
    · simp [h_one.2 h_modEq, hm]
    · simp [geom_sum_eq (mt h_one.1 h_modEq), h_root]
  calc coeff n (congruencePart m r f) = ((m : ℂ_[p])⁻¹ * ∑ i ∈ range m, ξ ^ i) * coeff n f := by
        simp [h_avg, coeff_congruencePart]
    _ = coeff n ((m : ℂ_[p])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • rescale (ζ ^ i) f) := by
        simp [hξ, mul_assoc, sum_mul, ← inv_pow, pow_right_comm, mul_pow]

end New

end SeriesParts
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IntegralSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The integrality principle in one variable

* `New.CMLattice.mem_span_monomialSection`: a section with integral torsion values is an integral
  combination of monomials; `New.CMLattice.exists_polynomial_of_even` treats even sections.
* `New.CMLattice.exists_taylorVia_eq_theta_pow_mul`: its Taylor series lies in `θ ^ m 𝒪[[y]]`.

Write the section as `θ ^ m (P₀(x) + y P₁(x))`, where `P₁ = 0` if the section is even, and
interpolate at the nodes `x(tᵢ)`, where `tᵢ = t / 2 ^ i` and `i ≥ 1`. The numbers `θ[tᵢ]`, `x'(tᵢ)`
and `x(tᵢ) - x(tⱼ)` for `i ≠ j` are units.

Notions from other files:

For a lattice `Λ = C.Λ` with a point `t = C.t` of order two modulo `Λ`:
* `θ` is the normalised twisted translate of the sigma function `σ` by `t`; it vanishes on `t + Λ`.
* `x = translatedX` is `℘(z + t) - ℘(t)` and `y = translatedY` is `(℘'(z + t) - a₁ x(z)) / 2`, where
  `a₁ = C.a₁` is a constant of `C` with `‖ιₚ a₁‖ ≤ 1`; off `t + Λ`,
  `x' ^ 2 = x (4 x ^ 2 + a₁ ^ 2 x + 4)`.
* `sections m` is the space of theta functions of degree `m`; the monomial of `(a, b, c)` is
  `θ ^ (a + 2 b + 3 c) x ^ b y ^ c` off `t + Λ`, with degree
  `monomialDeg (a, b, c) = a + 2 b + 3 c`, and `spanningExponents m` is the set of triples with
  `c ≤ 1` and `a + 2 b + 3 c = m`.
* The value `G[u]` is the value at `0` of the translate of `G` by `u`, twisted by the degree `m`
  (written `torsionValue m G u`); it is called a torsion value if `u` is a torsion point, and
  `HasIntegralValues` says that all torsion values have norm at most `1` in `ℂ_p`, under the ring
  homomorphism `ιₚ : ℂ →+* ℂ_[p]` fixed by the instance `PadicPlace p`.

## Relation to the literature

Known result: integral expansions of theta functions of CM elliptic curves, at ordinary primes
`p ≥ 5`. Here `p` is arbitrary, but `d` is a prime congruent to `7` modulo `8`. Source: Bannai and
Kobayashi, Algebraic theta functions and the p-adic interpolation of Eisenstein-Kronecker numbers,
Duke Math. J. 153 (2010), 229-295, after Norman and Mazur–Tate.

Known result: for a lattice with complex multiplication, the value of the Siegel function at a
torsion point is a unit if two different prime ideals divide the annihilator of the point. Only the
points `t / 2 ^ i` are treated, by doubling. Source: Ramachandra and Robert; Kubert and Lang,
*Modular Units*.
-/

open _root_.GRHReadable.PowerSeries _root_.PowerSeries

namespace New

/-- Lagrange interpolation: if the points `x i` are integral and any two have difference of norm
`1`, then a polynomial with integral values at all of them has integral coefficients. -/
lemma norm_coeff_le_one_of_norm_eval_le_one {p : ℕ} [Fact p.Prime] {x : ℕ → ℂ_[p]}
    (hx : ∀ i : ℕ, ‖x i‖ ≤ 1) (h_sub : ∀ i j : ℕ, i ≠ j → ‖x i - x j‖ = 1) {P : Polynomial ℂ_[p]}
    (hP : ∀ i : ℕ, ‖P.eval (x i)‖ ≤ 1) (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by
  -- `S` holds the polynomials with coefficients in `valRingCp p`, that is, of norm at most `1`.
  let S : Subring (Polynomial ℂ_[p]) := Polynomial.liftsRing (valRingCp p).subtype
  have hC {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) : Polynomial.C a ∈ S := ⟨.C ⟨a, ha⟩, Polynomial.map_C _⟩
  have hX : Polynomial.X ∈ S := ⟨Polynomial.X, Polynomial.map_X _⟩
  have h_inj : Function.Injective x := fun i j h ↦
    by_contra fun hij ↦ by simpa [h] using h_sub i j hij
  -- The denominators `x i - x j` in the interpolation formula are units.
  have h_mem : P ∈ S := by
    rw [Lagrange.eq_interpolate (s := Finset.range (P.natDegree + 1)) h_inj.injOn
      (P.degree_le_natDegree.trans_lt (mod_cast by simp))]
    simp only [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]
    refine sum_mem fun i _ ↦ mul_mem (hC (hP i)) (prod_mem fun j hj ↦ ?_)
    refine mul_mem (hC ?_) (sub_mem hX (hC (hx j)))
    rw [norm_inv, h_sub i j (Finset.ne_of_mem_erase hj).symm, inv_one]
  obtain ⟨Q, rfl⟩ := h_mem
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (Q.coeff n).property

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {f : ℂ → ℂ} {m : ℕ}

/-! ### Sections as polynomials in `x` and `y` -/

/-- The difference `y(z) - y(-z)` is the derivative of `x = translatedX`, where
`y = translatedY`. -/
lemma translatedY_sub_translatedY_neg (z : ℂ) :
    C.translatedY z - C.translatedY (-z) = deriv C.translatedX z := by
  rw [deriv_translatedX, translatedY, translatedY, translatedX_neg,
    show -z + C.t = -(z + C.t) + (⟨C.t + C.t, C.two_t_mem⟩ : C.Λ) by ring,
    PeriodPair.derivWeierstrassP_add_coe, PeriodPair.derivWeierstrassP_neg]
  ring

/-- A section of degree `m` is `θ ^ m (P₀(x) + y P₁(x))` off `t + Λ`, where `x = translatedX`,
`y = translatedY`, and `P₀`, `P₁` are polynomials whose terms `x ^ i`, `y x ^ i` have pole order
at most `m`. -/
lemma exists_eq_theta_pow_mul_eval (hf : f ∈ C.sections m) :
    ∃ P₀ P₁ : Polynomial ℂ, (∀ i : ℕ, P₀.coeff i ≠ 0 → 2 * i ≤ m) ∧
      (∀ i : ℕ, P₁.coeff i ≠ 0 → 2 * i + 3 ≤ m) ∧
      ∀ z : ℂ, z + C.t ∉ C.Λ → f z = C.θ z ^ m *
        (P₀.eval (C.translatedX z) + C.translatedY z * P₁.eval (C.translatedX z)) := by
  -- It suffices to treat zero, sums, and multiples of one monomial.
  refine Submodule.closure_induction ⟨0, 0, by simp⟩ ?_ ?_ (C.sections_le_span_monomialSection m hf)
  · rintro F G - - ⟨P₀, P₁, hP₀, hP₁, hF⟩ ⟨Q₀, Q₁, hQ₀, hQ₁, hG⟩
    refine ⟨P₀ + Q₀, P₁ + Q₁, by grind [Polynomial.coeff_add], by grind [Polynomial.coeff_add],
      fun z hz ↦ ?_⟩
    rw [Pi.add_apply, hF z hz, hG z hz, Polynomial.eval_add, Polynomial.eval_add]
    ring
  · rintro c _ ⟨⟨j, k, e⟩, h_mem, rfl⟩
    obtain ⟨he, rfl⟩ : e ≤ 1 ∧ monomialDeg (j, k, e) = m := mk_mem_spanningExponents.1 h_mem
    -- The monomial of `(j, k, e)` contributes `c x ^ k` to `P₀` if `e = 0`, and to `P₁` if `e = 1`.
    obtain rfl | rfl : e = 0 ∨ e = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 he
    · refine ⟨.monomial k c, 0, by grind [Polynomial.coeff_monomial], by simp, fun z hz ↦ ?_⟩
      simp [C.monomialSection_eq _ z hz, mul_left_comm]
    · refine ⟨0, .monomial k c, by simp, by grind [Polynomial.coeff_monomial], fun z hz ↦ ?_⟩
      simp [C.monomialSection_eq _ z hz, mul_comm, mul_assoc]

lemma exists_translatedX_eq (c : ℂ) : ∃ z : ℂ, z + C.t ∉ C.Λ ∧ C.translatedX z = c := by
  let a : ℂ := c + C.weierstrassP C.t
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b ^ 2 = 4 * a ^ 3 - C.g₂ * a - C.g₃ :=
    IsSepClosed.exists_pow_nat_eq _ 2
  obtain ⟨w, hw, hw_eq, -⟩ := C.exists_weierstrassP_eq_of_cubic a b hb
  exact ⟨w - C.t, by simpa using hw, by simp [translatedX, hw_eq, a]⟩

/-- A section that agrees off `t + Λ` with an entire function `g` equals `g`. -/
lemma eq_of_mem_sections_of_eq_off_translate (hf : f ∈ C.sections m) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = g z) : f = g :=
  funext (C.eq_of_eq_off_lattice C.t hf.left hg h_eq)

/-- If every exponent `i` of `P` has `2 i + 3 e ≤ m`, then `θ ^ m y ^ e P(x)` is the combination of
the monomials of degree `m` with the coefficients of `P`, off `t + Λ`. Here `x = translatedX`
and `y = translatedY`. -/
lemma theta_pow_mul_eval_eq_sum {P : Polynomial ℂ} {e : ℕ}
    (hP : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.θ z ^ m * (C.translatedY z ^ e * P.eval (C.translatedX z)) =
      ∑ i ∈ P.support, P.coeff i * C.monomialSection (m - 2 * i - 3 * e, i, e) z := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [C.monomialSection_eq _ z hz, monomialDeg_sub_sub (hP i (Polynomial.mem_support_iff.1 hi))]
  ring

/-- Let `e ≤ 1`, and let `P` have coefficients integral in `ℂ_p` and `2 i + 3 e ≤ m` for each of its
exponents `i`. Then `θ ^ m translatedY ^ e P(translatedX)` agrees off `t + Λ` with an entire
function that is an integral combination of the monomials of the triples `(a, b, c)` with `c ≤ 1`
and degree `a + 2 b + 3 c = m` (the set `spanningExponents m`). -/
lemma exists_mem_span_monomialSection_eq_theta_pow_mul_eval {P : Polynomial ℂ} {e : ℕ} (he : e ≤ 1)
    (h_deg : ∀ i : ℕ, P.coeff i ≠ 0 → 2 * i + 3 * e ≤ m) (h_int : ∀ i : ℕ, ‖ιₚ (P.coeff i)‖ ≤ 1) :
    ∃ g ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' spanningExponents m),
      Differentiable ℂ g ∧ ∀ z : ℂ, z + C.t ∉ C.Λ →
        g z = C.θ z ^ m * (C.translatedY z ^ e * P.eval (C.translatedX z)) := by
  refine ⟨∑ i ∈ P.support, P.coeff i • C.monomialSection (m - 2 * i - 3 * e, i, e),
    sum_mem fun i hi ↦ ?_, by fun_prop, fun z hz ↦ ?_⟩
  · exact Submodule.smul_mem _ (⟨P.coeff i, h_int i⟩ : (valRingCp p).comap ιₚ)
      (Submodule.subset_span (Set.mem_image_of_mem C.monomialSection (mk_mem_spanningExponents.2
        ⟨he, monomialDeg_sub_sub (h_deg i (Polynomial.mem_support_iff.1 hi))⟩)))
  · simp only [C.theta_pow_mul_eval_eq_sum h_deg hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Units at the points `t / 2 ^ i`

The lemmas of this part prove the case of the theorem on Siegel units (Ramachandra, Robert) that is
used. The proof follows the pair `w(u) = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` of elements of `ℂ_p`, that is
`squarePair u`, under doubling. -/

lemma torsionValue_theta_neg (u : ℂ) : C.torsionValue 1 C.θ (-u) = C.torsionValue 1 C.θ u := by
  rw [torsionValue_eq, torsionValue_eq, theta_neg, norm_neg]

variable {C} in
/-- Let `f` have integral torsion values in degree `m`, and let `u` be a torsion point where
`θ[u]` is a unit. If `f(u) = θ(u) ^ m c`, then `c` is integral. -/
lemma HasIntegralValues.norm_le_one_of_eq_theta_pow_mul (h_int : C.HasIntegralValues m f)
    {u c : ℂ} (hu : C.IsTorsion u) (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1)
    (h_eq : f u = C.θ u ^ m * c) : ‖ιₚ c‖ ≤ 1 := by
  simpa [C.torsionValue_eq_mul_theta_pow h_eq, hθ] using h_int u hu

/-- If `u + t` is not a period, the second coordinate of the pair
`squarePair u = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` is `ιₚ (x(u))` times the first, where
`x = translatedX`. -/
lemma squarePair_snd {u : ℂ} (hu : u + C.t ∉ C.Λ) :
    (C.squarePair u).2 = (C.squarePair u).1 * ιₚ (C.translatedX u) := by
  have h_sq : (C.σ ^ 2) u = C.θ u ^ (2 * 1) * C.translatedX u := by
    rw [Pi.pow_apply, C.sigma_sq_eq_translatedX_mul_theta_sq hu, mul_comm]
  simp only [squarePair, ← map_pow, ← map_mul]
  rw [← torsionValue_pow, C.torsionValue_eq_mul_theta_pow h_sq]

lemma two_pow_mul_two_t_mem (i : ℕ) : 2 ^ i * (C.t + C.t) ∈ C.Λ := by
  simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using nsmul_mem C.two_t_mem (2 ^ i)

variable [PrimeSevenModEight d]

/-- If numbers `a ∈ [0, 1]` and `b ≤ 1` satisfy `a ^ 2 b = 1`, then `a = 1`. -/
lemma eq_one_of_sq_mul_eq_one {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hb : b ≤ 1)
    (h_eq : a ^ 2 * b = 1) : a = 1 := by
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

omit [PrimeSevenModEight d] in
/-- A point `u` with `‖θ[u]‖ = 1` does not lie in `t + Λ = -t + Λ`, the zero set of `θ`. -/
lemma add_t_notMem_of_norm_eq_one {u : ℂ} (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) :
    u + C.t ∉ C.Λ :=
  fun h ↦ by simp [torsionValue_eq, C.theta_eq_zero_iff.2 h] at hθ

/-- At a torsion point `u` where `θ[u]` is a unit, `x(u) = translatedX u` is integral in `ℂ_p`. -/
lemma norm_translatedX_le_one {u : ℂ} (hu : C.IsTorsion u)
    (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) : ‖ιₚ (C.translatedX u)‖ ≤ 1 := by
  refine (C.hasIntegralValues_sigma.pow 2).norm_le_one_of_eq_theta_pow_mul hu hθ ?_
  rw [Pi.pow_apply, C.sigma_sq_eq_translatedX_mul_theta_sq (C.add_t_notMem_of_norm_eq_one hθ),
    mul_comm]

/-- At a torsion point `u` where `θ[u]` is a unit, `y(u) = translatedY u` is integral in `ℂ_p`. -/
lemma norm_translatedY_le_one {u : ℂ} (hu : C.IsTorsion u)
    (hθ : ‖ιₚ (C.torsionValue 1 C.θ u)‖ = 1) : ‖ιₚ (C.translatedY u)‖ ≤ 1 := by
  refine C.hasIntegralValues_translatedYThetaCube.norm_le_one_of_eq_theta_pow_mul hu hθ ?_
  rw [C.translatedYThetaCube_eq_translatedY_mul_theta_cube (C.add_t_notMem_of_norm_eq_one hθ),
    mul_comm]

/-! ### Interpolation and the integrality principle -/

/-- The polynomial `R` is an integral expansion of `f` in degree `m` in the monomials
`θ ^ (m - 2 i) σ ^ (2 i)`, which are `θ ^ m x ^ i` off `t + Λ`, where `x = translatedX`. -/
structure IsIntegralEvenExpansion (m : ℕ) (f : ℂ → ℂ) (R : Polynomial ℂ) : Prop where
  /-- The coefficients of `R` are integral in `ℂ_p`. -/
  norm_coeff_le_one : ∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1
  /-- The degree of `R` is at most `m / 2`. -/
  two_mul_natDegree_le : 2 * R.natDegree ≤ m
  /-- The function `f` is `∑ Rᵢ θ ^ (m - 2 i) σ ^ (2 i)`, the sum being over `i ≤ m / 2`. -/
  eq_sum : ∀ z : ℂ, f z = ∑ i ∈ Finset.range (m / 2 + 1),
    R.coeff i * C.monomialSection (m - 2 * i, i, 0) z
  /-- The Taylor series of `f` at `0`, with `ιₚ` applied to the coefficients, is `θ ^ m R(x)`. -/
  taylorVia_eq :
    taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)

/-- Let `f` be a combination, with coefficients integral in `ℂ_p`, of monomials of degree `m`.
Then `f` is analytic at `0` and its Taylor series lies in `θ ^ m 𝒪[[y]]`, where
`𝒪[[y]] = integralSeriesRing` is the ring of integral power series in the Taylor series of
`y = translatedY`. -/
lemma exists_taylorVia_eq_theta_pow_mul_of_mem_span {s : Set (ℕ × ℕ × ℕ)}
    (h_deg : ∀ x ∈ s, monomialDeg x = m)
    (hf : f ∈ Submodule.span ((valRingCp p).comap ιₚ) (C.monomialSection '' s)) :
    AnalyticAt ℂ f 0 ∧ ∃ u ∈ C.integralSeriesRing, taylorVia ιₚ f = taylorVia ιₚ C.θ ^ m * u := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    -- A monomial is `θ ^ m x ^ b y ^ c`, and `x = translatedX` and `y` lie in `𝒪[[y]]`.
    obtain ⟨⟨a, b, c⟩, h_mem, rfl⟩ := hg
    have h_coord : taylorVia ιₚ C.translatedX ^ b * taylorVia ιₚ C.translatedY ^ c ∈
        C.integralSeriesRing :=
      mul_mem (pow_mem C.taylorVia_translatedX_mem_integralSeriesRing b)
        (pow_mem C.isSeriesGenerator_translatedY.generator_mem c)
    refine ⟨by fun_prop, _, h_coord, ?_⟩
    simp [← h_deg _ h_mem, taylorVia, taylorAtZero_monomialSection_eq]
  | zero => exact ⟨analyticAt_const, 0, zero_mem _, by simp [Pi.zero_def]⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨hg₁, u₁, hu₁, h_eq₁⟩ := h₁
    obtain ⟨hg₂, u₂, hu₂, h_eq₂⟩ := h₂
    refine ⟨hg₁.add hg₂, u₁ + u₂, add_mem hu₁ hu₂, ?_⟩
    rw [mul_add, ← h_eq₁, ← h_eq₂, Pi.add_def, taylorVia, taylorAtZero_add hg₁ hg₂, map_add]
  | smul a g _ h =>
    obtain ⟨hg, u, hu, h_eq⟩ := h
    refine ⟨analyticAt_const.mul hg, ιₚ (a : ℂ) • u,
      C.isSeriesGenerator_translatedY.smul_mem a.property hu, ?_⟩
    rw [show a • g = fun z : ℂ ↦ (a : ℂ) * g z from rfl, mul_smul_comm, ← h_eq, taylorVia,
      taylorAtZero_mul analyticAt_const hg, taylorAtZero_const, map_mul, map_C, smul_eq_C_mul]

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.ChowlaSelberg
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarStable𝔸fÔ _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Odd class number, ζ_K = ζ·L(s, χ), theta functions with CM and Chowla–Selberg

Throughout, `K = ℚ(√-d)` (`New.QuadField d`) for a prime `d ≡ 7 mod 8` (`New.PrimeSevenModEight d`),
and `χ` is the Legendre symbol modulo `d`. For such `K` the class number is odd, and the Dedekind
zeta function factors as `ζ_K(s) = ζ(s) L(s, χ)`. The second part treats curves with complex
multiplication by `K`, given by CM lattices `C : New.CMLattice d`. For these curves the file proves
a complex multiplication law for the translates of the theta function when the lattice is `Ω₀ 𝓞_K`,
and the formula of Chowla and Selberg for the areas of the conjugate lattices.

## Main definitions and results

* `New.QuadField.classGroup_sq_bijective`: squaring permutes the class group, that is, the class
  number is odd.
* `New.QuadField.eulerProd_one_eq_zeta_mul`: `ζ_K(s) = ζ(s) L(s, χ)` for real `s > 1`, with `χ` the
  Legendre symbol modulo `d`.
* `New.CMLattice.IsComplexMultiplicationData`, `New.CMLattice.complex_multiplication_theta`: the
  action of `σ` on the translates of `θ` by torsion points is given by one finite adele of `K`, if
  the lattice is `Ω₀ 𝓞_K`.
* `New.CMLattice.sum_kronecker_terms`: Kronecker's limit formula summed over the class group.
* `New.CMLattice.chowla_selberg`: after scaling by the conjugates of one unit, all conjugate
  lattices have the area that this sum gives.

Notions from other files:
* `New.CMLattice`: A lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`; the discriminant of `Λ` is `a₁⁴ - 64`.
* `New.CMLattice.θ`: The twisted translate of the sigma function by `t`, normalised to `1` at `0`.
* `PeriodPair.area`: The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods
  ω₁, ω₂ of a period pair.
* `New.chowlaSelbergConst`: The real number `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant.

## Relation to the literature

Known result: The class number of an imaginary quadratic field of prime discriminant is odd. Here it
is stated as bijectivity of squaring on the class group, for primes congruent to 7 modulo 8. Source:
C. F. Gauss, Disquisitiones; D. Cox, Primes of the form x²+ny² (1989), §3 and §6.

Known result: The Dedekind zeta function of a quadratic field is the product of the Riemann zeta
function and the L-function of its character, and the sum of the zeta functions of its ideal
classes. Source: J. Neukirch, Algebraic Number Theory (1999), VII.5 and VII.10.

Known result: The formula of Lerch and of Chowla and Selberg for the geometric mean of
area · |disc|^(1/6) over the ideal classes (`New.CMLattice.sum_kronecker_terms`). Here the
discriminant is prime with 2 split, and the mean is left in terms of the logarithmic derivative of
the L-function at 1, with no Gamma values. The integrality of isogenies then gives one number, a
unit at every p-adic place, whose conjugates scale all conjugate lattices to this area. Source: A.
Selberg, S. Chowla, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110; B. Gross,
On the periods of abelian varieties, arXiv 2005.04194.

Known result: The main theorem of complex multiplication for elliptic curves, without the
reciprocity law. It is shown that the conjugate lattice is `Ω 𝔠² / N(𝔠)` and that one finite adele
describes the Galois action on the translates of the theta function by torsion points. The adele is
not identified with the Artin map and is not shown here to be a unit. Source: G. Shimura,
Introduction to the Arithmetic Theory of Automorphic Functions (1971), Thm 5.4; J. Milne, Complex
Multiplication (2020), 9.17.
-/

/-!
## The odd class number and the factorisation of ζ_K

* `New.QuadField.eq_d_of_span_eq_sq`: only `d` ramifies in `K`. Both the oddness of the class number
  and the factorisation of `ζ_K` use this.

Convention: `New.eulerProd a s` is the Euler product `∏ (1 - a v * q_v ^ (-s))⁻¹` over the primes of
`K`.
-/

section QuadraticZeta

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ClassGroup _root_.GRHReadable.Nat _root_.Nat _root_.Equiv _root_.Complex _root_.CharP _root_.DirichletCharacter

namespace New.QuadField

variable {d : ℕ} [PrimeSevenModEight d]

/-- Only the prime `d` ramifies in `K = ℚ(√-d)`: if the ideal of `𝓞_K` generated by a prime number
`p` is the square of an ideal, then `p = d`. -/
lemma eq_d_of_span_eq_sq {p : ℕ} (hp : Fact p.Prime) (C : Ideal (𝓞 (QuadField d)))
    (hC : span {(p : 𝓞 (QuadField d))} = C ^ 2) :
    p = d := by
  -- `C` divides the different `(sqrtNegDInt d)`, whose square is `(d)`; norms give `p ^ 2 ∣ d ^ 2`.
  have h_dvd : C ∣ differentIdeal ℤ (𝓞 (QuadField d)) :=
    dvd_differentIdeal_of_mem_sq (hC.le (subset_span rfl))
  have h_pow : p ^ Module.finrank ℤ (𝓞 (QuadField d)) ∣
      d ^ Module.finrank ℤ (𝓞 (QuadField d)) := by
    simpa [← hC, different_eq_span_and_adjoin_betaK, Algebra.norm_natCast, span_singleton_pow,
      sqrtNegDInt_sq] using map_dvd absNorm (pow_dvd_pow_of_dvd h_dvd 2)
  exact (prime_dvd_prime_iff_eq hp.out Fact.out).1 <|
    (Nat.pow_dvd_pow_iff Module.finrank_pos.ne').1 h_pow

/-- The class number of `K = ℚ(√-d)` is odd for a prime `d ≡ 7 mod 8`: squaring permutes the class
group.

This is Gauss's genus theory in this case, but proved directly, without that theory, from
`eq_d_of_span_eq_sq` (only `d` ramifies). -/
lemma classGroup_sq_bijective :
    Function.Bijective fun c : ClassGroup (𝓞 (QuadField d)) ↦ c ^ 2 := by
  -- Let `I ^ 2 = (α)`, `n = N I` and `J = (star α + n) * I`. Then `J ^ 2 = (N J)`. Write
  -- `N J = s ^ 2 * r` with `r` squarefree: `(r)` is a square, so only the ramified prime `d` can
  -- divide `r`. Hence `J`, and with it `I`, is principal.
  suffices h_kernel : ∀ c : ClassGroup (𝓞 (QuadField d)), c ^ 2 = 1 → c = 1 from
    ((injective_iff_map_eq_one
      (powMonoidHom (α := ClassGroup (𝓞 (QuadField d))) 2)).2 h_kernel).bijective_of_finite
  refine mk0_surjective.forall.2 ?_
  rintro ⟨I, hI⟩ h_sq
  obtain ⟨α, hα : I ^ 2 = span {α}⟩ := (mk0_eq_one_iff _).1 ((map_pow mk0 _ 2).trans h_sq)
  have hn : I.absNorm ≠ 0 := absNorm_ne_zero_of_nonZeroDivisors ⟨I, hI⟩
  -- Choose the sign of `α` so that `J ≠ 0`: `star α + n = 0 = -star α + n` would give `n = 0`.
  wlog h_ne : star α + I.absNorm ≠ 0 generalizing α with H
  · exact H (-α) (by simp [hα]) (by grind [star_neg, Nat.cast_eq_zero])
  set J : Ideal (𝓞 (QuadField d)) := span {star α + I.absNorm} * I with hJ_def
  have hJ_ne : J.absNorm ≠ 0 := by simp [hJ_def, h_ne, hn]
  obtain ⟨r, s, -, hs_pos : 0 < s, h_norm : s ^ 2 * r = J.absNorm, hr⟩ :=
    sq_mul_squarefree_of_pos hJ_ne.bot_lt
  have hs : s ≠ 0 := hs_pos.ne'
  have hJ : J ^ 2 = span {(s : 𝓞 (QuadField d))} ^ 2 * span {(r : 𝓞 (QuadField d))} := by
    have hα_norm : I.absNorm ^ 2 = α * star α := by simp [← absNorm_span_eq_mul_star, ← hα]
    have hJ_norm : s ^ 2 * r = (star α + I.absNorm) * (α + I.absNorm) * I.absNorm := by
      rw_mod_cast [h_norm]
      simp [hJ_def, absNorm_span_eq_mul_star, -absNorm_span_singleton]
    have hJ_gen : (star α + I.absNorm) ^ 2 * α = s ^ 2 * r := by
      linear_combination -(star α + I.absNorm) * hα_norm - hJ_norm
    simp [hJ_def, hα, span_mul_span, hJ_gen, mul_pow, span_singleton_pow]
  obtain ⟨B, hB⟩ : span {(s : 𝓞 (QuadField d))} ∣ J :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, hJ⟩
  -- `(r) = B ^ 2`; a prime factor `p` of `r` is prime to `r / p`, so `(p)` is a square and `p = d`.
  have h_prime {p : ℕ} (hp : p.Prime) : p ∣ r → p = d := by
    rintro ⟨k, rfl⟩
    rw [hB, mul_pow, Nat.cast_mul, ← span_singleton_mul_span_singleton] at hJ
    have h_mul : span {(p : 𝓞 (QuadField d))} * span {(k : 𝓞 (QuadField d))} = B ^ 2 :=
      (mul_left_cancel₀ (pow_ne_zero 2 (by simpa using hs)) hJ).symm
    obtain ⟨C, hC⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime
      ((isCoprime_span_singleton_iff _ _).2 (coprime_of_squarefree_mul hr).cast) h_mul
    exact eq_d_of_span_eq_sq ⟨hp⟩ C hC
  -- So `r` is a power `d ^ m`, and `(r)` is a square: take square roots in `hJ`.
  set m : ℕ := r.primeFactorsList.length
  have hr_span : span {(r : 𝓞 (QuadField d))} = span {sqrtNegDInt d ^ m} ^ 2 := by
    rw [eq_prime_pow_of_unique_prime_dvd hr.ne_zero h_prime, span_singleton_pow, ← pow_mul']
    simp [m, pow_mul, sqrtNegDInt_sq, ← span_singleton_pow]
  have hJ_span : J = span {s * sqrtNegDInt d ^ m} := by
    rwa [hr_span, ← mul_pow, pow_left_inj two_ne_zero, span_singleton_mul_span_singleton] at hJ
  -- The generator of `J` is a multiple `(star α + n) * w`; cancel to get `I = (w)`.
  obtain ⟨w, hw : s * sqrtNegDInt d ^ m = (star α + I.absNorm) * w⟩ :=
    span_singleton_le_span_singleton.1 (hJ_span.ge.trans mul_le_left)
  refine (mk0_eq_one_iff _).2 ⟨w, ?_⟩
  show I = span {w}
  simpa [hJ_def, hw, ← span_singleton_mul_span_singleton, h_ne] using hJ_span

open scoped _root_.Classical in
/-- Let `w` and `J` be the primes of `K` above the prime number `p`, either equal and of norm
`p ^ 2` or both of norm `p` with product `(p)`. Then the Euler factors of `ζ` and `L(s, χ)` at `p`,
with `chiK d` the Legendre symbol `χ` modulo `d` and `v.q` the norm of `v`, multiply to the product
of the Euler factors over `{w, J}`. -/
lemma eulerFactor_mul_eq_prod_inv {p : ℕ} [hp : Fact p.Prime] {w J : FinPlace (QuadField d)}
    (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal)
    (h_split : w = J ∧ w.q = p ^ 2 ∨
      w.q = p ∧ J.q = p ∧ span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal) (s : ℝ) :
    (1 - (p : ℂ) ^ (-s : ℂ))⁻¹ * (1 - chiK d p * (p : ℂ) ^ (-s : ℂ))⁻¹ =
      (∏ v ∈ {w, J}, (1 - (v.q : ℂ) ^ (-s : ℂ)))⁻¹ := by
  have hq : w.q = p ↔ chiK d p ≠ -1 := q_eq_iff_chiK_ne_neg_one w hw
  obtain ⟨rfl, h_norm⟩ | ⟨hwq, hJq, h_span⟩ := h_split
  · -- Inert: one prime of norm `p ^ 2`, and the symbol is `-1`.
    have h_chi : chiK d p = -1 := by grind [hp.out.one_lt, lt_self_pow₀]
    simp [h_chi, h_norm, sq, Complex.natCast_mul_natCast_cpow, ← mul_inv, ← mul_self_sub_mul_self]
  obtain ⟨rfl, h_chi : chiK p p = 0⟩ | ⟨hp_ne, h_chi⟩ := chiK_cases d p
  · -- Ramified: `w * J` is a square, so `w = J`, as coprime factors of a square are squares.
    have h_sq : w.asIdeal * J.asIdeal = span {sqrtNegDInt p} ^ 2 := by
      simp [← h_span, span_singleton_pow, sqrtNegDInt_sq]
    have hwJ : w = J := by
      by_contra hwJ_ne
      obtain ⟨C, hC⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime (w.isCoprime_of_ne J hwJ_ne) h_sq
      exact w.prime.not_isSquare (isSquare_iff_exists_sq _ |>.2 ⟨C, hC⟩)
    rw [h_chi]
    simp [← hwJ, hwq]
  · -- Split: `w ≠ J` since only `d` ramifies, and the symbol is `1`.
    have hwJ_ne : w ≠ J := by grind [eq_d_of_span_eq_sq hp w.asIdeal, sq]
    simp [h_chi.resolve_right (hq.1 hwq), hwJ_ne, hwq, hJq]

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- The Euler product over the primes of `K = ℚ(√-d)` with all coefficients `1`, that is, the
Dedekind zeta function of `K`, is `ζ(s) L(s, χ)` for real `s > 1`. Here `quadTwist (N := 1) 1 d` is
the trivial character modulo `1` twisted by the Legendre symbol, that is, the character
`χ = (· / d)` modulo `1 * d`, and `entireL` is its L-function, continued to an entire function. -/
lemma eulerProd_one_eq_zeta_mul {s : ℝ} (hs : 1 < s) :
    eulerProd (K := QuadField d) 1 s = riemannZeta s * entireL (quadTwist (N := 1) 1 d) s := by
  classical
  -- Group the primes of `K` by the rational prime `p` below them and compare Euler factors.
  have hs_re : 1 < (s : ℂ).re := by simpa
  rw [entireL, ite_eq_right (quadTwist_ne_one 1 d (by grind [PrimeSevenModEight]) (by simp)),
    (quadTwist (N := 1) 1 d).LFunction_eq_LSeries hs_re]
  let below (v : FinPlace (QuadField d)) : Subtype Nat.Prime :=
    ⟨ringChar (ResField v), CharP.prime_ringChar (ResField v)⟩
  -- `h_left`: the product over the primes of `K`, indexed by `p` and a prime above it; `h_right`:
  -- the product over `p` of the Euler factors of `ζ` and `L(s, χ)`.
  have h_left : HasProd (fun x : Σ p, {v // below v = p} ↦
      (1 - (1 : FinPlace (QuadField d) → ℂ) x.2 * ((x.2 : FinPlace (QuadField d)).q : ℂ) ^
        (-s : ℂ))⁻¹) (eulerProd 1 s) :=
    (Equiv.sigmaFiberEquiv below).hasProd_iff.2 (hasProd_eulerProd (a := 1) (by simp) hs)
  have h_right : HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s : ℂ))⁻¹ *
      (1 - quadTwist (N := 1) 1 d p * (p : ℂ) ^ (-s : ℂ))⁻¹)
      (riemannZeta s * LSeries (fun n : ℕ ↦ quadTwist (N := 1) 1 d n) s) :=
    (riemannZeta_eulerProduct_hasProd hs_re).mul
      ((quadTwist (N := 1) 1 d).LSeries_eulerProduct_hasProd hs_re)
  refine (h_left.sigma fun ⟨p, hp⟩ ↦ ?_).unique h_right
  have : Fact p.Prime := Fact.mk hp
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem (QuadField d) p
  -- The primes above `p` are `w` and `J` (`h_above`); either `w = J` has norm `p ^ 2`, or both have
  -- norm `p` and `(p) = w * J` (`h_split`).
  obtain ⟨J, h_above, h_split⟩ := prime_inert_or_eq_mul w hw
  have h_factor : (1 - (p : ℂ) ^ (-s : ℂ))⁻¹ * (1 - chiK d p * (p : ℂ) ^ (-s : ℂ))⁻¹ =
      (∏ v ∈ {w, J}, (1 - (v.q : ℂ) ^ (-s : ℂ)))⁻¹ :=
    eulerFactor_mul_eq_prod_inv hw h_split s
  have h_char : quadTwist (N := 1) 1 d p = chiK d p := by
    simpa [Subsingleton.elim (p : ZMod 1) 1, chiK_eq_legendreSym] using
      quadTwist_apply (N := 1) 1 d p
  have h_fibre (v : FinPlace (QuadField d)) : below v = ⟨p, hp⟩ ↔ v ∈ ({w, J} : Finset _) := by
    simp [below, ringChar.eq_iff, charP_iff_prime_eq_zero hp, ← algebraMap_ResField_eq_zero,
      ← h_above]
  -- The fibre over `p` is `{w, J}`.
  have h_fibre_prod : HasProd
      (fun v : {v // below v = ⟨p, hp⟩} ↦ ((1 : ℂ) - v.1.q ^ (-s : ℂ))⁻¹)
      (∏ v ∈ {w, J}, ((1 : ℂ) - v.q ^ (-s : ℂ))⁻¹) :=
    (Equiv.subtypeEquivRight h_fibre).hasProd_iff.2 (Finset.hasProd {w, J} _)
  simpa [h_char, h_factor] using h_fibre_prod

end New.QuadField

end QuadraticZeta

/-!
## Complex multiplication for theta functions and the Chowla–Selberg formula

A CM lattice `C : New.CMLattice d` is a lattice `Λ ⊂ ℂ` stable under `𝓞_K`, with a point of order
two and a number `a₁`. For `σ` an automorphism of `ℂ` over `K`, `New.CMLattice.galConjugate C σ` is
a CM lattice with the number `σ a₁`. `New.taylorVia σ f` is the Taylor series at `0` of `f` with `σ`
applied to its coefficients, and `C.twistedTranslate 1 y f` is
`z ↦ exp(-π (z ȳ + |y|²/2) / A) f(z + y)`, with `A` the area of `Λ`.
-/

namespace New

open _root_.Complex _root_.NumberField _root_.Real _root_.FractionalIdeal _root_.GRHReadable.Finset _root_.Finset _root_.Prod _root_.GRHReadable.New.QuadField _root_.ClassGroup _root_.IsAlgClosed _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {d : ℕ} [PrimeSevenModEight d]

/-- The lattice of a CM lattice `D` is `w 𝔠²` for a nonzero number `w` and a nonzero integral ideal
`𝔠` of `K = ℚ(√-d)`, because every ideal class of `K` is a square. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal_sq (D : CMLattice d) :
    ∃ (w : ℂˣ) (𝔠 : nonZeroDivisors (Ideal (𝓞 (QuadField d)))),
      D.latticeModule = scaledIdeal d (w, FractionalIdeal.mk0 (QuadField d) 𝔠 ^ 2) := by
  -- The lattice is `v 𝔞`; take `𝔠` with `𝔠²` in the class of `𝔞`, so that `u 𝔠² / 𝔞` fixes `v 𝔞`.
  obtain ⟨⟨v, 𝔞⟩, hD⟩ := D.exists_latticeModule_eq_scaledIdeal
  obtain ⟨𝔠, h𝔠 : ClassGroup.mk0 𝔠 ^ 2 = .mk _ 𝔞⟩ :=
    classGroup_sq_bijective.surjective.comp mk0_surjective (.mk _ 𝔞)
  have h_class : ClassGroup.mk (QuadField d) (FractionalIdeal.mk0 (QuadField d) 𝔠 ^ 2 / 𝔞) = 1 := by
    rw [map_div, map_pow, ClassGroup.mk_mk0, h𝔠, div_self']
  obtain ⟨u, hu⟩ := exists_eq_scaledIdeal_mul_of_mk_eq_one h_class (scaledIdeal d (v, 𝔞))
  refine ⟨u * v, 𝔠, ?_⟩
  rw [hD, hu, ← map_mul, Prod.mk_mul_mk, div_mul_cancel]

/-- Let `d` be a prime congruent to 7 mod 8 and `K = ℚ(√-d)`. Let the lattice of the CM lattice `C`
be `Ω₀ 𝓞_K`, let `σ` be an automorphism of `ℂ` over `K`, and let the lattice of the conjugate curve
`C.galConjugate σ` contain `Ω e` and lie in `Ω e⁻¹ 𝓞_K`, with `e ≠ 0` natural. There is a finite
adele `β` of `K` such that, for each `x ∈ K` and each `x' ∈ K` close enough to `β x` in the finite
adeles, applying `σ` to the coefficients of the Taylor series at 0 of the degree-1 twisted translate
`z ↦ exp(−π(z·ȳ + |y|²/2)/A)·θ(z + y)` of `C.θ` by `y = x Ω₀` (with `A` the area of the lattice)
gives the Taylor series at 0 of the degree-1 twisted translate of the conjugate curve's `θ` by
`x' Ω`. -/
lemma CMLattice.exists_finAdele_taylorVia_twistedTranslate_theta (C : CMLattice d)
    (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ} (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) {Ω : ℂ}
    {e : ℕ} (he : e ≠ 0) (hΩ : Ω * e ∈ (C.galConjugate σ).Λ)
    (h_le : ∀ v ∈ (C.galConjugate σ).Λ,
      ∃ a : 𝓞 (QuadField d), Ω * ((a : QuadField d) / e : QuadField d) = v) :
    ∃ β : 𝔸f (QuadField d), ∀ x : QuadField d,
      ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
        ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
          taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
            taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ) := by
  -- For finite `S ⊂ K` there is a period `Ω * b S` of the conjugate curve such that `σ` takes the
  -- translate by `x Ω₀` to that by `x Ω b S` for `x ∈ S`. The numbers `b S` lie in the compact set
  -- `e⁻¹ Ô` and cluster at some `β`. For `x ∈ K` and `x'` near `β x`, take `S ∋ x` with `b S * x`
  -- as near to `β x`.
  set D : CMLattice d := C.galConjugate σ
  let ι := algebraMap (QuadField d) (𝔸f (QuadField d))
  have h_period (S : Finset (QuadField d)) :
      ∃ b : QuadField d, ι b ∈ (fun z ↦ (e : QuadField d)⁻¹ • z) '' Ô (QuadField d) ∧
        Ω * b ∈ D.Λ ∧ ∀ x ∈ S, taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
          taylorAtZero (D.twistedTranslate 1 (x * (Ω * b)) D.θ) := by
    obtain ⟨v, hv, h_translate⟩ := C.exists_taylorVia_twistedTranslate_theta D σ
      (C.galConjugate_a₁ σ) Ω₀ (by simp [h₀, mem_scaledIdeal, quadInt]) S
    obtain ⟨a, rfl⟩ := h_le v hv
    exact ⟨a / e, ⟨ι a, coe_mem_Ô a, by simp [ι, Algebra.smul_def, div_eq_inv_mul]⟩, hv,
      h_translate⟩
  choose b hb_compact hb_period hb using h_period
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (fun z ↦ (e : QuadField d)⁻¹ • z) '' Ô (QuadField d),
      MapClusterPt β .atTop (ι ∘ b) :=
    (isCompact_Ô.smul _).exists_mapClusterPt_of_frequently (.of_forall hb_compact)
  refine ⟨β, fun x ↦ ?_⟩
  -- Some `m ≠ 0` makes `m x` integral; take `U` so small that its points in `K` are congruent
  -- modulo `2 m e`.
  obtain ⟨m, hm_ne, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : QuadField d) * x) := by
    simpa [← algebraMap_mem_Ô] using exists_forall_mul_mem_Ô ![ι x]
  obtain ⟨U, hU, hU_int⟩ := exists_mem_nhds_isIntegral_sub_div (β * ι x)
    (show 2 * m * e ≠ 0 by positivity)
  refine ⟨U, hU, fun x' hx' ↦ ?_⟩
  have h_freq : ∃ᶠ S in .atTop, ι (b S) * ι x ∈ U :=
    hβ.frequently ((continuous_mul_const (ι x)).continuousAt.preimage_mem_nhds hU)
  obtain ⟨S, hS, hS_near⟩ := h_freq.forall_exists_of_atTop {x}
  have h_point : ((b S * x : QuadField d) : ℂ) * Ω = x * (Ω * b S) := by
    simp [mul_comm, mul_left_comm]
  have h_mem : ((m * x : QuadField d) : ℂ) * (Ω * b S) ∈ D.Λ :=
    D.mul_mem_of_quadInt ⟨⟨m * x, hm⟩, rfl⟩ (hb_period S)
  have h_torsion : (m : ℂ) * ((b S * x : QuadField d) * Ω) ∈ D.Λ := by
    rw [h_point]
    simpa [mul_assoc] using h_mem
  rw [D.twistedTranslate_theta_eq_of_isIntegral he hm_ne hΩ h_torsion
    (hU_int x' (b S * x) hx' (by rwa [map_mul])), h_point]
  exact hb S x (hS (mem_singleton_self x))

/-- The data of complex multiplication for the theta function of `C`, relative to a number `Ω₀` and
an automorphism `σ` of `ℂ` over `K`. The number `Ω` and the integral ideal `𝔠` describe the lattice
of the conjugate curve `C.galConjugate σ`, and the finite adele `β` of `K` describes the action of
`σ` on the translates of `θ` by the points `x Ω₀` with `x ∈ K`. -/
structure CMLattice.IsComplexMultiplicationData (C : CMLattice d) (σ : Gal(ℂ/QuadField d))
    (Ω₀ Ω : ℂˣ) (𝔠 : Ideal (𝓞 (QuadField d))) (β : 𝔸f (QuadField d)) : Prop where
  /-- The ideal `𝔠` is nonzero. -/
  ideal_ne_bot : 𝔠 ≠ ⊥
  /-- The lattice of the conjugate curve is `Ω 𝔠² / N(𝔠)`, which is `Ω` times the quotient of `𝔠`
  by its conjugate. -/
  mem_lattice_iff (z : ℂ) : z ∈ (C.galConjugate σ).Λ ↔
    ∃ a ∈ 𝔠 ^ 2, Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = z
  /-- The lattice of the conjugate curve has the area `|Ω|² √d / 2`. -/
  area_eq : (C.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √d / 2
  /-- A positive integral multiple of `Ω` is a period of the conjugate curve. -/
  exists_mul_mem_latticeModule : ∃ e : ℕ+, Ω.val * e ∈ (C.galConjugate σ).latticeModule
  /-- For `x' ∈ K` close enough to `β x` in the finite adeles, `σ` takes the Taylor series of the
  translate of `θ` by `x Ω₀` to that of the translate by `x' Ω` of the theta function of the
  conjugate curve. -/
  taylorVia_twistedTranslate_theta (x : QuadField d) :
    ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
      ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
        taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
          taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ)

/-- Complex multiplication for theta functions, for `d` a prime `≡ 7 (mod 8)` and `K = ℚ(√-d)`. Let
the lattice of `C` be `Ω₀ 𝓞_K` and let `σ` be an automorphism of `ℂ` over `K`. There are a number
`Ω`, a nonzero integral ideal `𝔠` and a finite adele `β` of `K` such that
`C.IsComplexMultiplicationData σ Ω₀ Ω 𝔠 β` holds. This means that the lattice of the conjugate curve
`C.galConjugate σ` is `Ω 𝔠² / N(𝔠)`, has the area `|Ω|² √d / 2` and contains a multiple `Ω e`; and
that for each `x ∈ K` and each `x' ∈ K` close enough to `β x` in the finite adeles, `σ` takes the
Taylor series of the translate of `θ` by `x Ω₀` to that of the translate by `x' Ω` of the theta
function of the conjugate curve. A case of the main theorem of complex multiplication (Shimura,
Introduction to the arithmetic theory of automorphic functions, 1971, Theorem 5.4), without the
reciprocity law. -/
lemma CMLattice.complex_multiplication_theta (C : CMLattice d) (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) :
    ∃ (Ω : ℂˣ) (𝔠 : Ideal (𝓞 (QuadField d))) (β : 𝔸f (QuadField d)),
      C.IsComplexMultiplicationData σ Ω₀ Ω 𝔠 β := by
  -- The lattice of the conjugate curve `D` is `w 𝔠²`; with `n = N(𝔠)` take `Ω = w n` and `e = n`.
  let D : CMLattice d := C.galConjugate σ
  obtain ⟨w, ⟨𝔠, h𝔠⟩, hw : D.latticeModule =
      scaledIdeal d (w, FractionalIdeal.mk0 (QuadField d) ⟨𝔠, h𝔠⟩ ^ 2)⟩ :=
    D.exists_latticeModule_eq_scaledIdeal_sq
  have hn : 𝔠.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨𝔠, h𝔠⟩
  let Ω : ℂˣ := w * Units.mk0 (𝔠.absNorm : ℂ) (mod_cast hn)
  have h_lattice (z : ℂ) :
      z ∈ D.Λ ↔ ∃ a ∈ 𝔠 ^ 2, Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = z := by
    have h_mem : z ∈ D.Λ ↔ ∃ a ∈ 𝔠 ^ 2, (w : ℂ) * (a : QuadField d) = z := by
      change z ∈ D.latticeModule ↔ _
      simp [hw, mem_scaledIdeal, ← coeIdeal_pow]
    simpa [Ω, mul_assoc, mul_div_cancel₀, hn] using h_mem
  have h_multiple : Ω.val * 𝔠.absNorm ∈ D.Λ :=
    (h_lattice _).2 ⟨_, Ideal.pow_mem_pow 𝔠.absNorm_mem 2, by simp [sq, hn]⟩
  have h_le (v : ℂ) (hv : v ∈ D.Λ) :
      ∃ a : 𝓞 (QuadField d), Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = v :=
    ((h_lattice v).1 hv).imp fun a ↦ And.right
  obtain ⟨β, hβ⟩ := C.exists_finAdele_taylorVia_twistedTranslate_theta σ h₀ hn h_multiple h_le
  -- The area of `w 𝔠²` is `|w|² N(𝔠)² √d / 2`.
  have h_area : D.area = ‖Ω.val‖ ^ 2 * √d / 2 := by
    simp [area_eq_of_eq_scaledIdeal hw, Ω, field, coeIdeal_absNorm]
  exact ⟨Ω, 𝔠, β,
    { ideal_ne_bot := nonZeroDivisors.ne_zero h𝔠
      mem_lattice_iff := h_lattice
      area_eq := h_area
      exists_mul_mem_latticeModule := ⟨⟨𝔠.absNorm, Nat.pos_of_ne_zero hn⟩, h_multiple⟩
      taylorVia_twistedTranslate_theta := hβ }⟩

/-- Grouping the ideals of a number field by their classes, as for its Dedekind zeta function. Let
the fractional ideals `𝔟 c` represent each ideal class once, let `f 0 = 0`, let `S c` be the sum of
`f (|N y| / N (𝔟 c))` over `y ∈ 𝔟 c`. Then `∑ c, S c` is the sum of `#𝓞ˣ · f (N I)` over the
integral ideals `I`, as the maps `y ↦ (y) / 𝔟 c` together cover each nonzero one `#𝓞ˣ` times.
Here `Nat.card` gives `#𝓞ˣ = 0` if there are infinitely many units. -/
lemma hasSum_ideal_classes {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    {𝔟 : ι → (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ} (f : ℚ → ℝ)
    (h_classes : ∀ C : ClassGroup (𝓞 K), ∃! c : ι, ClassGroup.mk K (𝔟 c) = C)
    (hf_zero : f 0 = 0) {S : ι → ℝ}
    (hS : ∀ c : ι,
      HasSum (fun y : (𝔟 c).val.val ↦ f (|Algebra.norm ℚ y.val| / absNorm (𝔟 c).val)) (S c)) :
    HasSum (fun I : Ideal (𝓞 K) ↦ Nat.card (𝓞 K)ˣ * f I.absNorm) (∑ c : ι, S c) := by
  -- For `y ∈ 𝔟 c` let `Φ c y` be the integral ideal `(y) / 𝔟 c`. Group each sum by the fibres of
  -- `Φ c`: a nonzero `I` is hit for one class `c` only, and there by one orbit of the units.
  have h_quot (c : ι) (y : (𝔟 c).val.val) : ∃ J : Ideal (𝓞 K), ∀ {I : Ideal (𝓞 K)},
      J = I ↔ (I : FractionalIdeal _ K) * (𝔟 c).val = spanSingleton _ y.val := by
    obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.1
      (div_le_one_of_le₀ (spanSingleton_le_iff_mem.2 y.property) bot_le)
    refine ⟨J, fun {I} ↦ ?_⟩
    rw [← coeIdeal_inj (K := K), hJ, div_eq_iff (by simp), eq_comm]
  choose Φ hΦ using h_quot
  have h_norm (c : ι) (y : (𝔟 c).val.val) :
      |Algebra.norm ℚ y.val| / absNorm (𝔟 c).val = (Φ c y).absNorm := by
    simpa [coeIdeal_absNorm, div_eq_iff] using (congrArg absNorm ((hΦ c y).1 rfl)).symm
  have h_fibre (I : Ideal (𝓞 K)) :
      Nat.card (𝓞 K)ˣ * f I.absNorm = ∑ c, ∑' _ : Φ c ⁻¹' {I}, f I.absNorm := by
    by_cases hI : I = ⊥
    · simp [hI, hf_zero]
    -- `𝔟 c` represents the inverse class of `I` exactly when `I * 𝔟 c` is principal
    obtain ⟨c, ⟨z, hz⟩, h_unique⟩ :
        ∃! c, ∃ z, (I : FractionalIdeal _ K) * (𝔟 c).val = spanSingleton _ z := by
      -- `using!`: the two forms of the invertible ideal of `I` agree only after unfolding
      simpa [← mul_eq_one_iff_eq_inv', ← map_mul, mk_eq_one_iff, ↓isPrincipal_iff] using!
        h_classes (.mk K (.mk0 I (by simpa)))⁻¹
    have h_other (c' : ι) (hc' : c' ≠ c) : ∑' _ : Φ c' ⁻¹' {I}, f I.absNorm = 0 :=
      have : IsEmpty (Φ c' ⁻¹' {I}) := ⟨fun ⟨y, hy⟩ ↦ hc' (h_unique c' ⟨y.val, (hΦ c' y).1 hy⟩)⟩
      tsum_empty
    have hz_mem : z ∈ (𝔟 c).val := by
      simpa [← spanSingleton_le_iff_mem, ← hz] using mul_le_of_le_one_left' coeIdeal_le_one
    have hz_ne : (⟨z, hz_mem⟩ : (𝔟 c).val.val) ≠ 0 := fun h_zero ↦ by
      simp [show z = 0 from congrArg Subtype.val h_zero, hI] at hz
    -- the generators of `I * 𝔟 c` are the unit multiples of `z`
    have h_orbit : Φ c ⁻¹' {I} = .range fun u : (𝓞 K)ˣ ↦ u • ⟨z, hz_mem⟩ := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, hΦ, hz, spanSingleton_eq_spanSingleton]
      exact exists_congr fun u ↦ .symm Subtype.ext_iff
    rw [Fintype.sum_eq_single c h_other, h_orbit, tsum_const, nsmul_eq_mul,
      Nat.card_range_of_injective]
    exact (smul_left_injective (𝓞 K) hz_ne).comp Units.val_injective
  -- add up the sums grouped by fibres; on the fibre over `I` the summand is `f (N I)`
  refine (hasSum_sum fun c _ ↦ (hS c).tsum_fiberwise (Φ c)).congr_fun fun I ↦ (h_fibre I).trans ?_
  exact sum_congr rfl fun c _ ↦ tsum_congr fun ⟨y, (hy : Φ c y = I)⟩ ↦ by simp [h_norm, hy]

/-- Let the lattices of the `E c` be `u c 𝔞 c`, for `v c = (u c, 𝔞 c)`, with ideals that represent
each class once, and let `F c` be the sum of `(s - 1) (|l|² / (k · area))^(-s)` over the lattice of
`E c`, `k = 2/√d`, for a real `s` with `1 < s`; the term at `l = 0` is `0`. Then
`∑ c, F c = (s - 1) ζ(s) #𝓞ˣ L(s, χ)`, where `riemannZeta₁` is `(s - 1) ζ(s)`,
`entireL (quadTwist (N := 1) 1 d)` is `L(s, χ)` and `χ` is the Legendre symbol modulo `d`. -/
lemma CMLattice.riemannZeta₁_mul_entireL_eq_sum {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {v : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hE : ∀ c : ClassGroup (𝓞 (QuadField d)), (E c).latticeModule = scaledIdeal d (v c))
    (hv : ∀ g : ClassGroup (𝓞 (QuadField d)),
      ∃! c : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (v c).2 = g)
    {s : ℝ} (hs : 1 < s) {F : ClassGroup (𝓞 (QuadField d)) → ℝ}
    (hF : ∀ c : ClassGroup (𝓞 (QuadField d)), HasSum (fun l : (E c).periodPair.lattice ↦
      (s - 1) * (‖l.val‖ ^ 2 / (2 / √d) / (E c).periodPair.area) ^ (-s)) (F c)) :
    riemannZeta₁ s * (Nat.card (𝓞 (QuadField d))ˣ * entireL (quadTwist (N := 1) 1 d) s) =
      ↑(∑ c : ClassGroup (𝓞 (QuadField d)), F c) := by
  have hd_pos : 0 < d := NeZero.pos d
  -- the lattice `u 𝔞` has area `|u|² N𝔞 √d / 2`, so `|u y|² / (k · area) = |N y| / N𝔞`
  have h_lattice (c : ClassGroup (𝓞 (QuadField d))) : HasSum (fun y : (v c).2.val.val ↦
      (s - 1) * ((|Algebra.norm ℚ y.val| / absNorm (v c).2.val : ℚ) : ℝ) ^ (-s)) (F c) := by
    refine ((latticeEquiv (hE c)).hasSum_iff.mpr (hF c)).congr_fun fun y ↦ ?_
    change _ = (s - 1) * (‖((v c).1 : ℂ) * y.val‖ ^ 2 / (2 / √d) / (E c).area) ^ (-s)
    congr 2
    simp [field, abs_norm_eq_norm_sq, area_eq_of_eq_scaledIdeal (hE c)]
  have h_ideals : HasSum (fun I : Ideal (𝓞 (QuadField d)) ↦
      Nat.card (𝓞 (QuadField d))ˣ * ((s - 1) * Ideal.absNorm I ^ (-s))) (∑ c, F c) :=
    hasSum_ideal_classes (fun r ↦ (s - 1) * r ^ (-s)) hv (by simp [(one_pos.trans hs).ne'])
      h_lattice
  -- `f I = (s - 1) #𝓞ˣ N(I)^(-s)`; both sides are the sum of `f`, as `ζ_K(s) = ζ(s) L(s, χ)`
  let f (I : Ideal (𝓞 (QuadField d))) : ℂ :=
    (s - 1) * Nat.card (𝓞 (QuadField d))ˣ * Ideal.absNorm I ^ (-(s : ℂ))
  have h_euler : HasSum f
      ((s - 1) * Nat.card (𝓞 (QuadField d))ˣ * eulerProd (K := QuadField d) 1 s) := by
    simpa [f, ← Pi.one_def] using (hasSum_eulerProd (K := QuadField d) 1 (by simp) hs).mul_left
      ((s - 1) * Nat.card (𝓞 (QuadField d))ˣ : ℂ)
  have h_terms : HasSum f ↑(∑ c, F c) :=
    (hasSum_ofReal.mpr h_ideals).congr_fun fun I ↦ by simp [f, ofReal_cpow, field]
  have hs_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mod_cast hs.ne')
  rw [h_terms.unique h_euler]
  simp [eulerProd_one_eq_zeta_mul hs, riemannZeta_eq_inv_sub_mul, field, hs.ne']

/-- Kronecker's limit formula summed over CM lattices `E c`, where the lattice of `E c` is `u 𝔞` for
`v c = (u, 𝔞)` and the ideals represent each class once: the sum of the constant terms
`2 γ - log (area / (k π²)) - log |disc| / 6`, `k = 2/√d`, is the class number times
`γ + Re L'/L(1, χ) = 2 γ - chowlaSelbergConst d`, with `χ` the Legendre symbol modulo `d`. -/
lemma CMLattice.sum_kronecker_terms {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {v : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hE : ∀ c : ClassGroup (𝓞 (QuadField d)), (E c).latticeModule = scaledIdeal d (v c))
    (hv : ∀ g : ClassGroup (𝓞 (QuadField d)),
      ∃! c : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (v c).2 = g) :
    ∑ c : ClassGroup (𝓞 (QuadField d)),
        (2 * eulerMascheroniConstant - Real.log ((E c).area / (2 / √d) / π ^ 2) -
          Real.log ‖(E c).a₁ ^ 4 - 64‖ / 6) =
      classNumber (QuadField d) * (2 * eulerMascheroniConstant - chowlaSelbergConst d) := by
  have hd_pos : 0 < d := NeZero.pos d
  -- `F c s = (s - 1) ∑ (|l|² / (k · area))^(-s)` over the lattice of `E c`, `k = 2/√d`; at `1`
  -- its value is `π k` (`hF₁`), its right derivative `π k` times the summand of the claim (`hF`)
  choose F hF₁ hF hS using
    fun c ↦ kronecker_limit (E c).periodPair (2 / √d) (by positivity)
  set L : ℂ → ℂ := entireL (quadTwist (N := 1) 1 d) with hL
  set U : ℂ := (Nat.card (𝓞 (QuadField d))ˣ : ℂ)
  let Z (s : ℝ) : ℂ := riemannZeta₁ s * (U * L s)
  -- on `(1, 2)` both `Z s` and `∑ c, F c s` are `(s - 1) ζ_K(s)` times the number of units
  have h_eq : Z =ᶠ[nhdsWithin 1 (Set.Ioi 1)] fun s : ℝ ↦ ((∑ c, F c s : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with s hs
    exact riemannZeta₁_mul_entireL_eq_sum hE hv hs.1 fun c ↦ hS c s hs
  -- compare the values and the right derivatives at `1`
  set S : ℝ := ∑ c, (2 * eulerMascheroniConstant - Real.log ((E c).area / (2 / √d) / π ^ 2) -
    Real.log ‖(E c).a₁ ^ 4 - 64‖ / 6) with hS_def
  have h_sum : HasDerivWithinAt (fun s : ℝ ↦ ((∑ c, F c s : ℝ) : ℂ))
      ((π * (2 / √d) * S : ℝ) : ℂ) (Set.Ioi 1) 1 := by
    simpa [hF₁, disc_eq, ← mul_sum, hS_def] using
      (HasDerivWithinAt.fun_sum (u := univ) fun c _ ↦ hF c).ofReal_comp
  have hZ : HasDerivAt Z (deriv riemannZeta₁ 1 * (U * L 1) + riemannZeta₁ 1 * (U * deriv L 1)) 1 :=
    ((differentiable_riemannZeta₁ _).hasDerivAt.mul
      ((analyticAt_entireL _ 1).differentiableAt.hasDerivAt.const_mul _)).comp_ofReal
  have h_one : Z 1 = ↑(∑ c, F c 1) :=
    tendsto_nhds_unique (hZ.continuousAt.continuousWithinAt.congr' h_eq) h_sum.continuousWithinAt
  -- the values give the class number formula; the number `U` of units cancels at the end
  have h_val : U * L 1 = (classNumber (QuadField d) * (π * (2 / √d)) : ℝ) := by
    simpa [Z, hF₁, classNumber, riemannZeta₁_one] using h_one
  have h_der : eulerMascheroniConstant * (U * L 1) + U * deriv L 1 = (π * (2 / √d) * S : ℝ) := by
    simpa [riemannZeta₁_one, deriv_riemannZeta₁_one] using (uniqueDiffWithinAt_Ioi 1).eq_deriv _
      hZ.hasDerivWithinAt (h_sum.congr_of_eventuallyEq h_eq h_one)
  have h_ne : U * L 1 ≠ 0 := by simp [h_val, classNumber_ne_zero, hd_pos.ne']
  have h_log : logDeriv L 1 = ↑(S / classNumber (QuadField d) - eulerMascheroniConstant) := by
    rw [logDeriv_apply, ← mul_div_mul_left _ _ (left_ne_zero_of_mul h_ne),
      eq_sub_of_add_eq' h_der, h_val]
    push_cast
    field [classNumber_ne_zero, hd_pos.ne']
  rw [chowlaSelbergConst, ← hL, h_log, ofReal_re]
  field_simp [classNumber_ne_zero]
  ring

/-- There are fractional ideals of `K`, one in each ideal class, whose product is `(1)`. -/
lemma QuadField.exists_mk_eq_and_prod_eq_one :
    ∃ 𝔠 : ClassGroup (𝓞 (QuadField d)) →
        (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ,
      (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞) ∧
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1 := by
  -- Choose `𝔟 𝒞` in each class and put `𝔠 𝒞 = 𝔟 (𝒞²) / 𝔟 𝒞`; squaring permutes the classes.
  have h_rep : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ∃ 𝔟, ClassGroup.mk (QuadField d) 𝔟 = 𝒞 :=
    induction (QuadField d) fun 𝔟 ↦ ⟨𝔟, rfl⟩
  choose 𝔟 h𝔟 using h_rep
  refine ⟨fun 𝒞 ↦ 𝔟 (𝒞 ^ 2) / 𝔟 𝒞, fun 𝒞 ↦ by simp [h𝔟, sq], ?_⟩
  rw [prod_div_distrib, classGroup_sq_bijective.prod_comp 𝔟, div_self']

/-- Let the lattice of `D 𝒞` be `μ 𝒞 • 𝔠 𝒞 • Λ`, with `Λ` the lattice of `C` and ideals `𝔠 𝒞` of
product `(1)`, and let `u` be a `12 h`-th root of `∏ (μ 𝒞)¹² disc (D 𝒞)`, where `h` is the class
number and `disc = a₁⁴ - 64`. For an automorphism `σ` of `ℂ` over `K`, the product of
`area · |disc|^(1/6)` over the conjugates of the `D 𝒞` is `(area (Λ^σ) |σ u|²)^h`, with `Λ^σ` the
lattice of `C.galConjugate σ`. -/
lemma CMLattice.prod_area_mul_norm_disc_galConjugate (σ : Gal(ℂ/QuadField d)) {C : CMLattice d}
    {D : ClassGroup (𝓞 (QuadField d)) → CMLattice d} {μ : ClassGroup (𝓞 (QuadField d)) → ℂˣ}
    {𝔠 : ClassGroup (𝓞 (QuadField d)) →
      (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hD : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)),
      (D 𝒞).latticeModule = scaledIdeal d (μ 𝒞, 𝔠 𝒞) * C.latticeModule)
    (h_prod : ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1) {u : ℂ}
    (hu : u ^ (12 * classNumber (QuadField d)) =
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), μ 𝒞 ^ 12 * ((D 𝒞).a₁ ^ 4 - 64)) :
    ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)),
        ((D 𝒞).galConjugate σ).area * ‖((D 𝒞).galConjugate σ).a₁ ^ 4 - 64‖ ^ (6⁻¹ : ℝ) =
      ((C.galConjugate σ).area * ‖σ u‖ ^ 2) ^ classNumber (QuadField d) := by
  -- The conjugate of `D 𝒞` has the lattice `σ(μ 𝒞) • 𝔠 𝒞 • Λ^σ`, hence the area
  -- `|σ(μ 𝒞)|² N(𝔠 𝒞) area (Λ^σ)`, and the norms have product `1`. Compare sixth powers.
  obtain ⟨x, hx⟩ := (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal
  set A : ℝ := (C.galConjugate σ).area with hA
  have hA_pos : 0 < A := area_pos _
  have h_area (𝒞 : ClassGroup (𝓞 (QuadField d))) :
      ((D 𝒞).galConjugate σ).area = ‖σ (μ 𝒞)‖ ^ 2 * absNorm (𝔠 𝒞).val * A := by
    have h_lattice : ((D 𝒞).galConjugate σ).latticeModule =
        scaledIdeal d (((μ 𝒞).map σ, 𝔠 𝒞) * x) := by
      rw [latticeModule_galConjugate_eq_mul σ (hD 𝒞), hx, map_mul]
    simp [hA, area_eq_of_eq_scaledIdeal h_lattice, area_eq_of_eq_scaledIdeal hx, field]
  have h_norm : ∏ 𝒞, (absNorm (𝔠 𝒞).val : ℝ) = 1 := by
    simp [← Rat.cast_prod, ← map_prod, ← Units.coe_prod, h_prod]
  have h_root : ‖σ u‖ ^ (12 * classNumber (QuadField d)) = ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)),
      ‖σ (μ 𝒞)‖ ^ 12 * ‖((D 𝒞).galConjugate σ).a₁ ^ 4 - 64‖ := by
    rw [← norm_pow, ← map_pow, hu]
    simp [galConjugate_a₁, map_ofNat]
  have h_sixth {r : ℝ} (hr : 0 ≤ r) : (r ^ (6⁻¹ : ℝ)) ^ 6 = r :=
    mod_cast rpow_inv_natCast_pow hr (by norm_num : 6 ≠ 0)
  refine (pow_left_inj₀ (prod_nonneg fun 𝒞 _ ↦ mul_nonneg (area_pos _).le (by positivity))
    (by positivity) (by norm_num : 6 ≠ 0)).1 ?_
  calc (∏ 𝒞, ((D 𝒞).galConjugate σ).area * ‖((D 𝒞).galConjugate σ).a₁ ^ 4 - 64‖ ^ (6⁻¹ : ℝ)) ^ 6
      = ∏ 𝒞, (absNorm (𝔠 𝒞).val : ℝ) ^ 6 * A ^ 6 *
          (‖σ (μ 𝒞)‖ ^ 12 * ‖((D 𝒞).galConjugate σ).a₁ ^ 4 - 64‖) := by
        rw [← prod_pow]
        exact prod_congr rfl fun 𝒞 _ ↦ by rw [mul_pow, h_area, h_sixth (norm_nonneg _)]; ring
    _ = (A ^ 6) ^ classNumber (QuadField d) * ‖σ u‖ ^ (12 * classNumber (QuadField d)) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow, h_norm, ← h_root]
        simp [classNumber]
    _ = ((A * ‖σ u‖ ^ 2) ^ classNumber (QuadField d)) ^ 6 := by ring

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.FiniteLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instPrimeSevenModEight _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finitely many CM lattices

* `New.CMLattice.finite_range_latticeModule`: for a prime `d ≡ 7 mod 8`, only finitely many lattices
  in `ℂ` underlie a CM lattice for `K = ℚ(√-d)`.
* `New.CMLattice.theta_eq_of_latticeModule_eq`: the theta function `θ` depends only on the lattice;
  in particular it does not depend on the representative `t` of the point of order two.
* `New.CMLattice.exists_norm_twistedTranslate_theta_le`: the values `(T_u θ)(0)` are bounded
  uniformly in the CM lattice and in `u`.

Each CM lattice is a multiple of one of finitely many ideals, and the scaling `℘''(t) = 2` fixes the
factor up to a fourth root of unity.

Notions from other files:
* `C : CMLattice d`: a lattice `C.Λ` in `ℂ` stable under `𝓞_K`, with a point `C.t` of order two
  modulo `C.Λ` such that neither `ω t` nor `ω̄ t` lies in `C.Λ` (`ω = quadGen d = (1 + √-d) / 2`),
  scaled so that `℘''(C.t) = 2`.
* `C.latticeModule`: the lattice `C.Λ` as an `𝓞_K`-submodule of `ℂ`.
* `QuadField.scaledIdeal d (u, 𝔞)`: the submodule `u 𝔞` of `ℂ`, for a fractional ideal `𝔞` of `K`.
* `C.twistedTranslate 1 u f`: the function `(T_u f)(z) = exp(-π (z ū + |u|² / 2) / C.area)
  f(z + u)`.
* `C.θ`: the translate `T_t σ` of the sigma function, normalised to `1` at `0`.

## Relation to the literature

Known result: lattices with complex multiplication by `𝓞_K` up to homothety correspond to the ideal
classes. Source: Silverman, Advanced topics in the arithmetic of elliptic curves, Chapter II.
-/

open _root_.NumberField _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.nonZeroDivisors

namespace New

namespace CMLattice

variable {d : ℕ} {C D : CMLattice d}

variable [PrimeSevenModEight d]

/-- If `C` and `D` lie in the same ideal class `𝒞` (their lattices are complex multiples of ideals
in `𝒞`), then the lattice of `C` is `c` times that of `D` for a fourth root of unity `c`. -/
lemma IsInClass.exists_pow_four_eq_one_and_eq_scaledIdeal_mul {𝒞 : ClassGroup (𝓞 (QuadField d))}
    (hC : C.IsInClass 𝒞) (hD : D.IsInClass 𝒞) :
    ∃ c : ℂˣ, c ^ 4 = 1 ∧ C.latticeModule = QuadField.scaledIdeal d (c, 1) * D.latticeModule := by
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ, C.latticeModule = QuadField.scaledIdeal d (c, 1) * D.latticeModule :=
    hD.exists_eq_scaledIdeal_mul (by rwa [map_one, one_mul])
  obtain ⟨v, 𝔞, -, hv⟩ := hD
  have h_mem (x : ℂ) : c * x ∈ C.Λ ↔ x ∈ D.Λ := by
    change c * x ∈ C.latticeModule ↔ x ∈ D.latticeModule
    rw [hc, hv, ← map_mul, Prod.mk_mul_mk, one_mul]
    simp only [QuadField.mem_scaledIdeal, Units.val_mul, mul_assoc, Units.mul_right_inj]
  exact ⟨c, Units.ext (by simpa using pow_four_eq_one_of_mul_mem_iff c.ne_zero h_mem), hc⟩

/-- For a prime `d ≡ 7 mod 8`, only finitely many `𝓞_K`-submodules of `ℂ` are the lattice
`C.latticeModule` of a CM lattice `C` for `K = ℚ(√-d)`. -/
lemma finite_range_latticeModule :
    (Set.range fun C : CMLattice d ↦ C.latticeModule).Finite := by
  -- Take a CM lattice `B 𝒞` in each ideal class `𝒞`. Every CM lattice is `c` times one of these,
  -- and `c⁴ = 1`. The choice of `B` starts from any one CM lattice `C₀`.
  obtain ⟨C₀, -⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := d) 1
  obtain ⟨B, hB : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (B 𝒞).IsInClass 𝒞, -⟩ :=
    C₀.exists_forall_isInClass
  have h_roots : {c : ℂˣ | c ^ 4 = 1}.Finite :=
    (Set.finite_coe_iff.1 (inferInstanceAs (Finite (rootsOfUnity 4 ℂ)))).subset
      fun c hc ↦ (mem_rootsOfUnity 4 c).2 hc
  let multiple (c : ℂˣ) (𝒞 : ClassGroup (𝓞 (QuadField d))) : Submodule (𝓞 (QuadField d)) ℂ :=
    QuadField.scaledIdeal d (c, 1) * (B 𝒞).latticeModule
  refine (h_roots.image2 multiple Set.finite_univ).subset ?_
  rintro _ ⟨C, rfl⟩
  obtain ⟨⟨u, 𝔟⟩, hC : C.latticeModule = QuadField.scaledIdeal d (u, 𝔟)⟩ :=
    C.exists_latticeModule_eq_scaledIdeal
  obtain ⟨c, hc_pow, hc⟩ : ∃ c : ℂˣ,
      c ^ 4 = 1 ∧ C.latticeModule = multiple c (ClassGroup.mk (QuadField d) 𝔟) :=
    IsInClass.exists_pow_four_eq_one_and_eq_scaledIdeal_mul ⟨u, 𝔟, rfl, hC⟩ (hB _)
  exact ⟨c, hc_pow, _, Set.mem_univ _, hc.symm⟩

/-- Two CM lattices with the same underlying lattice have the same area of a period
parallelogram. -/
lemma area_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.area = D.area := by
  obtain ⟨x, hx⟩ := D.exists_latticeModule_eq_scaledIdeal
  rw [QuadField.area_eq_of_eq_scaledIdeal hx, QuadField.area_eq_of_eq_scaledIdeal (h.trans hx)]

/-- The theta function `θ` of a CM lattice depends only on the underlying lattice. -/
lemma theta_eq_of_latticeModule_eq (h : C.latticeModule = D.latticeModule) : C.θ = D.θ := by
  -- Both are sections of degree one for `C`, which form a line, and both have value `1` at `0`.
  have h_isog : C.IsIsogeny D.periodPair 1 1 :=
    ⟨fun x hx ↦ show 1 * x ∈ D.latticeModule by rwa [one_mul, ← h],
      by simp [area_eq_of_latticeModule_eq h]⟩
  have hD : D.θ ∈ C.sections 1 := by
    simpa only [one_mul] using C.comp_mul_mem_sections h_isog D.theta_mem
  have hθ_ne : C.θ ≠ 0 := Function.ne_iff.2 ⟨0, by simp [theta_zero]⟩
  have h_rank : Module.finrank ℂ (C.sections 1) = 1 := IsAppellHumbert.finrank_thetaSpace_nsmul
  have h_span : C.sections 1 = ℂ ∙ C.θ :=
    eq_span_singleton_of_mem_of_finrank_eq_one h_rank C.theta_mem hθ_ne
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • C.θ = D.θ := Submodule.mem_span_singleton.1 (h_span.le hD)
  have hc_one : c = 1 := by simpa [theta_zero] using congrFun hc 0
  simpa [hc_one] using hc

variable (d) in
/-- For a prime `d ≡ 7 mod 8`, the values `(T_u θ)(0) = exp(-π |u|² / (2 A)) θ(u)` are bounded
uniformly in the CM lattice `C` and in `u : ℂ`. Here `θ = C.θ` is the theta function of `C`,
`A = C.area`, and `T_u = C.twistedTranslate 1 u` is the twisted translation of degree one. -/
lemma exists_norm_twistedTranslate_theta_le :
    ∃ M : ℝ, ∀ (C : CMLattice d) (u : ℂ), ‖C.twistedTranslate 1 u C.θ 0‖ ≤ M := by
  -- For one lattice the modulus is continuous and periodic in `u`, so bounded; it depends only
  -- on the lattice, and there are finitely many.
  let values (C : CMLattice d) : Set ℝ := Set.range fun u : ℂ ↦ ‖C.twistedTranslate 1 u C.θ 0‖
  have h_compact (C : CMLattice d) : IsCompact (values C) :=
    IsAppellHumbert.isCompact_range_norm_thetaShift C.theta_mem
  have h_congr (C D : CMLattice d) (h : C.latticeModule = D.latticeModule) :
      values C = values D := by
    simp [values, thetaShift_apply, hermitianForm_apply, theta_eq_of_latticeModule_eq h,
      area_eq_of_latticeModule_eq h]
  let lattices : Set (Submodule (𝓞 (QuadField d)) ℂ) :=
    Set.range fun C : CMLattice d ↦ C.latticeModule
  have : Finite lattices := finite_range_latticeModule.to_subtype
  have h_rep (x : lattices) : ∃ C : CMLattice d, C.latticeModule = x := x.property
  choose B hB using h_rep
  obtain ⟨M, hM⟩ : BddAbove (⋃ x : lattices, values (B x)) :=
    (isCompact_iUnion fun x ↦ h_compact (B x)).bddAbove
  refine ⟨M, fun C u ↦ hM (Set.mem_iUnion.2 ⟨⟨C.latticeModule, C, rfl⟩, ?_⟩)⟩
  exact (h_congr _ C (hB _)).ge ⟨u, rfl⟩

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.ContinuationAtOne
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Analyticity at 1 of L-functions of nontrivial Hecke characters

This file proves that partial Hecke `L`-functions `New.eulerProd (heckeCoeff ψ S)` of nontrivial
characters extend analytically to `s = 1`. Here `ψ` satisfies `New.IsHeckeOfType ψ n`, `S` is a
finite set of primes, and only real `s ≥ 1` is treated. The file combines the theta-sum estimate
of `Lib.ClassField.HeckeL.IdelicThetaSum` with the finite-place half of Tate's thesis. This yields
three results: analyticity at `1`, a prime density statement and, for `ψ ^ 2 ≠ 1`, nonvanishing
on `[1, ∞)`. Valuations are multiplicative: `v x ≤ 1` means integral.

## Main definitions and results

* `New.IsHeckeOfType.integral_mul_finIdeleAbs_rpow_eq_eulerProd_mul`: the integral of `f ψ |·| ^ s`
  over the finite ideles is the partial `L`-function of `ψ` times a volume;
  `New.IsHeckeOfType.tate_integral` adds that this volume is nonzero.
* `New.IsHeckeOfType.exists_analyticAt_one_eulerProd`: for `ψ ≠ 1` the partial `L`-function extends
  analytically to a neighbourhood of `1`.
* `New.IsHeckeOfType.exists_hasPrimeDensity`: for `ψ ≠ 1` the partial `L`-function is continuous on
  `[1, ∞)`, and the values of `ψ` have mean `-m` over the primes of degree one, for some natural
  number `m`.
* `New.IsHeckeOfType.eulerProd_ne_zero`: for `ψ ^ 2 ≠ 1` the partial `L`-function has no zero on
  `[1, ∞)`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity. `New.ZetaIntegral.ideleModule`: the module of an idele.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.
  `New.ZetaIntegral.adelicTent r d`: a tent of radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.eulerProd`: The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with
  `q = v.q` the norm of `v`, as a function of real `s > 1`; at `s = 1` it is the limit from the
  right, if that exists.
* `New.IsHeckeOfType ψ n`: the character `ψ` of the finite ideles is the finite part of a Hecke
  character of type `n`: its kernel is open and `ψ x * ∏_w (Φ_w x / |Φ_w x|) ^ (n w) = 1` on `Kˣ`.
* `New.heckeCoeff ψ S`: the function on finite places sending `v ∉ S` to the value of `ψ` at the
  local idele of the chosen uniformiser at `v`, and `v ∈ S` to `0`.

## Relation to the literature

Known result: Hecke L-functions with Euler product, continuation to s = 1, non-vanishing and prime
densities. Only real s is treated, and a non-trivial character of integral angular type is continued
to a neighbourhood of 1 from Tate's integral by a Riemann sum instead of Poisson summation.
Non-vanishing is proved only when the square of the character is non-trivial, and densities are
taken over primes of degree one, with bounded error. Source: J. Tate, Fourier analysis in number
fields and Hecke's zeta-functions, 1950, in Cassels–Fröhlich ch. XV, §4.4–4.5; J. Milne, Class Field
Theory, VI 4.8–4.9 (finite order); S. Lang, Algebraic Number Theory (non-vanishing); Titchmarsh,
Theory of the Riemann zeta-function, §2.11 (the Riemann-sum continuation is Müntz's formula over ℚ).
-/

noncomputable section

section HeckeContinuation

open _root_.NumberField _root_.Complex _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.GRHReadable.Function _root_.Function _root_.IsDedekindDomain

namespace New

variable {K : Type*} [Field K] [NumberField K] {ψ : (𝔸f K)ˣ →* ℂˣ}

namespace IsHeckeOfType

variable [PlaceEmbedding K] {n : InfinitePlace K → ℤ} {S : Set (FinPlace K)}
  (h : IsHeckeOfType ψ n) (hS : S.Finite)

attribute [local fun_prop] Continuous.rpow_const

open _root_.NumberField.mixedEmbedding (mixedSpace)

/-- Let `ψ` be the finite part of a Hecke character of type `n` (`IsHeckeOfType ψ n`) with
`ψ ^ 2 ≠ 1`, and let `S` be a finite set of finite places. The partial `L`-function
`eulerProd (heckeCoeff ψ S)` has no zero at real `s ≥ 1`, where its value at `s = 1` is the limit of
the Euler product as `s → 1⁺`.

A special case of the non-vanishing of Hecke L-functions. Only real s is covered, and ψ² ≠ 1 is
assumed even for s > 1. -/
lemma eulerProd_ne_zero (h : IsHeckeOfType ψ n) (hS : S.Finite) (hψ_sq : ψ ^ 2 ≠ 1) {s : ℝ}
    (hs : 1 ≤ s) : eulerProd (heckeCoeff ψ S) s ≠ 0 := by
  -- Let `-m₁` and `-m₂` be the means of `ψ` and `ψ ^ 2` over the primes of degree one. The
  -- inequality `3 + 4 cos θ + cos 2θ ≥ 0` gives `4 * m₁ + m₂ ≤ 3`, so `m₁ = 0`.
  have hψ_ne : ψ ≠ 1 := fun h_one ↦ hψ_sq (by rw [h_one, one_pow])
  obtain ⟨m₁, h_nonvanishing, h_dens₁⟩ := h.exists_hasPrimeDensity_neg_natCast hS hψ_ne
  obtain ⟨m₂, -, h_dens₂⟩ := (h.pow 2).exists_hasPrimeDensity_neg_natCast hS hψ_sq
  -- The two densities, as a family indexed by `Fin 2` for `HasPrimeDensity.sum`.
  let a : Fin 2 → FinPlace K → ℂ := ![heckeCoeff ψ S, heckeCoeff (ψ ^ 2) S]
  have h_dens : ∀ i : Fin 2, HasPrimeDensity (a i) (![-(m₁ : ℂ), -(m₂ : ℂ)] i) := by
    simpa [a, Fin.forall_fin_two] using ⟨h_dens₁, h_dens₂⟩
  have h_re_sum_ge (v : FinPlace K) (hv : v ∉ S) :
      (-3 : ℂ).re ≤ (∑ i : Fin 2, ![4, 1] i * a i v).re := by
    -- With `z = x + i y` of norm one, `3 + 4 x + (x ^ 2 - y ^ 2) = 2 * (x + 1) ^ 2`.
    let z : ℂ := ψ (locIdele v (uniformizer v))
    have h_unit : 1 ^ 2 - z.re ^ 2 = z.im ^ 2 := by rw [← sq_norm_sub_sq_re, h.norm_eq_one]
    have h_sum_re : (∑ i : Fin 2, ![4, 1] i * a i v).re = 4 * z.re + (z.re ^ 2 - z.im ^ 2) := by
      simp [a, sq, heckeCoeff, hv, z]
    rw [h_sum_re, show (-3 : ℂ).re = -3 by norm_num]
    nlinarith [sq_nonneg (z.re + 1)]
  -- An inequality at almost all primes passes to the means.
  have h_mean_re : (-3 : ℂ).re ≤ (∑ i : Fin 2, ![4, 1] i * ![-(m₁ : ℂ), -(m₂ : ℂ)] i).re :=
    (hasPrimeDensity_const (-3)).re_le_re (.sum ![4, 1] h_dens)
      (.mono hS.compl_mem_cofinite fun v hv _ ↦ h_re_sum_ge v hv)
  have h_mean : (m₂ + 4 * m₁ : ℝ) ≤ 3 := by simpa using h_mean_re
  norm_cast at h_mean
  exact h_nonvanishing (by lia) s hs

end IsHeckeOfType

end New

end HeckeContinuation

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.WeylKernel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Weyl kernel and its Gram matrix: the hook number bound, positivity, Schur's lemma

This file studies the reproducing kernel `K(x, y) = f(yᵀ x)` (`New.weylKernel`), where
`f = New.highestPoly` is the product of leading principal minors. `G = New.weylGram` is the integer
Gram matrix of `K` in the basis `b_i = New.nablaBasis` (products of minors) of the semi-invariants
`New.nablaFamily`. The hook number `New.hookNumber κ N = ⟨f, f⟩ = f(∂) f(0)` is the Fock pairing
of `f` with itself. It is positive and at most `(L ^ L) ^ 3` when the diagrams have at most `L`
boxes in total (`New.hookNumber_pos`, `New.hookNumber_le`). This file also proves that the unitary
group is Zariski dense, and derives Schur's lemma for the Schur matrices.

## Main definitions and results

* `New.toPoly_weylEval`, `New.toPoly_schur`: `New.toPoly`, `ξ ↦ ∑ (G ξ)_i b_i`, sends the vector
  `ev_y = (b_i(y))` (`New.weylEval`) to `K(·, y)`. It turns the Schur matrix of `z` into
  substitution of `zᵀ`, applied after multiplying by the determinant powers `New.detPow` with
  exponents `New.schurDetExp`.
* `New.fillingMatrix_transpose_mul_self`: `G` is the matrix of the form restricted from tensors.
  Hence `G` is symmetric, positive definite, and makes the Schur matrices of `g` and `gᵀ` adjoint
  (`New.weylGram_isSymm`, `New.weylGramOver_posDef`, `New.weylGramOver_mul_schur`).
* `New.mem_range_scalar_of_commute_schur`: a matrix that commutes with `New.schur κ g` for all
  unitary `g` is scalar.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## Positivity and a bound for the hook number

* `New.hookNumber_pos`, `New.hookNumber_le`: the hook number is positive, and at most
  `(L ^ L) ^ 3` when the diagrams have at most `L` boxes in total.
-/

/-!
## The kernel and the Gram matrix

Linear identities are tested on the vectors `weylEval n κ y` (`New.GL.ext_weylEval`). An array `y`
has rows `(τ, a)` and columns in `ℕ`; `New.diagramWeight` is the partition with `κ τ h` columns of
height `h`.
-/

section Gram

open _root_.MvPolynomial _root_.Module _root_.GRHReadable.New _root_.GRHReadable.New.«GL» _root_.ComplexOrder _root_.Sigma _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.Matrix _root_.Matrix

variable {Φ : Type}
  {R S : Type _} [CommRing R] [CommRing S] [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S)
  (N : Φ → ℕ) (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
  (ξ η : WeylIndexFamily n κ → R) (s : Φ → R) (y : (Σ τ : Φ, n τ) × ℕ → R)

 namespace New

/-! ### The kernel formula -/

/-! ### The form restricted from tensors -/

/-! ### Schur matrices and substitution -/

/-- If the ranks fit `κ`, then `c ᵥ* S_κ(z) = x` if and only if the substitution `y ↦ z y` sends
`Σ_i c_i b'_i` to `(Σ_j x_j b_j) · ∏_τ det(y_τ)^{d_τ}`, with `d = New.schurDetExp n n' κ`. -/
lemma GL.vecMul_schur_eq_iff (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    {c : WeylIndexFamily n' κ → R} {x : WeylIndexFamily n κ → R} :
    c ᵥ* schur κ z = x ↔
      rowSubst z (nablaCombination κ c) =
        nablaCombination κ x * detPow R n (schurDetExp n n' κ) := by
  have h_subst : rowSubst z (nablaCombination κ c) =
      nablaCombination κ (c ᵥ* schur κ z) * detPow R n (schurDetExp n n' κ) := by
    simp [← sum_schur_smul_nablaBasis h_fits, vecMul_eq_sum, sum_mul, linearCombination_apply]
  -- The determinant factor cancels, and `nablaCombination κ` is injective.
  rw [h_subst, isRegular_detPow.right.eq_iff, nablaCombination_injective.eq_iff]

end New

end Gram

/-!
## Zariski density of the unitary group and Schur's lemma

`New.weylEval n κ y` is the vector of the values at the array `y` of the basis minor products.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesBounds
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

/-!
## A general integral point

Each polynomial is a constant times a polynomial with nonzero reduction. As the residue field is
infinite, there is a point at which none of the reductions vanishes.
-/

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `g(0) = 0`, then `exp g` has constant term `1`. -/
lemma constantCoeff_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    constantCoeff (expSubst g) = 1 :=
  (constantCoeff_subst_eq hg_zero).trans constantCoeff_exp

/-- The logarithmic derivative: `f (log f)' = f'` if `f(0) = 1`. -/
lemma mul_derivative_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX ℂ_[p] (logOf f) = d⁄dX ℂ_[p] f := by
  have hs : HasSubst (f - 1) := .of_constantCoeff_zero' (by simp [hf])
  have h_geom : (1 + X) * d⁄dX ℂ_[p] (log ℂ_[p]) = 1 := by
    ext (_ | n) <;> simp [deriv_log, add_mul, coeff_succ_X_mul, pow_succ, coeff_one]
  -- Substitute `X = f - 1` in `(1 + X) log' (1 + X) = 1`.
  have h_subst : f * (d⁄dX ℂ_[p] (log ℂ_[p])).subst (f - 1) = 1 := by
    simpa [← coe_substAlgHom hs, substAlgHom_X] using congrArg (substAlgHom hs) h_geom
  simp [logOf_eq, derivative_subst hs, ← mul_assoc, h_subst]

end New

end SeriesBounds
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quadratic relation and injectivity of U_t at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ`. This file shows that conjugation by a monomial matrix carries one parahoric
subgroup into another. With this it proves the quadratic relation for a simple transposition.
It shows that some operator `U_t` with `t` strictly dominant is injective on the vectors fixed by
`New.proIwahori`. For an exponent, it shows that the mean over `New.proIwahori` in the defining
identity can be dropped at diagonal matrices of units and at certain monomial translates.

## Main definitions and results

* `New.quadratic_relation`: the quadratic relation for a simple transposition.
* `New.exists_iwahoriHeckeHom_injective`: some operator `U_t` with `t` strictly dominant is
  injective on the vectors fixed by `New.proIwahori`. Here `U_t = New.iwahoriHeckeHom ρ t` sends
  such a vector `x` to the mean over `New.proIwahori` of `ρ(diag t) x`.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Monomial matrices and the quadratic relation

Conjugation by a monomial matrix carries one parahoric subgroup into another
(`New.conj_monomial_mem_blockParahoric`); with it the file proves the quadratic relation for a
simple transposition.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.IsLocalRing _root_.GRHReadable.Function _root_.Function _root_.Units

attribute [local instance low] Fintype.ofFinite

variable {F W : Type*} [Field F] [Valued F ℤᵐ⁰] [AddCommGroup W] [Module ℂ W]
  {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {x : ρ} {c : ℕ → ℕ} {d : ℕ → ℕ} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}

/-- An element `g` lies in `New.blockParahoric c` iff it lies in `GL_N` of the valuation ring and
its entry `g i j` has valuation less than 1 whenever `c j < c i`. -/
@[grind]
lemma mem_blockParahoric :
    g ∈ blockParahoric c ↔
      g ∈ intGL (Fin N) 𝒪[F] ∧ ∀ i j : Fin N, c j.val < c i.val → v (g i j) < 1 := .rfl

/-! ### The quadratic relation -/

omit [Valued F ℤᵐ⁰] in
/-- The factorisation `s (1 + u E_ab) = (1 + u⁻¹ E_ab) d (1 + u⁻¹ E_ba)`, for `s` the transposition
of `a` and `b` and `d` diagonal with `-u⁻¹` at `a`, `u` at `b` and `1` elsewhere. -/
@[local simp]
lemma swap_mul_transvectionGL (h : a ≠ b) (u : Fˣ) :
    permGL (Equiv.swap a b) * transvectionGL h u.val =
      transvectionGL h u.val⁻¹ * diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
        transvectionGL h.symm u.val⁻¹ := by
  -- Compare entries: after unfolding, the entry `(i, j)` is a case split on `i, j ∈ {a, b}`.
  ext i j
  simp [PEquiv.toMatrix_mul_apply, transvection, mul_add, add_mul, single_apply, one_apply,
    diagonal_apply, apply_ite Units.val, Pi.mulSingle_apply]
  grind

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.VacuumProjections
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vacuum projections and the finite part of the Weil representation

This file studies the projection P^S = `New.Space.projOn` S on the vectors that are vacua above a
set S of finite places. It shows that P^S is a self-adjoint projection and relates it to the
Heisenberg operators and to the Weil representation. It defines the finite part
`New.Space.finitePart` and shows that this subspace is stable under ϱ_f, under the projections and
under the finite unitary group. It also shows that the translates of the vacuum by representatives
modulo Ô^n form an orthonormal spanning family of the finite part.

The Weil representation ω of the adelic unitary group acts on 𝒮(V) = `New.𝒮`, together with the
Heisenberg operators ϱ(y) = `New.Space.ϱ` y. The operators of finite vectors,
ϱ_f = `New.Space.finHeisenbergOp`, are normalised to represent Ô^n = `New.stdLattice`:
ϱ_f(y) = `semichar` y • ϱ(`finVec` y), where finVec y has real part 0 and finite part αy (α the
finite idele of the Weil data) and `semichar` y is a root of unity, and vac = `New.Space.vacElem` is
the vacuum; ψ₀ = `selfDualAddChar E` is a character of 𝔸f E trivial on Ô, `half` is ½, and
`traceOneAdele` t satisfies t + t̄ = 1. For a set S of finite places of E, P^S = `New.Space.projOn`
S is the mean of ϱ_f(`idem` T • y) over y ∈ Ô^n, where `idem` T is the finite adele equal to 1 above
T and 0 elsewhere, for T = S ∪ S̄ = `Set.conjClosure` S; it projects onto the vectors that are vacua
above S. The finite part `New.Space.finitePart` is the span of the ϱ_f-translates of vac.

## Main definitions and results

* `New.Space.omega_projOn`, `New.Space.projOn_omega`: ω(g) commutes with P^S if g is integral on S;
  P^S ω(g) is a scalar on the image of P^S if g is supported above S.
* The finite part is stable under ϱ_f, under the projections `New.Space.projOn` and under the finite
  unitary group (`New.Space.omega_mem_finitePart`). The real vacuum projection `New.Space.projReal`
  fixes it.
* `New.Space.dataInner_finHeisenbergOp_rep_vacElem`, `New.Space.span_finHeisenbergOp_rep_vacElem`:
  the translates of vac by representatives of the classes modulo Ô^n are orthonormal and span the
  finite part.
* `New.Space.exists_eq_smul_omega_vacElem`: a vector of the finite part fixed by the lattice `g Ô^n`
  is a multiple of `ω(g) vacElem`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` and `Lib.Weil.Fock.OscillatorPair` for sources.
-/

noncomputable section

namespace New.Space

/-!
## Projections on vacua above a set of places and at infinity

* `New.Space.projOn_projOn`, `New.Space.dataInner_projOn`, `New.Space.projOn_val`: P^S is a
  self-adjoint projection and multiplies values by an indicator function.

`New.Space.integrated` v f = v ⊗ f = ∫ v(y) ϱ(y) f over real vectors y, for v in Fock space. In the
statements, `v` is a vector of this Fock space. So is `w`, except where it is bound as a finite
place of E (as in `∀ w ∈ S`).
-/

section Projections

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.AddChar _root_.AddChar _root_.Prod _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Gf _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.New.Fock _root_.GRHReadable.New.stdLattice _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.Set.Sum _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) {S : Set (FinPlace E)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (v : Model (realHeisenberg (realSigns E s))) (w : Model (realHeisenberg (realSigns E s)))
  (f f' : 𝒮 V) (L : 𝒮 V →L[ℂ] Y)

/-! ### The projection above a set of finite places -/

/-! ### Real data and the vacuum -/

/-! ### Values of the projection, and the Weil operators on its image -/

attribute [local simp] _root_.GRHReadable.New.Space.finHeisenbergOp_add
attribute [local simp] _root_.GRHReadable.New.Space.projOn_omega
/-- For g in G_f, ω(g)vac = Δ_f(g)·ω(g)P ω(g⁻¹)vac, where P is the projection on vacua at all finite
places and Δ_f = `New.finMultiplier`. -/
lemma omega_vacElem {g : Gf E n} :
    V.ω g V.vacElem = finMultiplier g • V.ω g (V.projOn univ (V.ω ↑g⁻¹ V.vacElem)) := by
  -- `projOn_omega` for g⁻¹ and the set of all places gives P ω(g⁻¹)vac = Δ_f(g)⁻¹ vac.
  have h_proj : V.projOn univ (V.ω ↑g⁻¹ V.vacElem) = (finMultiplier g)⁻¹ • V.vacElem := by
    simp
  simp [h_proj, smul_smul, finMultiplier_ne_zero]

/-- For `x`, `y` in the standard lattice with `g y` also in the lattice, the vector
`finHeisenbergOp (g x) vacElem` does not change when `x` is replaced by `x + y`. -/
lemma finHeisenbergOp_mulVec_add_vacElem {g : Gf E n} {x y : n → 𝔸f E} (hx : x ∈ stdLattice E n)
    (hy : y ∈ stdLattice E n) (hgy : g *ᵥ y ∈ stdLattice E n) :
    V.finHeisenbergOp (g *ᵥ (x + y)) V.vacElem = V.finHeisenbergOp (g *ᵥ x) V.vacElem := by
  -- Apply `ω g` to the additivity of `finHeisenbergOp` on the lattice at the vector
  -- `ω g⁻¹ vacElem`.
  have h_add : V.ω g (V.finHeisenbergOp (x + y) (V.ω ↑g⁻¹ V.vacElem)) =
      V.ω g (V.finHeisenbergOp x (V.finHeisenbergOp y (V.ω ↑g⁻¹ V.vacElem))) := by
    rw [V.finHeisenbergOp_add hx hy]
  simpa [finHeisenbergOp_vacElem hgy, rep_apply_apply, mk_one_one] using h_add

/-- Let `Λ` be the standard lattice Ô^n, let g be in the finite adelic unitary group G_f, and let
Δ_f(g) = `finMultiplier g` be its multiplier. Then the Weil operator applied to the vacuum
e = `vacElem` (Gaussian times twisted lattice indicator) gives ω(g) e = Δ_f(g)/‖Δ_f(g)‖² times the
sum of ϱ_f(g y) e over representatives `y` of the cosets of `Λ ∩ g⁻¹ Λ` in `Λ`, where
ϱ_f = `finHeisenbergOp` is the finite Heisenberg operator. There are finitely many cosets, as `Λ` is
compact and `g⁻¹ Λ` is open, and the terms do not depend on the representatives
(`finHeisenbergOp_mulVec_out_vacElem`). -/
lemma omega_vacElem_sum {g : Gf E n} :
    V.ω g V.vacElem =
      (finMultiplier g / ‖finMultiplier g‖ ^ 2) •
        ∑ᶠ q : stdLattice E n ⧸
            ((stdLattice E n).comap (g : Matrix n n (𝔸f E)).mulVecLin).addSubgroupOf
              (stdLattice E n),
          V.finHeisenbergOp (g *ᵥ q.out.val) V.vacElem := by
  -- By `omega_vacElem` the left side is a multiple of the mean of `F` over the lattice. `F` is
  -- constant on the cosets of `Λ ∩ g⁻¹ Λ`, so the mean is the sum over the cosets times the volume
  -- of `Λ ∩ g⁻¹ Λ`, which is `‖finMultiplier g‖⁻²`.
  let Λ' : AddSubgroup (n → 𝔸f E) := (stdLattice E n).comap (g : Matrix n n (𝔸f E)).mulVecLin
  let F (y : n → 𝔸f E) : 𝒮 V := V.finHeisenbergOp (g *ᵥ y) V.vacElem
  have h_open : IsOpen (Λ' : Set (n → 𝔸f E)) :=
    isOpen_stdLattice.preimage (show Continuous (g : Matrix n n (𝔸f E)).mulVecLin by continuity)
  have h_mean : V.ω g (V.projOn univ (V.ω ↑g⁻¹ V.vacElem)) =
      ∫ y in stdLattice E n, F y ∂latticeMeasure E n := by
    refine V.map_projOn _ fun y _ ↦ ?_
    simp [F, rep_apply_apply, mk_one_one]
  have h_const (x y : stdLattice E n) (hxy : -x.val + y ∈ Λ') : F y = F x := by
    simpa only [add_neg_cancel_left] using
      V.finHeisenbergOp_mulVec_add_vacElem x.property (add_mem (neg_mem x.property) y.property) hxy
  have h_vol :
      (latticeMeasure E n).real (Λ' ∩ stdLattice E n) = (‖finMultiplier g‖ ^ 2)⁻¹ :=
    latticeMeasure_inter_eq_glMultiplier (g : GL n (𝔸f E))
  rw [omega_vacElem, h_mean, setIntegral_eq_finsum isCompact_stdLattice h_open h_const, h_vol]
  simp [F, Λ', div_eq_mul_inv, ← Complex.coe_smul, smul_smul]

end Projections

/-!
## The finite part of the Weil representation

* `New.Space.isLocallyConstant_rho_finVec`, `New.Space.eventually_omega_eq_self`: vectors of the
  finite part are smooth for the finite Heisenberg group and for the finite unitary group.

A point of the unitary group is a pair (infinite, finite), so `V.ω (1, g)` is the action of a finite
point `g`.
-/

section FinitePart

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.stdLattice _root_.IsLocallyConstant _root_.Filter

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {f : 𝒮 V} (x : n → 𝔸f E)

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- The finite part is stable under the operators ϱ_f(x) of finite adelic vectors x. -/
lemma finHeisenbergOp_mem_finitePart (hf : f ∈ V.finitePart) :
    V.finHeisenbergOp x f ∈ V.finitePart := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨z, rfl⟩ := h_gen
    -- ϱ_f(x) ϱ_f(z) vac is a multiple of the generator ϱ_f(x + z) vac.
    rw [finHeisenbergOp_finHeisenbergOp]
    exact smul_mem _ _ (subset_span ⟨x + z, rfl⟩)
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
  | smul c f₁ _ h₁ => simpa using smul_mem _ c h₁

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- The finite part is stable under the Heisenberg operators ϱ(x) of finite adelic vectors x. -/
lemma rho_finVec_mem_finitePart (hf : f ∈ V.finitePart) : V.ϱ (finVec x) f ∈ V.finitePart :=
  (smul_mem_iff _ (semichar_ne_zero _)).mp (finHeisenbergOp_mem_finitePart x hf)

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- For f in the finite part, the map x ↦ ϱ(x)f on finite adelic vectors x is locally constant. -/
lemma isLocallyConstant_rho_finVec (hf_mem : f ∈ V.finitePart) :
    IsLocallyConstant fun x : n → 𝔸f E ↦ V.ϱ (finVec x) f := by
  induction hf_mem using span_induction with
  | zero => simp [of_constant]
  | add f₁ f₂ _ _ h₁ h₂ => simpa [map_add, Pi.add_def] using h₁.add h₂
  | smul c f₁ _ h₁ => simpa [map_smul, Function.comp_def] using h₁.comp fun v : 𝒮 V ↦ c • v
  | mem _ h_gen =>
    obtain ⟨z, rfl⟩ := h_gen
    refine (iff_eventually_eq _).mpr fun x ↦ ?_
    -- For `x - d` in the lattice, `V.finHeisenbergOp (x - d)` fixes the vacuum; composing the three
    -- Heisenberg operators gives a vector independent of `d`, times `selfDualAddChar E` of a
    -- continuous phase.
    let phase (d : n → 𝔸f E) : 𝔸f E :=
      traceOneAdele * half * star (x - d) ⬝ᵥ (x - d) + traceOneAdele * half * star z ⬝ᵥ z +
        half * star (x - d) ⬝ᵥ z + half * star (z + (x - d)) ⬝ᵥ d
    have h_rho_eq (d : n → 𝔸f E) (hd : x - d ∈ stdLattice E n) :
        V.ϱ (finVec d) (V.finHeisenbergOp z V.vacElem) =
          selfDualAddChar E (phase d) • V.ϱ (finVec (x + z)) V.vacElem := by
      nth_rw 1 [← finHeisenbergOp_vacElem hd]
      have h_sum : d + (z + (x - d)) = x + z := by ring
      simp only [finHeisenbergOp, rho_finVec_rho_finVec, semichar, map_smul, _root_.smul_apply,
        smul_smul,
        ← AddChar.map_add_eq_mul, phase, add_assoc, h_sum]
    -- The lattice is open and `selfDualAddChar E` is locally constant.
    have h_phase : IsLocallyConstant fun d : n → 𝔸f E ↦ selfDualAddChar E (phase d) :=
      isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)
    filter_upwards [h_phase.eventually_eq x,
      (isOpen_stdLattice.preimage (continuous_sub_left x)).mem_nhds (by simp)] with d hd hd_mem
    rw [h_rho_eq d hd_mem, hd, h_rho_eq x (by simp)]

attribute [local semireducible] _root_.GRHReadable.New.Space.finitePart in
/-- The finite part is stable under ω(1, g) for finite adelic points g of the unitary group. -/
lemma omega_mem_finitePart (g : Gf E n) (hf : f ∈ V.finitePart) : V.ω (1, g) f ∈ V.finitePart := by
  induction hf using span_induction with
  | mem _ h_gen =>
    -- `ω (1, g)` turns `finHeisenbergOp z` into `finHeisenbergOp (g z)`, and `ω (1, g) vacElem` is
    -- a combination of generators `finHeisenbergOp (g y) vacElem` (`omega_vacElem_sum`).
    obtain ⟨z, rfl⟩ := h_gen
    have h_gen_mem (y : n → 𝔸f E) : V.finHeisenbergOp y V.vacElem ∈ V.finitePart :=
      subset_span ⟨y, rfl⟩
    rw [omega_finHeisenbergOp, omega_vacElem_sum]
    refine finHeisenbergOp_mem_finitePart _ (smul_mem _ _ ?_)
    exact finsum_induction (fun v : 𝒮 V ↦ v ∈ V.finitePart) (zero_mem _)
      (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂) fun q ↦ h_gen_mem _
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
  | smul c f₁ _ h₁ => simpa using smul_mem _ c h₁

end FinitePart

end New.Space

namespace New

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.NamedData
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsSchwartzBruhat end GRHReadable.New.IsSchwartzBruhat
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Data named by Schwartz–Bruhat functions: Heisenberg laws, transport, Weil action

Let S be a set of finite places disjoint from its conjugate S̄. A Schwartz–Bruhat function Ψ above S
names an operator `V.schrodingerOp S Ψ` on 𝒮(V). The box function names the projection P^S =
`New.Space.projOn` S. Its translates name Heisenberg translates ϱ(αy₊) P^S of it, with α the finite
idele of `New.WeilData`. Naming is compatible with products of data. For general g, Ψ is composed
with g_f⁻¹ and the vector also changes.

## Main definitions and results

* `New.Space.schrodingerOp`: sends ∑ c_y (translate of the indicator by y) to the operator ∑ c_y
  ϱ(αy₊) P^S, with y₊ the part of y above S ∪ S̄ and P^S = `New.Space.projOn` S.
* `New.Space.rho_schrodingerOp`: naming is equivariant for the Heisenberg operators of the parts of
  vectors above S ∪ S̄.
* `New.Space.dataInner_schrodingerOp`: the inner product of two named vectors factors.
* `New.Space.schrodingerOp_union`: for disjoint `S`, `T` with `S ∪ T` disjoint from its conjugate, a
  product of functions names the composite.
* `New.Space.omega_schrodingerOp`: for any `g`, `ω g (schrodingerOp Ψ f) = schrodingerOp (Ψ ∘ g_f⁻¹)
  u`, where `u` is `ω g` applied to the name of the box function composed with `g_f`, and `u` is
  fixed by `V.projOn S`.
* `New.Space.omega_schrodingerOp_of_mem_supportedOn`: `g` supported on `S ∪ S̄` acts by
  `Ψ ↦ Ψ ∘ g⁻¹`, times the conjugate of `New.chiAdelic` at the `S`-part of `det g`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.ϱ`: the Heisenberg operator of an adelic vector `y` on `𝒮 V`.
* `New.Space.projOn`: the operator P^S on 𝒮(V), the mean over y in Ô^n of the finite Heisenberg
  operators `New.Space.finHeisenbergOp` at the part of y above S ∪ S̄ (`S.conjClosure`).
* `New.localInner`: the integral of conj(Ψ) Ψ′ over the finite adelic vectors integral off S,
  normalised so that Ô^n has mass one.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Naming vectors by Schwartz–Bruhat functions at split places

Transfer from the Schrödinger model at a set S of finite places to the space 𝒮(V) of the Weil
representation. The Heisenberg group acts on functions above S by `New.schrodingerAct`. For S
disjoint from its conjugate, a Schwartz–Bruhat function above S (`New.IsSchwartzBruhat`) is a
combination of translates of the indicator `New.boxIndicator` of the vectors integral on S.

`New.idem` S is the idempotent of S in the finite adeles. `New.finVec` y is the adelic vector with
finite part αy and zero real part.
-/

namespace New.Space

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.stdLattice _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsSchwartzBruhat

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ Ψ' : (n → 𝔸f E) → ℂ}

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- `V.schrodingerOp S Ψ` is the operator `Ψ⊗` on `𝒮 V`: a combination of Heisenberg operators
composed with the projection `V.projOn S`, with chosen coefficients whose Schrödinger combination is
`Ψ`, when such coefficients exist. It commutes with every bounded operator `A` on `𝒮 V` that
commutes with `V.ϱ y` for all adelic vectors `y` with zero real part whose finite part is zero off
`S` and its conjugate. -/
lemma commute_schrodingerOp {A : 𝒮 V →L[ℂ] 𝒮 V}
    (h_comm : ∀ y : n → 𝔸 E, (∀ i : n, (y i).1 = 0) →
      (∀ i : n, ∀ w ∉ S.conjClosure, (y i).2 w = 0) → Commute A (V.ϱ y))
    (Ψ : (n → 𝔸f E) → ℂ) : Commute A (V.schrodingerOp S Ψ) := by
  -- The named operator is a combination of translations composed with a mean of translations,
  -- all by vectors supported above `S.conjClosure`.
  have h_shift (y : n → 𝔸f E) (f : 𝒮 V) :
      A (V.ϱ (finVec (idem S.conjClosure • y)) f) =
        V.ϱ (finVec (idem S.conjClosure • y)) (A f) := by
    refine DFunLike.congr_fun (h_comm _ (fun _ ↦ rfl) fun i w hw ↦ ?_).eq f
    simp [finVec, idem_of_notMem hw]
  have h_proj (f : 𝒮 V) : A (V.projOn S f) = V.projOn S (A f) := by
    have h_mean : A (V.projOn S f) = ∫ y : n → 𝔸f E in stdLattice E n,
        V.finHeisenbergOp (idem S.conjClosure • y) (A f) ∂latticeMeasure E n :=
      V.map_projOn A fun y _ ↦ by simp [finHeisenbergOp, h_shift]
    exact h_mean.trans (V.map_projOn (ContinuousLinearMap.id ℂ (𝒮 V)) fun _ _ ↦ rfl).symm
  ext f : 1
  simp [schrodingerOp, heisenbergCombination, Finsupp.sum, h_shift, h_proj]

attribute [local semireducible] _root_.GRHReadable.New.Space.schrodingerOp in
/-- For v in the Fock space and f in 𝒮(V), v⊗(Ψ⊗f) = Ψ⊗(v⊗f): the operators `New.Space.integrated` v
and `New.Space.schrodingerOp` S Ψ commute. -/
lemma integrated_schrodingerOp (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.integrated v (V.schrodingerOp S Ψ f) = V.schrodingerOp S Ψ (V.integrated v f) := by
  have h_comm : Commute (V.integrated v) (V.schrodingerOp S Ψ) := by
    refine V.commute_schrodingerOp (fun y hy_real _ ↦ ContinuousLinearMap.ext fun u ↦ ?_) Ψ
    exact (V.rho_integrated v u hy_real).symm
  exact DFunLike.congr_fun h_comm.eq f

/-! ### Naming is well defined when `S` is disjoint from its conjugate -/

end New.Space

/-!
## Names under changes of coordinates and products of data

Names on the vacuum are transported by a change of coordinates
(`New.CoordChange.map_schrodingerOp`).
-/

/-! ## The Weil action on names and names over disjoint sets of places -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Setup
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The data, standing hypotheses and amplitudes of the filling theorem

The data and the vocabulary of the filling theorem. The space is `V` = (`ϱ` hyperbolic
planes) ⊕ `X₀ ⊕ E z`, with `X₀` definite of rank `k = |κ|` and `h(z, z) = -N`. Its Gram matrix is
`New.Shape.Form.splitGram`, its indices are `New.Shape.BesselIndex`, and the frame
`New.Shape.besselFrame` is `(e₁, …, e_ϱ, z)`.

* `New.Filling`, `New.Filling.IsAdmissible`: the data with its size hypotheses, and the standing
  hypotheses.
* `New.Filling.G`, `New.Filling.GFin`, `New.Filling.ResidueGL`: `U(V)` over a ring, over the finite
  adeles in the lattice basis, and the product of `GL` over the residue fields of the chosen places.
* `New.Filling.ratToInf`, `New.Filling.ratToFin`, `New.Filling.reduction`: the maps to the infinite
  places (rescaled to `New.Shape.G₁`), to the finite adeles, and reduction.
* `New.Filling.termsOver`, `New.Filling.amplitude`, `New.Filling.amplitudeSum`: the rational terms
  over a block `(c, s, c')`, made of two classes and an element of `ResidueGL`; the amplitude of a
  term; and the sum of the amplitudes over a set `T` of terms. Divided by `unipotentCovolume`, this
  sum is the contribution of `T` to the block. Integrals over the quotients of G_∞ by the groups
  `classUnipotent c` are written with the cutoffs `classCutoff c`.
* `New.Filling.Agrees`, `New.Filling.IsStable`, `New.Filling.termsOfLink`: the elements of
  `ResidueGL` that respect the unipotent character, the stable sets of terms, and the terms of
  nonzero discriminant with a given link.

Letters in the docstrings: 𝖴 = `New.Shape.Form.besselU` is the unipotent group,
𝖴⁰ = `New.Shape.Form.besselU0` is its subgroup fixing the frame, and H is `U(X₀)`. The group
`New.Shape.Form.besselS` is generated by 𝖴 and H. G_∞ is the product of copies of `New.Shape.G₁`
over the infinite places. K = `latticeStabilizer`, K(M) = `principalLevel`, h_c = `classRep c`,
Λ = `frameScaleProd`, and f_0, …, f_ϱ is the frame.

Notions from other files:
* `New.Shape`: the number ϱ, the index set κ of X₀ and one index k₀ in κ; k = |κ| and n = ϱ + 1.
* `New.BesselSystem`: for the real number b, two continuous functions W (`FullOrCut.full`) and W♭
  (`FullOrCut.cut`) from G₁ to ℂ^I, I a finite index set, that satisfy bounds in b and in a positive
  constant `deg`; they are Bessel functions of an irreducible representation of U(k) on ℂ^I.
* `New.frameDisc`: for Z of size ϱ+1 with leading minors D_l, the quantity |D_{ϱ+1}|² − N²|D_ϱ|²,
  where |x|² means x x̄.
-/

noncomputable section

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Set _root_.Set _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Complex _root_.Valued

namespace New

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

export Core (numInfPlaces)

attribute [scoped simp] N_prime levelPrime_prime_and_ne

/-! ### Groups, classes and reduction -/

variable (side : FullOrCut)

/-! ### Scales at the infinite places, and constants -/

/-- For a rational γ, the element |D_{ϱ+1}|² − N²|D_ϱ|² of E formed from the last two leading
minors of Z(γ). -/
abbrev termDisc (γ : S.G E) : E := frameDisc ↑S.N (S.frameProducts γ)

/-! ### The maps between the groups, and terms -/

/-! ### Boxes, Bessel kernels, dimensions and second moments -/

/-! ### The standing hypotheses -/

/-! ### Discreteness, cutoffs and amplitudes -/

/-! ### Scales, Gram matrices and the covolume -/

/-! ### The level as a unit, and conditions on reductions and on sets of terms -/

/-- For u in the finite adelic unitary group, the number ψ_f(−σ(u)/(Mϖ)), where σ(u) sums the
entries just above the diagonal in the frame block of u. -/
def unipotentChar (u : S.GFin) : ℂ := S.selfDualChar (S.ideleM⁻¹.val * simpleRootSum u)

end Filling

end New

end
end GRHReadable
end


