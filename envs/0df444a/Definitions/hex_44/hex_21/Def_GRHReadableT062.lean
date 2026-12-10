-- Prove2me | Definitions.hex_44.hex_21.Def_GRHReadableT062
-- name    : GRHReadableT062
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:20:42.842347+00:00
-- url     : https://prove2.me/theorems/442192ea-6311-5f70-a2f1-d36595e3beb3
-- title:
--   Definitions bundle GRHReadableT062 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 85 declarations of that development: 9 definitions, 1 inductive type or structure, 1 instance and 74 theorems. The definitions and types are `GRHReadable.New.CMLattice.halvingPoint`, `GRHReadable.New.Filling.finAdeleMatrix`, `GRHReadable.New.FrobeniusDatum`, `GRHReadable.New.Space.IsModerate`, `GRHReadable.New.Space.IsRapid`, `GRHReadable.New.Space.petersson`, `GRHReadable.New.idelesPowAt`, `GRHReadable.New.kummerChar`, `GRHReadable.New.mostFrobenii`, `GRHReadable.New.powMinor`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Reduction.FiniteVolume`, `Lib.Adelic.Reduction.FirstMinimumShortBases`, `Lib.Adelic.Reduction.MinkowskiTheorems`, `Lib.CM.Integrality.IntegralSections`, `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.ClassField.Global.ArtinMap`, `Lib.ClassField.Global.ArtinReciprocity`, `Lib.ClassField.Global.ExistenceTheorem`, `Lib.ClassField.Global.NormTheorems`, `Lib.ClassField.Places.DecompositionCompletion`, `Lib.GaloisRep.KillingPolynomials`, `Lib.GaloisRep.Main.Defs`, `Lib.PadicHodge.Kisin.PeriodMatrixBasis`, `Lib.PadicHodge.RadiusLemma`, `Lib.Weil.Construction.ProductsAndTransport`, `Lib.Weil.MixedModel.IsotropicSplitting`, `New.Spanning.RemainingTerms.SiegelLemma`.
--
--   **Imports.** It imports the bundles `GRHReadableT044`, `GRHReadableT045`, `GRHReadableT046`, `GRHReadableT047` and `GRHReadableT048` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT084`, `GRHReadableT088`, `GRHReadableT089` and `GRHReadableT090`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_f3.hex_db.Def_GRHReadableT044
import Definitions.hex_86.hex_4e.Def_GRHReadableT045
import Definitions.hex_2b.hex_8e.Def_GRHReadableT046
import Definitions.hex_94.hex_34.Def_GRHReadableT047
import Definitions.hex_28.hex_83.Def_GRHReadableT048

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.MinkowskiTheorems
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic Minkowski theorems and counts of rational points in boxes

This file proves Minkowski's first theorem and the upper bound in his second theorem over the
adeles, for the lattice attached to `y : GL n (𝔸 E)`. This lattice consists of the rational vectors
`ξ` with `y⁻¹ ξ` integral at the finite places, measured by `y⁻¹ ξ` at the infinite places. Here
`New.𝔸 E` is `ℂ ^ f × 𝔸f E` with `f = New.Core.numInfPlaces E`; here `[CMType E]` makes `E` a number
field whose infinite places are all complex, each place `w` with a chosen embedding `Φ w : E → ℂ`.
`New.toAdele` is the diagonal embedding, `New.ideleAbs` the adelic absolute value and `New.Ô` the
ring of integral finite adeles, and the unit box is `ball 0 1 ×ˢ Ô E` (sup norm) in each coordinate.

## Main definitions and results

* `New.minkowski_first`: a lower bound for the number of rational `ξ` with `y⁻¹ ξ` in the unit box.
* `New.Core.twoAtInfinity`, `New.Core.dyadicDiag`, `New.Core.profileBases`: the idele that is `2` at
  infinity, the diagonal matrices `D` of its powers, and the rational bases `Y` with `y⁻¹ Y D⁻¹` in
  a given set.
* `New.Core.frameLattice`, `New.Core.frameLength`: the lattice of `y` and the Euclidean length of
  `y⁻¹ ξ` at infinity.
* `New.Core.minkowski_second_theorem`: the second theorem. The lattice contains a basis of `E ^ n`
  for which `|det y|` times the product of the `2 f`-th powers of the lengths is bounded in terms of
  `f`, `n` and the discriminant. The proof takes successive minima and applies the first theorem to
  a box without nonzero lattice vectors.
* `New.exists_basis_frameLength_le_two_zpow`: a bound of the same kind, with a larger constant, for
  the lengths rounded up to powers `2 ^ x j`.
* `New.Core.encard_le_of_dyadic_box`: at most `C * 4 ^ (f * ∑ i, (x i)⁺)` rational vectors `ξ` have
  the vector of the `twoAtInfinity E ^ (-x i) * ξ i` in a given compact set.
* `New.Core.exists_eq_zero_of_zpow_mul_mem`: for a compact set `B` of adeles and all large `m`, no
  nonzero `a` in `E` has `twoAtInfinity E ^ m * a` in `B`.

Notions from other files:
* `New.ratVectors`: the image of `E ^ n` in `𝔸 E ^ n` under the diagonal embedding, as an additive
  subgroup.

## Relation to the literature

Part of a known result: Reduction theory, here the adelic Minkowski theorems. For Mahler-Godement
compactness and finite covolume see `Lib.Adelic.Reduction.FiniteVolume`.
-/

noncomputable section

/-! ## Minkowski's first theorem with multiplicity -/

/-! ## Minkowski's second theorem and counts of rational points in boxes -/

section MinkowskiSecond

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Prod _root_.Complex _root_.Int _root_.Finset.Int _root_.GRHReadable.Matrix _root_.Matrix _root_.Int.Matrix _root_.Real _root_.GRHReadable.Function _root_.Function _root_.Metric

namespace New.Core

variable (E : Type _) [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]

/-! ### Isometries, determinants and powers of two at infinity -/

variable {E}

/-! ### Successive minima -/

/-- The volume bound from a box without nonzero lattice vectors. Let the numbers `α j > 0` increase
with the weight `wt j`. Suppose that every rational `c` in `frameLattice g` (that is, with `g⁻¹ c`
integral at the finite places) has length `frameLength g c` (the Euclidean norm of `g⁻¹ c` at
infinity) at least `α j` whenever `j` has the largest weight among the indices with `c j ≠ 0`. Then
`|det g| * ∏ j, α j ^ (2 f) ≤ (2 f n rd) ^ (f n)`, where `|det g|` is the adelic absolute value,
`f` the number of infinite places, `n` stands for `card n` and `rd` is the root discriminant. -/
lemma ideleAbs_det_mul_prod_le_of_le_frameLength (g : GL n (𝔸 E)) {ι : Type*} [LinearOrder ι]
    (wt : n → ι) {α : n → ℝ} (α_pos : ∀ j : n, 0 < α j)
    (α_mono : ∀ l j : n, wt l ≤ wt j → α l ≤ α j)
    (h_long : ∀ c ∈ frameLattice g, ∀ j : n, c j ≠ 0 → (∀ k : n, c k ≠ 0 → wt k ≤ wt j) →
      α j ≤ frameLength g c) :
    ideleAbs g.det * ∏ j : n, α j ^ (2 * numInfPlaces E) ≤
      (2 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
        (numInfPlaces E * Fintype.card n) := by
  -- Orthonormalise the columns of `g⁻¹` in the order of `wt` at each infinite place. The box of
  -- radii `α j / √(f n)` in these bases holds no nonzero lattice vector, so Minkowski's first
  -- theorem bounds its volume.
  obtain _ | _ := isEmpty_or_nonempty n
  · simp [univ_eq_empty, ideleAbs]
  let g_fin : GL n (𝔸f E) := g.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
  have h_gram (w : InfinitePlace E) : ∃ b : GL n ℂ, b.val.BlockTriangular wt ∧
      ((g.map (evalInf w))⁻¹.val * b.val)ᴴ * ((g.map (evalInf w))⁻¹.val * b.val) = 1 :=
    exists_orthonormal_mul wt ⟨_, (g.map (evalInf w))⁻¹.inv_val⟩
  choose b b_tri b_orth using h_gram
  let R : ℝ := √(numInfPlaces E * card n)
  have R_pos : 0 < R := by simp [R, Fintype.card_pos]
  have R_sq : R ^ 2 = numInfPlaces E * card n := sq_sqrt (by positivity)
  let D : GL n ℂ := diagGL fun l ↦ .mk0 (α l / R : ℝ) (by simp [(α_pos l).ne', R_pos.ne'])
  let box : GL n (𝔸 E) := mkAdelicGL (fun w ↦ b w * D, g_fin)
  have box_empty (c : n → E) (hc : ∀ i : n, (box⁻¹.val *ᵥ toAdele ∘ c) i ∈ ball 0 1 ×ˢ Ô E) :
      c = 0 := by
    by_contra c_ne
    have c_box (w : InfinitePlace E) (l : n) :
        ‖((b w)⁻¹.val *ᵥ fun k ↦ Φ w (c k)) l‖ < α l / R := by
      have h_scale : ((box⁻¹.val *ᵥ toAdele ∘ c) l).1 w =
          (R / α l : ℝ) * ((b w)⁻¹.val *ᵥ fun k ↦ Φ w (c k)) l := by
        simp [box, D, ← map_inv, mkAdelicGL, mulVec, dotProduct, fst_sum, mul_sum, mul_assoc,
          -coe_units_inv]
      have h_ball : ‖((box⁻¹.val *ᵥ toAdele ∘ c) l).1 w‖ < 1 :=
        (norm_le_pi_norm _ w).trans_lt (mem_ball_zero_iff.1 (hc l).1)
      rwa [h_scale, norm_mul, Complex.norm_of_nonneg (div_pos R_pos (α_pos l)).le,
        ← lt_inv_mul_iff₀ (div_pos R_pos (α_pos l)), mul_one, inv_div] at h_ball
    have c_mem : c ∈ frameLattice g := fun i ↦ by
      simpa [box, g_fin, ← map_inv, mkAdelicGL, mulVec, dotProduct, snd_sum, -coe_units_inv]
        using (hc i).2
    -- If `j` is the last index with `c j ≠ 0`, then `c` would be shorter than `α j`.
    obtain ⟨j, hj, j_last⟩ : ∃ j : n, c j ≠ 0 ∧ ∀ k : n, c k ≠ 0 → wt k ≤ wt j :=
      c.support.exists_max_image wt Subtype.finite (by simpa using c_ne)
    have c_short : frameLength g c ^ 2 < α j ^ 2 :=
      calc frameLength g c ^ 2 < numInfPlaces E * card n * (α j / R) ^ 2 :=
            frameLength_sq_lt_of_blockTriangular g b_tri b_orth j_last (div_pos (α_pos j) R_pos)
              fun w l hl ↦ (c_box w l).trans_le (by grw [α_mono l j hl])
        _ = α j ^ 2 := by rw [← R_sq, div_pow, mul_div_cancel₀ _ (pow_pos R_pos 2).ne']
    exact (h_long c c_mem j hj j_last).not_gt (lt_of_pow_lt_pow_left₀ 2 (α_pos j).le c_short)
  have box_le : ideleAbs box.det ≤ ((2 * rootDiscr E) ^ numInfPlaces E) ^ card n :=
    le_of_not_gt fun h_large ↦
      have ⟨c, hc, c_ne⟩ := exists_ne_zero_inv_mulVec_mem box h_large
      c_ne (box_empty c hc)
  have det_D : (numInfPlaces E * card n) ^ card n * ‖D.val.det‖ ^ 2 = ∏ j : n, α j ^ 2 := by
    simp [D, ← R_sq, prod_pow, div_pow, abs_of_pos (α_pos _), abs_of_pos R_pos, ← pow_mul, field,
      mul_comm]
  calc ideleAbs g.det * ∏ j : n, α j ^ (2 * numInfPlaces E)
      = (numInfPlaces E * card n) ^ (numInfPlaces E * card n) * ideleAbs box.det :=
        ideleAbs_det_mul_prod_eq g D b_orth det_D
    _ ≤ (numInfPlaces E * card n) ^ (numInfPlaces E * card n) *
          ((2 * rootDiscr E) ^ numInfPlaces E) ^ card n := by gcongr
    _ = (2 * (numInfPlaces E * card n) * rootDiscr E) ^ (numInfPlaces E * card n) := by ring

/-- Minkowski's second theorem over `E`. For `z` in `GL n (𝔸 E)` the lattice `frameLattice z`, of
the rational `ξ` with `z⁻¹ ξ` integral at the finite places, contains a basis `y 0, …, y (n - 1)`
of `E ^ n`, ordered by length, with `|det z| * ∏ j, ‖y j‖ ^ (2 f) ≤ (2 f n rd) ^ (f n)`. Here
`‖ξ‖ = frameLength z ξ` is the Euclidean norm of `z⁻¹ ξ` at all infinite places together, `f` is
the number of infinite places, `n` stands for `card n`, `rd` is the root discriminant and
`|det z|` the adelic absolute value. Only the upper bound of the theorem is proved. -/
theorem minkowski_second_theorem (z : GL n (𝔸 E)) :
    ∃ y : Fin (Fintype.card n) → n → E,
      LinearIndependent E y ∧
      (∀ j : Fin (Fintype.card n), y j ∈ frameLattice z) ∧
      (Monotone fun j : Fin (Fintype.card n) ↦ frameLength z (y j)) ∧
      ideleAbs z.det * ∏ j : Fin (Fintype.card n), frameLength z (y j) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by
  -- Choose the `y j` in turn, each of least length outside the span of the earlier ones.
  obtain ⟨y, hy_mem, hy_indep, hy_least⟩ : ∃ y : Fin (card n) → n → E,
      (∀ j : Fin (card n), y j ∈ frameLattice z) ∧ LinearIndependent E y ∧
        ∀ j : Fin (card n), ∀ v ∈ frameLattice z, v ∉ Submodule.span E (y '' Set.Iio j) →
          frameLength z (y j) ≤ frameLength z v :=
    exists_successive_minima (span_frameLattice z) (frameLength z)
      (finite_frameLattice_of_frameLength_le z) (Module.finrank_fintype_fun_eq_card E).ge
  have h_mono : Monotone fun j : Fin (card n) ↦ frameLength z (y j) := fun i j hij ↦
    hy_least i (y j) (hy_mem j) (hy_indep.notMem_span_image (by simpa using hij))
  refine ⟨y, hy_indep, hy_mem, h_mono, ?_⟩
  -- Pass to coordinates in this basis: `Y` has the columns `y (e a)`, and `g = Y⁻¹ z`.
  let e : n ≃ Fin (card n) := equivFin n
  obtain ⟨Y, hY⟩ : IsUnit (of fun i a : n ↦ y (e a) i) :=
    Matrix.linearIndependent_cols_iff_isUnit.1 (hy_indep.comp e e.injective)
  let g : GL n (𝔸 E) := (GeneralLinearGroup.map toAdele Y)⁻¹ * z
  have h_map (c : n → E) : toAdele ∘ (Y.val *ᵥ c) = Y.val.map toAdele *ᵥ toAdele ∘ c :=
    funext fun i ↦ RingHom.map_mulVec toAdele Y.val c i
  have h_coord (c : n → E) : g⁻¹.val *ᵥ toAdele ∘ c = z⁻¹.val *ᵥ toAdele ∘ (Y.val *ᵥ c) := by
    simp [g, h_map]
  have h_abs : ideleAbs z.det = ideleAbs g.det := by simp [g]
  rw [h_abs, ← e.prod_comp]
  refine ideleAbs_det_mul_prod_le_of_le_frameLength g e
    (fun a ↦ frameLength_pos z (hy_indep.ne_zero (e a))) (fun _ _ h_le ↦ h_mono h_le)
    fun c hc j hj j_last ↦ ?_
  -- The lattice vector `Y c` lies outside the span of the `y i` with `i < e j`, as `c j ≠ 0`.
  have h_mem : Y.val *ᵥ c ∈ frameLattice z := by
    simpa only [frameLattice, Set.mem_ofPred_eq, h_coord] using hc
  have h_out : Y.val *ᵥ c ∉ Submodule.span E (y '' Set.Iio (e j)) := by
    have h_earlier : ∑ k ∈ univ.erase j, c k • y (e k) ∈ Submodule.span E (y '' Set.Iio (e j)) := by
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      obtain h_zero | h_ne := eq_or_ne (c k) 0
      · simp [h_zero]
      have h_lt : e k < e j := (j_last k h_ne).lt_of_ne (by simpa using hk)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e k, h_lt, rfl⟩)
    have h_sum : Y.val *ᵥ c = c j • y (e j) + ∑ k ∈ univ.erase j, c k • y (e k) := by
      rw [add_sum_erase _ (fun k ↦ c k • y (e k)) (mem_univ j)]
      ext i
      simp [hY, mulVec, dotProduct, mul_comm]
    rw [h_sum, Submodule.add_mem_iff_left _ h_earlier, Submodule.smul_mem_iff _ hj]
    exact hy_indep.notMem_span_image (by simp)
  simpa only [frameLength, h_coord] using hy_least (e j) _ h_mem h_out

/-- Minkowski's second theorem with dyadic bounds. For `y` in `GL n (𝔸 E)` there are an invertible
matrix `Y` over `E` and integers `x j` such that each row `Y j` lies in `frameLattice y` (the
vectors `ξ ∈ Eⁿ` with `y⁻¹ ξ` integral at all finite places) and has `frameLength` at most
`2 ^ x j`, and `|det y| * (2 ^ (2 f)) ^ ∑ j, x j ≤ (8 f n rd) ^ (f n)`. Here `frameLength y ξ` is
the Euclidean norm of the coordinates of `y⁻¹ ξ` at all infinite places together, `f` is the number
of infinite places, `n` stands for `card n`, `rd` is the root discriminant and `|det y|` is the
adelic absolute value. -/
theorem _root_.GRHReadable.New.exists_basis_frameLength_le_two_zpow (y : GL n (𝔸 E)) :
    ∃ (Y : Matrix n n E) (x : n → ℤ),
      Y.det ≠ 0 ∧
      (∀ j : n, Y j ∈ frameLattice y) ∧
      (∀ j : n, frameLength y (Y j) ≤ 2 ^ x j) ∧
      ideleAbs y.det * (2 ^ (2 * numInfPlaces E)) ^ ∑ j : n, x j ≤
        (8 * (numInfPlaces E * Fintype.card n) * rootDiscr E) ^
          (numInfPlaces E * Fintype.card n) := by
  -- Round the lengths of the basis of `minkowski_second_theorem` up to powers of `2`; this
  -- at most doubles each of them.
  obtain ⟨v, h_indep, h_mem, -, h_prod⟩ := minkowski_second_theorem y
  let e : n ≃ Fin (card n) := equivFin n
  let len (j : n) : ℝ := frameLength y (v (e j))
  have len_pos (j : n) : 0 < len j := frameLength_pos y (h_indep.ne_zero (e j))
  have pow_le (j : n) : (2 : ℝ) ^ clog 2 (len j) ≤ 2 * len j := by
    have h_lt : (2 : ℝ) ^ (clog 2 (len j) - 1) < len j :=
      mod_cast zpow_pred_clog_lt_self one_lt_two (len_pos j)
    rw [zpow_sub_one₀ two_ne_zero] at h_lt
    linarith
  have h_det : det (of fun j ↦ v (e j)) ≠ 0 := ((isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (h_indep.comp e e.injective))).ne_zero
  refine ⟨of fun j ↦ v (e j), fun j ↦ clog 2 (len j), h_det, fun j ↦ h_mem (e j),
    fun j ↦ mod_cast self_le_zpow_clog one_lt_two (len j), ?_⟩
  set f : ℕ := numInfPlaces E
  calc ideleAbs y.det * (2 ^ (2 * f)) ^ ∑ j : n, clog 2 (len j)
      = ideleAbs y.det * ∏ j : n, ((2 : ℝ) ^ clog 2 (len j)) ^ (2 * f) := by
        rw [prod_pow, ← DiscreteSeries.zpow_sum_of_ne_zero two_ne_zero, ← zpow_natCast,
          ← zpow_natCast, zpow_comm]
    _ ≤ ideleAbs y.det * ∏ j : n, (2 * len j) ^ (2 * f) := by
        gcongr with j
        exacts [ideleAbs_pos.le, pow_le j]
    _ = 4 ^ (f * card n) * (ideleAbs y.det * ∏ j, frameLength y (v j) ^ (2 * f)) := by
        simp only [mul_pow, prod_mul_distrib, prod_const, card_univ, len, ← e.prod_comp]
        rw [pow_mul 2, ← pow_mul]
        ring
    _ ≤ 4 ^ (f * card n) * (2 * (f * card n) * rootDiscr E) ^ (f * card n) := by gcongr
    _ = (8 * (f * card n) * rootDiscr E) ^ (f * card n) := by rw [← mul_pow]; ring

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

/-! ### Counting rational points -/

end New.Core

end MinkowskiSecond

/-! ## Rational elements scaled into a compact set of adeles -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FiniteVolume
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic reduction theory, Mahler's criterion and finite volume of the arithmetic quotient

This file develops reduction theory for `GL_n` over the adeles: every adelic frame `y` has a
rational basis `Y` such that `y⁻¹ Y` lies in one fixed compact set after its columns are scaled by
powers of `2` at the infinite places. For a hermitian space `V` (`New.Space`), a weighted Haar
measure on the adelic unitary group `G` computes integrals over `[G] = V.Γ \ G`.

## Main definitions and results

* `New.Core.exists_isCompact_profileBases`: one compact set `M` bounds a reduced basis at every `y`.
* `New.exists_isBoundedDualBasis`: Mahler's criterion for frames of forms that may vary. The
  criterion for the unitary group of one space is `New.Space.mahler_criterion` in
  `Lib.Adelic.Reduction.DefiniteClassSums`.
* `New.Space.quotMeasure`: for a space `V` with rational points `New.Space.Γ`, the measure
  `Subgroup.quotMeasure` on `G` for counting measure on `Γ`. It integrates `Γ`-invariant functions
  over `[G] = Γ \ G`.
* `New.Space.lintegral_encard_ne_top`: the count of rational `n × t` matrices is integrable over
  `V.Γ \ G` if `2 t < n`.
* `New.Space.isFiniteMeasure_quotMeasure`: finite volume, the case `t = 0`.

Notions from other files:
* `New.𝔸`: the ring `ℂ ^ f × 𝔸_f`, one copy of `ℂ` for each infinite place of `E` times the finite
  adeles. It is the adele ring of `E` when `E` is totally complex; `New.toAdele` embeds `E` in it.
* `New.ideleAbs`: the module (adelic absolute value) of an idele.
* `New.Core.twoAtInfinity`: the idele of `E` that is `2` at all infinite places and `1` at the
  finite places.
* `New.Core.profileBases M x y`: the `Y` in `GL_n(E)` with `y⁻¹ Y (D x)⁻¹ ∈ M`, where
  `D x = New.Core.dyadicDiag x` is diagonal with entries `twoAtInfinity E ^ x i`. The integer vector
  `x` is called the profile of such a basis.
* `New.Space`: a matrix `J` over `E` and a point `x` in `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at
  the infinite places, for signs `s`, and `1` at the finite places.

## Relation to the literature

Known results: reduction theory for adele groups (the compactness criterion of Mahler and Godement,
finite covolume) and Weil's convergence criterion. Finite volume is proved here only for unitary
groups over CM fields, by counting reduced bases, and Weil's criterion only when twice the number of
vectors is below the rank. The adelic Minkowski theorems come from
`Lib.Adelic.Reduction.MinkowskiTheorems`, with crude explicit constants. Source: A. Borel, Some
finiteness properties of adele groups over number fields, Publ. IHES 16 (1963), 4.5-5.8; A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), Prop. 8;
Bombieri-Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

For the adelic points of unitary groups and their Haar measures, see
`Lib.Adelic.Unitary.WeakApproximation`.
-/

/-! ## Reduced rational bases in a compact set of adelic matrices -/

section CompactBases

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set

namespace New.Core

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `M` and `K` be compact. There is a compact set `B` of adeles such that, whenever the Gram
matrix `yᴴ J y` lies in `K` and `Y` is a rational basis with `y⁻¹ Y (dyadicDiag x)⁻¹ ∈ M` (that is,
`Y ∈ profileBases M x y`), every entry `(Yᴴ J Y) i j`, divided by `2 ^ (x i + x j)` at the infinite
places, lies in `B`. Here `dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places
and `1` at the finite places, and `toAdele` embeds `E` in its adeles. -/
lemma exists_compact_gram_entry {M : Set (GL n (𝔸 E))} {K : Set (Matrix n n (𝔸 E))}
    (hM : IsCompact M) (hK : IsCompact K) :
    ∃ B : Set (𝔸 E), IsCompact B ∧
      ∀ {J : Matrix n n E} {y : GL n (𝔸 E)} {x : n → ℤ} {Y : GL n E},
        y.valᴴ * J.map toAdele * y.val ∈ K → Y ∈ profileBases M x y → ∀ i j : n,
          (twoAtInfinity E ^ (-(x i + x j))).val * toAdele ((Y.valᴴ * J * Y.val) i j) ∈ B := by
  -- Take for `B` the set of all entries of the matrices `Aᴴ * C * A` with `A ∈ M` and `C ∈ K`.
  let entry (i j : n) : GL n (𝔸 E) × Matrix n n (𝔸 E) → 𝔸 E :=
    fun (A, C) ↦ (A.valᴴ * C * A.val) i j
  refine ⟨⋃ (i : n) (j : n), entry i j '' M ×ˢ K,
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ (hM.prod hK).image_of_continuous _,
    fun {J y x Y} hy hY i j ↦ ?_⟩
  let A : GL n (𝔸 E) := y⁻¹ * Y.map toAdele * (dyadicDiag x)⁻¹
  let C : Matrix n n (𝔸 E) := y.valᴴ * J.map toAdele * y.val
  refine mem_iUnion₂.2 ⟨i, j, (A, C), ⟨hY, hy⟩, ?_⟩
  -- In `Aᴴ * C * A` the factors `y` cancel.
  have h_cancel : A.valᴴ * C * A.val = (dyadicDiag x : GL n (𝔸 E))⁻¹.valᴴ *
      ((Y.map toAdele).valᴴ * J.map toAdele * (Y.map toAdele).val) * (dyadicDiag x)⁻¹.val :=
    gram_mul_of_gram_eq (gram_mul_of_gram_eq (gram_inv_of_gram_eq rfl) rfl) rfl
  -- The two copies of `(dyadicDiag x)⁻¹` scale the `(i, j)` entry; compare place by place.
  change (A.valᴴ * C * A.val) i j = _
  rw [h_cancel]
  ext <;>
    simp [dyadicDiag, twoAtInfinity, field, zpow_add₀, ← map_zpow, ← map_inv, ← Matrix.map_mul]

variable (E n) in
/-- For a CM field `E`, there are a compact set `M` of invertible adelic matrices and an integer `c`
such that every `y` in `GL n (𝔸 E)` has a profile `x : n → ℤ` and a rational basis `Y` with
`y⁻¹ Y (dyadicDiag x)⁻¹ ∈ M` (that is, `Y ∈ profileBases M x y`), where `dyadicDiag x` is diagonal
with entries `2 ^ x i` at the infinite places and `1` at the finite places. Moreover `∑ i, x i ≤ c`
whenever `ideleAbs y.det ≥ 1`. -/
lemma exists_isCompact_profileBases :
    ∃ (M : Set (GL n (𝔸 E))) (c : ℤ), IsCompact M ∧
      ∀ y : GL n (𝔸 E), ∃ x : n → ℤ, ∃ Y ∈ profileBases M x y,
        1 ≤ ideleAbs y.det → ∑ i : n, x i ≤ c := by
  -- Take the reduced basis of `exists_basis_frameLength_le_two_zpow` and let `C ≥ 1` bound the
  -- constant there. The matrix `y⁻¹ * Yᵀ * (dyadicDiag x)⁻¹` has entries in the unit box and
  -- determinant of module at least `C⁻¹`, so it stays in the compact set of
  -- `isCompact_setOf_le_ideleAbs_det`.
  let C : ℝ := max ((8 * (numInfPlaces E * Fintype.card n) * NumberField.rootDiscr E) ^
    (numInfPlaces E * Fintype.card n)) 1
  let M : Set (GL n (𝔸 E)) :=
    {A | A.val ∈ (Metric.closedBall 0 1 ×ˢ Ô E : Set (𝔸 E)).matrix ∧ C⁻¹ ≤ ideleAbs A.det}
  refine ⟨M, Int.log (2 ^ (2 * numInfPlaces E)) C,
    isCompact_setOf_le_ideleAbs_det isCompact_closedBall_prod_integral.matrix (by positivity),
    fun y ↦ ?_⟩
  obtain ⟨Y, x, hdet, h_integral, h_length, hvol⟩ := exists_basis_frameLength_le_two_zpow y
  replace hvol : ideleAbs y.det * (2 ^ (2 * numInfPlaces E)) ^ ∑ i, x i ≤ C :=
    hvol.trans (le_max_left _ 1)
  let Z : GL n E := .mk'' Yᵀ (by simpa using hdet)
  refine ⟨x, Z, ⟨fun i j ↦ ?_, ?_⟩, fun hy ↦ ?_⟩
  · -- A single coordinate is at most the Euclidean length.
    have h_coord (w : NumberField.InfinitePlace E) :
        ‖((y⁻¹.val *ᵥ toAdele ∘ Y j) i).1 w‖ ≤ 2 ^ x j :=
      (norm_apply_le_frameLength y (Y j) w i).trans (h_length j)
    have h_entry : (y⁻¹ * Z.map toAdele * (dyadicDiag x)⁻¹).val i j =
        (y⁻¹.val *ᵥ toAdele ∘ Y j) i * (twoAtInfinity E ^ (-x j)).val := by
      change _ = (y⁻¹.val * Yᵀ.map toAdele) i j * _
      simp [Z, dyadicDiag, ← map_inv]
    simpa [h_entry, pi_norm_le_iff_of_nonneg, twoAtInfinity, field, ← map_zpow, ← map_inv]
      using And.intro h_coord (h_integral j i)
  · -- The determinant of the rational matrix `Z` has module `1` by the product formula.
    have h_det : ideleAbs (y⁻¹ * Z.map toAdele * (dyadicDiag x)⁻¹).det =
        (ideleAbs y.det * (2 ^ (2 * numInfPlaces E)) ^ ∑ i, x i)⁻¹ := by
      simp [field, ideleAbs_det_dyadicDiag]
    rw [h_det]
    exact inv_anti₀ (mul_pos (by simp) (by positivity)) hvol
  · have h_pow : ((2 ^ (2 * numInfPlaces E) : ℕ) : ℝ) ^ ∑ i, x i ≤ C :=
      hvol.trans' (by simpa [field] using hy)
    exact (Int.zpow_le_iff_le_log (by simp [one_lt_pow₀]) (by positivity)).1 h_pow

end New.Core

end CompactBases

/-!
## Mahler's criterion for frames of varying forms

Let an adelic frame `y` of a rational form `J` have its Gram matrix in a compact set. Take the
basis dual to a reduced basis at `y` (`New.Core.exists_isCompact_profileBases`), with some of its
columns set to zero. This matrix is bounded at `y` and has one of finitely many Gram matrices
(`New.exists_isBoundedDualBasis`).
-/

/-!
## Haar measure on the adelic unitary group and integration over [G]

The `volume` on the adelic unitary group `New.G` is a Haar measure: `G` is a product whose first
factor `GInf` carries a product (pi) Haar measure, and `volume` on `G` is the product measure.
-/

/-! ## Finite volume of [G] and integrability of counts of rational matrices -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Core _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Fintype _root_.GRHReadable.Function _root_.Function

section

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- For a compact set `B` of adelic matrices there is a finite constant `C` such that, for all
`x : n → ℤ`, at most `C * (2 ^ numInfPlaces E) ^ ∑ i, ∑ j, (x i + x j)₊` hermitian matrices `T`
over `E` land in `B` when `T i j` is scaled by `2 ^ (-(x i + x j))` at the infinite places. Here
`numInfPlaces E` is the number of infinite places, and `twoAtInfinity E` is the idele that is `2`
at these places and `1` at the finite ones. -/
lemma Core.encard_hermitian_le {B : Set (Matrix n n (𝔸 E))} (hB : IsCompact B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : n → ℤ,
      {T : Matrix n n E | Tᴴ = T ∧
          (of fun i j : n ↦ ↑(twoAtInfinity E ^ (-(x i + x j))) * toAdele (T i j)) ∈ B}.encard ≤
        C * ENNReal.ofReal ((2 ^ numInfPlaces E) ^ ∑ i : n, ∑ j : n, (x i + x j).toNat) := by
  -- For `θ ≠ star θ` the map `(S, T) ↦ S + θ • T` is injective on pairs of hermitian matrices, so
  -- the square of the count is at most a count of arbitrary matrices that scale into `B + θ • B`.
  open _root_.Pointwise in
  obtain ⟨θ, hθ⟩ : ∃ θ : E, IsUnit (θ - star θ) := exists_isUnit_sub_star
  let B' : Set (n × n → 𝔸 E) := vec '' (B + toAdele θ • B)
  have hB' : IsCompact B' := (hB.add (hB.smul (toAdele θ))).image_of_continuous vec
    (by fun_prop [vec])
  obtain ⟨C₀, hC₀, h_count⟩ := encard_le_of_dyadic_box hB'
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0∞, C ^ (2 : ℝ) = C₀ := rpow_left_surjective two_ne_zero C₀
  refine ⟨C, fun h_top ↦ hC₀ (by simp [← hC, h_top]), fun x ↦ ?_⟩
  let H : Set (Matrix n n E) := {T | Tᴴ = T ∧
    (of fun i j : n ↦ ↑(twoAtInfinity E ^ (-(x i + x j))) * toAdele (T i j)) ∈ B}
  suffices h_sq : ((H ×ˢ H).encard : ℝ≥0∞) ≤
      C₀ * ENNReal.ofReal (((2 ^ numInfPlaces E) ^ ∑ p : n × n, (x p.1 + x p.2).toNat) ^ 2) by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
    simpa [H, ← hC, encard_prod, sq, mul_pow, sum_prod_type, ← pow_mul, mul_mul_mul_comm] using h_sq
  refine h_count (fun (i, j) ↦ x i + x j) (fun (S, T) ↦ (S + θ • T).vec) ?_ ?_
  · rintro ⟨S, T⟩ ⟨⟨hS, -⟩, hT, -⟩ ⟨S', T'⟩ ⟨⟨hS', -⟩, hT', -⟩ h_vec
    exact eq_of_add_smul_eq_of_hermitian hθ hS hT hS' hT' (vec_bijective.injective h_vec)
  · -- If `S` and `T` scale into `B`, then `S + θ • T` scales into `B + θ • B`.
    rintro ⟨S, T⟩ ⟨⟨-, hS⟩, -, hT⟩
    refine ⟨_, add_mem_add hS (smul_mem_smul_set hT), funext fun (i, j) ↦ ?_⟩
    simp [add_comm (-x i), mul_add, mul_left_comm]

/-- For a compact `M` there is a compact set `S` of adeles that holds the Gram entries
`(Yᴴ V.J Y) i j`, divided by `2 ^ (x i + x j)` at the infinite places, for every space `V` with
signs `s` and every rational basis `Y` with `V.x⁻¹ Y (dyadicDiag x)⁻¹ ∈ M`. -/
lemma Space.exists_isCompact_gram_entry_mem {M : Set (GL n (𝔸 E))} (hM : IsCompact M)
    (s : n → ℤˣ) : ∃ S : Set (𝔸 E), IsCompact S ∧
      ∀ (V : Space E n s) {x : n → ℤ} {Y : GL n E}, Y ∈ profileBases M x V.x →
        ∀ i j : n, (twoAtInfinity E ^ (-(x i + x j))).val * (Y.valᴴ * V.J * Y) i j ∈ S := by
  obtain ⟨S, hS, gram_mem⟩ := exists_compact_gram_entry hM (isCompact_singleton (x := stdForm E s))
  exact ⟨S, hS, fun V x Y hY ↦ gram_mem V.gram_point hY⟩

/-- If `Y` is a basis of profile `x` at the point of `V` (that is,
`V.x⁻¹ Y (dyadicDiag x)⁻¹ ∈ M`) and `∑ i, x i ≤ c`, then `x` is nearly symmetric about `0`: for
some permutation `σ` all `|x (σ i) + x i|` are at most a constant `B`, which depends only on the
compact set `M`, on `c` and on the signs `s`. -/
lemma Space.exists_perm_natAbs_add_le {M : Set (GL n (𝔸 E))} (hM : IsCompact M) (c : ℤ) :
    ∃ B : ℕ, ∀ (V : Space E n s) (x : n → ℤ) (Y : GL n E), Y ∈ profileBases M x V.x →
      ∑ i : n, x i ≤ c → ∃ σ : Equiv.Perm n, ∀ i : n, (x (σ i) + x i).natAbs ≤ B := by
  -- The scaled entries of the Gram matrices lie in a compact set `S`. An element of `E` that lies
  -- in `S` after scaling by `2 ^ (-e)` with `e < d` is zero.
  obtain ⟨S, hS, gram_mem⟩ := exists_isCompact_gram_entry_mem hM s
  obtain ⟨d, hd⟩ := exists_eq_zero_of_zpow_mul_mem hS
  refine ⟨(2 * c - card n * d).toNat + d.natAbs, fun V x Y hY hx ↦ ?_⟩
  -- The Gram matrix of `Y` is invertible, so for some permutation `σ` its entries at `(σ i, i)`
  -- are non-zero. Hence `d ≤ x (σ i) + x i`, and these sums are bounded above too, as `∑ x ≤ c`.
  have h_det : (Y.valᴴ * V.J * Y.val).det ≠ 0 := (star Y * V.isUnit_J.unit * Y).det_ne_zero
  obtain ⟨σ, entry_ne⟩ : ∃ σ : Equiv.Perm n, ∀ i, (Y.valᴴ * V.J * Y.val) (σ i) i ≠ 0 := by
    rw [det_apply] at h_det
    simpa [smul_eq_zero_iff_eq, prod_eq_zero_iff] using exists_ne_zero_of_sum_ne_zero h_det
  have pair_ge (i : n) : 0 ≤ x (σ i) + x i - d :=
    sub_nonneg_of_le <| le_of_not_gt fun h_lt ↦ entry_ne i (hd _ h_lt (gram_mem V hY (σ i) i))
  refine ⟨σ, fun i ↦ ?_⟩
  have h_le : x (σ i) + x i ≤ ∑ j, x j + ∑ j, x j - card n * d + d := by
    simpa [sum_add_distrib, σ.sum_comp] using single_le_sum (fun j _ ↦ pair_ge j) (mem_univ i)
  grind [pair_ge i]

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

open _root_.Pointwise in
/-- For `g` in the adelic unitary group `G E s`, a basis at `g` is a rational `Z` in
`profileBases N x (V.move g).x`, that is, one with `(V.x * g)⁻¹ Z (dyadicDiag x)⁻¹ ∈ N`; its Gram
matrix is `Zᴴ V.J Z`. Let `𝒯` hold the Gram matrices of all bases, and for each such matrix `T`
let `r T` be a basis at `A T` with Gram matrix `T`. If `B` contains every group element whose
adelic matrix `G.adeleMatrix` lies in `N * N⁻¹`, then the number of bases at `g`, times a weight
`w`, is at most the sum over `γ ∈ V.Γ` and `T ∈ 𝒯` of `w` times the indicator of `γ g ∈ A T * B`. -/
lemma Space.encard_profileBases_mul_le_lintegral {N : Set (GL n (𝔸 E))} {x : n → ℤ}
    {𝒯 : Set (Matrix n n E)} {A : Matrix n n E → G E s} {r : Matrix n n E → GL n E}
    {B : Set (G E s)} (hB : G.adeleMatrix ⁻¹' (Units.val '' (N * N⁻¹)) ⊆ B)
    (h_gram : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x, Z.valᴴ * V.J * Z.val ∈ 𝒯)
    (h_basis : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x,
      r (Z.valᴴ * V.J * Z.val) ∈ profileBases N x (V.move (A (Z.valᴴ * V.J * Z.val))).x)
    (h_gram_basis : ∀ g : G E s, ∀ Z ∈ profileBases N x (V.move g).x,
      (r (Z.valᴴ * V.J * Z.val)).valᴴ * V.J * (r (Z.valᴴ * V.J * Z.val)).val =
        Z.valᴴ * V.J * Z.val)
    (w : ℝ≥0∞) (g : G E s) :
    (profileBases N x (V.move g).x).encard * w ≤
      ∫⁻ γ : V.Γ, ∑' T : 𝒯,
        ((fun h : G E s ↦ (A T)⁻¹ * h) ⁻¹' B).indicator (fun _ ↦ w) (γ • g) ∂.count := by
  -- A basis `Z` at `g` with Gram matrix `T` gives `γ = r T * Z⁻¹` in `V.Γ` with `γ g ∈ A T * B`;
  -- `Z` is determined by the pair `(T, γ)`.
  let Bases : Set (GL n E) := profileBases N x (V.move g).x
  let F (T : 𝒯) : G E s → ℝ≥0∞ := ((fun h ↦ (A T)⁻¹ * h) ⁻¹' B).indicator fun _ ↦ w
  let T (Z : Bases) : 𝒯 := ⟨(Z : GL n E).valᴴ * V.J * (Z : GL n E), h_gram g Z Z.property⟩
  have h_unitary (Z : Bases) : r (T Z) * (Z : GL n E)⁻¹ ∈ U V.J :=
    gram_mul_of_gram_eq (h_gram_basis g Z Z.property) (gram_inv_of_gram_eq rfl)
  let γ (Z : Bases) : V.Γ := ⟨V.ratEmbed ⟨r (T Z) * (Z : GL n E)⁻¹, h_unitary Z⟩, _, rfl⟩
  have h_inj : Injective fun Z ↦ (T Z, γ Z) := by
    simp +contextual [Injective, Subtype.ext_iff, V.ratEmbed_injective.eq_iff, γ]
  have h_val (Z : Bases) : F (T Z) (γ Z • g) = w := by
    refine indicator_of_mem (s := _ ⁻¹' B) (hB ⟨_, mul_mem_mul (h_basis g Z Z.property)
      (inv_mem_inv.2 Z.property), ?_⟩) fun _ ↦ w
    simp [γ, T, move, ratEmbed, toRatCoords, G.adeleMatrix, U.map, Matrix.mul_assoc]
  calc
    _ = ∑' Z : Bases, F (T Z) (γ Z • g) := by simp [h_val, Bases]
    _ ≤ ∑' q : 𝒯 × V.Γ, F q.1 (q.2 • g) :=
      tsum_comp_le_tsum_of_injective h_inj fun q ↦ F q.1 (q.2 • g)
    _ = ∫⁻ γ : V.Γ, ∑' T, F T (γ • g) ∂.count := by
      rw [lintegral_count, ENNReal.tsum_comm, ENNReal.tsum_prod']

open _root_.Pointwise in
/-- Unfolding over the rational points `V.Γ` of the adelic unitary group `G E s`, for a hermitian
space `V` over a CM field `E` with its point `V.x`. Suppose that for each `g`, `f g` is at most
`ω x` times the number of rational bases of some profile `x` at the moved point
`(V.move g).x = V.x * g`, that is, of `Y` with `(V.x * g)⁻¹ Y (dyadicDiag x)⁻¹` in the compact set
`N`, where `dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
finite places. Bases with the same Gram matrix differ by `V.Γ`, and there are
`O(2 ^ (numInfPlaces E * ∑ i, ∑ j, (x i + x j)₊))` Gram matrices of profile `x`, so `f` has finite
integral against `V.quotMeasure` (the measure on `G E s` that integrates invariant functions over
`V.Γ \ G`) if `ω x` times this power of `2` is summable over `x`. -/
lemma Space.lintegral_ne_top_of_le_encard_profileBases {N : Set (GL n (𝔸 E))} (hN : IsCompact N)
    {ω : (n → ℤ) → ℝ≥0∞}
    (hω : ∑' x : n → ℤ, 2 ^ (numInfPlaces E * ∑ i : n, ∑ j : n, (x i + x j).toNat) * ω x ≠ ∞)
    {f : G E s → ℝ≥0∞}
    (hf : ∀ g : G E s, ∃ x : n → ℤ, f g ≤ (profileBases N x (V.move g).x).encard * ω x) :
    ∫⁻ g : G E s, f g ∂V.quotMeasure ≠ ∞ := by
  -- The scaled entries of the Gram matrices lie in a compact set `S`; this bounds their number.
  obtain ⟨S, hS, gram_mem⟩ := exists_isCompact_gram_entry_mem hN s
  let gram (x : n → ℤ) : Set (Matrix n n E) := {T | Tᴴ = T ∧
    (of fun i j ↦ ↑(twoAtInfinity E ^ (-(x i + x j))) * toAdele (T i j)) ∈ S.matrix}
  obtain ⟨C, hC, card_gram⟩ : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : n → ℤ,
      (gram x).encard ≤ C * 2 ^ (numInfPlaces E * ∑ i, ∑ j, (x i + x j).toNat) := by
    simpa [gram, ← pow_mul] using encard_hermitian_le (n := n) hS.matrix
  -- For each profile `x` and Gram matrix `T` that occur, fix a point `A x T` and a basis `r x T`
  -- there. A point `g` with a basis of Gram matrix `T` is in a translate `γ⁻¹ (A x T * B)`.
  let Occurs (x : n → ℤ) (T : Matrix n n E) : Prop :=
    ∃ g : G E s, ∃ Z ∈ profileBases N x (V.move g).x, Z.valᴴ * V.J * Z = T
  choose! A r hr gram_r using fun (x : n → ℤ) (T : Matrix n n E) (hT : Occurs x T) ↦ hT
  let B : Set (G E s) := G.adeleMatrix ⁻¹' (Units.val '' (N * N⁻¹))
  have hB : IsCompact B :=
    G.isClosedEmbedding_adeleMatrix.isCompact_preimage
      ((hN.mul hN.inv).image_of_continuous Units.val)
  -- For `p = (x, T)`, `F p` is `ω x` times the indicator of `A x T * B`.
  let F (p : Σ x, gram x) : G E s → ℝ≥0∞ :=
    ((fun g ↦ (A p.1 p.2)⁻¹ * g) ⁻¹' B).indicator fun _ ↦ ω p.1
  have F_meas (p : Σ x, gram x) : Measurable (F p) :=
    measurable_const.indicator (measurable_const_mul (A p.1 p.2)⁻¹ hB.measurableSet)
  have bases_le (g : G E s) (x : n → ℤ) :
      (profileBases N x (V.move g).x).encard * ω x ≤ ∫⁻ γ : V.Γ, ∑' p, F p (γ • g) ∂.count := by
    calc
      _ ≤ ∫⁻ γ : V.Γ, ∑' T : gram x, F ⟨x, T⟩ (γ • g) ∂.count :=
        V.encard_profileBases_mul_le_lintegral (𝒯 := gram x) subset_rfl
          (fun h Z hZ ↦ ⟨IsSelfAdjoint.conjugate' V.conjTranspose_J _, gram_mem (V.move h) hZ⟩)
          (fun h Z hZ ↦ hr x _ ⟨h, Z, hZ, rfl⟩) (fun h Z hZ ↦ gram_r x _ ⟨h, Z, hZ, rfl⟩) _ g
      _ ≤ ∫⁻ γ : V.Γ, ∑' p, F p (γ • g) ∂.count :=
        lintegral_mono fun γ ↦ tsum_comp_le_tsum_of_injective sigma_mk_injective fun p ↦ F p (γ • g)
  refine ne_top_of_le_ne_top (mul_ne_top (mul_ne_top hC hω) (hB.measure_ne_top (μ := volume))) ?_
  calc
    ∫⁻ g, f g ∂V.quotMeasure ≤ ∫⁻ g, ∫⁻ γ : V.Γ, ∑' p, F p (γ • g) ∂.count ∂V.quotMeasure :=
      lintegral_mono fun g ↦ (hf g).elim fun x hx ↦ hx.trans (bases_le g x)
    _ = ∑' p, ∫⁻ g, F p g := by
      rw [lintegral_orbitMeasure_lintegral (.tsum F_meas),
        lintegral_tsum fun p ↦ (F_meas p).aemeasurable]
    -- Each pair `(x, T)` contributes at most `ω x` times the measure of `A x T * B`.
    _ ≤ ∑' p : Σ x, gram x, ω p.1 * volume B :=
      ENNReal.tsum_le_tsum fun p ↦ by grw [lintegral_indicator_const_le, measure_preimage_mul]
    _ = (∑' x, (gram x).encard * ω x) * volume B := by
      simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_sigma', tsum_set_const]
    _ ≤ C * (∑' x, 2 ^ (numInfPlaces E * ∑ i, ∑ j, (x i + x j).toNat) * ω x) * volume B := by
      grw [card_gram]
      simp [mul_assoc, ENNReal.tsum_mul_left]

open _root_.Pointwise in
/-- Let `Ω` be a compact set of adelic `n × t` matrices, and suppose `2 * card t < card n` unless
`n` is empty. For `g` in the adelic unitary group `G E s`, count the rational `n × t` matrices `ξ`
with `(V.toRatCoords g)⁻¹ ξ ∈ Ω`, where `V.toRatCoords g = V.x * g * V.x⁻¹`. This count has a finite
integral over the quotient `V.Γ \ G` by the rational points, that is, against `V.quotMeasure`. -/
lemma Space.lintegral_encard_ne_top {t : Type*} [Fintype t] {Ω : Set (Matrix n t (𝔸 E))}
    (hΩ : IsCompact Ω) (h_rank : Nonempty n → 2 * card t < card n) :
    ∫⁻ g : G E s, {ξ : Matrix n t E | (V.toRatCoords g).val⁻¹.val * ξ.map toAdele ∈ Ω}.encard
      ∂V.quotMeasure ≠ ⊤ := by
  classical
  -- Reduction theory gives each `g` a profile `x : n → ℤ` of a rational basis. The count at `g` is
  -- at most a weight `ω x` times the number of bases of profile `x` at `g`, and `ω x` times the
  -- bound for the number of Gram matrices is summable over `x`.
  obtain ⟨M, c, hM, exists_basis⟩ := exists_isCompact_profileBases E n
  obtain ⟨B, hB⟩ := exists_perm_natAbs_add_le (s := s) hM c
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q ^ (2 : ℝ) = 2 ^ numInfPlaces E :=
    rpow_left_surjective two_ne_zero _
  have one_lt_q : 1 < q := (rpow_lt_rpow_iff two_pos).1 (by simp [hq, one_lt_pow₀])
  obtain ⟨C₁, hC₁, few_ξ⟩ := V.exists_encard_le_of_mem_profileBases hM hΩ
  let C₂ : ℝ≥0∞ := C₁ * 2 ^ (numInfPlaces E * (3 * ((card n + 1) ^ 2 * B)))
  -- `R` is the constant of Minkowski's first theorem. Up to a constant factor, `P x` bounds the
  -- number of Gram matrices of profile `x`.
  let R : ℝ≥0∞ := .ofReal (((2 * rootDiscr E) ^ numInfPlaces E) ^ card (n × n))
  let P (x : n → ℤ) : ℝ≥0∞ := 2 ^ (numInfPlaces E * ∑ i, ∑ j, (x i + x j).toNat)
  let ω (x : n → ℤ) : ℝ≥0∞ := (∏ i, q⁻¹ ^ (x i).natAbs) * (C₂ * R) / P x
  have h_geometric : ∑' k : ℤ, q⁻¹ ^ k.natAbs < ∞ :=
    lt_of_le_of_lt (le_of_add_le_left (tsum_nat_add_neg ENNReal.summable).ge)
      (by simp [ENNReal.tsum_add, one_lt_q])
  -- `P x` cancels the denominator of `ω x`; a product of geometric series in `q⁻¹ < 1` remains.
  have hω : ∑' x : n → ℤ, P x * ω x < ∞ :=
    calc
      _ ≤ (∏ _i : n, ∑' k : ℤ, q⁻¹ ^ k.natAbs) * (C₂ * R) := by
        grw [mul_div_le, ENNReal.tsum_mul_right, tsum_prod_le_prod_tsum fun k : ℤ ↦ q⁻¹ ^ k.natAbs]
      _ < ∞ := by simp [C₂, R, mul_lt_top_iff, Ne.lt_top, hC₁, ENNReal.pow_lt_top h_geometric]
  refine V.lintegral_ne_top_of_le_encard_profileBases (hM.mul isCompact_unitBoxGL) hω.ne fun g ↦ ?_
  obtain ⟨x, Y, hY, hx⟩ := exists_basis (V.move g).x
  obtain ⟨σ, hσ⟩ := hB (V.move g) x Y hY (hx (V.move g).ideleAbs_det_x.ge)
  -- Up to constants, `ν` is an upper bound for the count, `T` a lower one for the number of bases.
  let ν : ℝ≥0∞ := (2 ^ (numInfPlaces E * ∑ p : t × n, (-x p.2).toNat)) ^ 2
  let T : ℝ≥0∞ := (2 ^ (numInfPlaces E * ∑ p : n × n, (x p.1 - x p.2).toNat)) ^ 2
  have many_bases : T ≤ R * (profileBases (M * unitBoxGL E n) x (V.move g).x).encard :=
    two_pow_sq_le_encard_profileBases hY
  -- Compare exponents of `q`, where `q ^ 2 = 2 ^ numInfPlaces E`.
  have exponents : C₁ * ν * P x * q ^ ∑ i, (x i).natAbs ≤ C₂ * T :=
    calc
      _ = C₁ * q ^ (4 * (card t * ∑ i, (-x i).toNat) + 2 * ∑ i, ∑ j, (x i + x j).toNat +
            ∑ i, (x i).natAbs) := by
        simp [ν, P, pow_mul _ (numInfPlaces E), ← hq, sum_prod_type]
        ring
      _ ≤ C₁ * q ^ (4 * ∑ i, ∑ j, (x i - x j).toNat + 6 * ((card n + 1) ^ 2 * B)) := by
        grw [sum_toNat_neg_add_le h_rank hσ]
        exact one_lt_q.le
      _ = C₂ * T := by
        simp [C₂, T, pow_mul _ (numInfPlaces E), ← hq, sum_prod_type]
        ring
  refine ⟨x, ?_⟩
  calc
    _ ≤ C₁ * ν := few_ξ hY
    _ ≤ C₂ * T / (q ^ ∑ i, (x i).natAbs) / P x := by
      rwa [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inr (by finiteness)),
        ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inr (by finiteness))]
    _ ≤ (profileBases (M * unitBoxGL E n) x (V.move g).x).encard * ω x := by
      grw [many_bases]
      simp only [ω, div_eq_mul_inv, prod_pow_eq_pow_sum, ENNReal.inv_pow]
      exact le_of_eq (by ring)

/-- The quotient `V.Γ \ G` of the adelic unitary group by its rational points has finite volume.

This is the finite volume theorem for adelic quotients in the case of unitary groups over CM
fields of hermitian forms with an adelic orthonormal frame, of any rank and signs. -/
instance Space.isFiniteMeasure_quotMeasure : IsFiniteMeasure V.quotMeasure := by
  -- The case `t = Empty`: there is exactly one matrix `ξ`, so the integrand is `1`.
  simpa [isFiniteMeasure_iff, lt_top_iff_ne_top, ENat.card, Cardinal.mk_eq_one] using
    V.lintegral_encard_ne_top (t := Empty) isCompact_univ (by simp [card_pos_iff])

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.FirstMinimumShortBases
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulGpPadicComplex _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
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

section Height

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

/-- A function `F` on the adelic unitary group has moderate growth: `|F g| ≤ C * ht(g) ^ B` for all
`g`, for some real `C` and natural number `B`, where `ht` is the height `V.height`. -/
def IsModerate (F : G E s → ℂ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), ∀ g : G E s, ‖F g‖ ≤ C * V.height g ^ B

/-- A function `F` on the adelic unitary group has rapid decay: `|F g| * ht(g) ^ B` is bounded for
every natural number `B`, where `ht` is the height `V.height`. -/
def IsRapid (F : G E s → ℂ) : Prop := ∀ B : ℕ, ∃ C : ℝ, ∀ g : G E s, ‖F g‖ * V.height g ^ B ≤ C

end Space

end New

end Height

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

/-- Let Ω be a compact subset of G_f, the finite part of the adelic unitary group. There is a
natural number c ≠ 0 with the following property. For γ in the rational unitary group, g and g' in G
and a real R, suppose that g⁻¹γg' (γ embedded by `V.ratEmbed`) has finite part in Ω and operator
norm at most R at every infinite place. If y lies in the lattice of `V.move g'`, then cγy lies in
the lattice of `V.move g` and its length there is at most cR times the length of y in
`V.move g'`. -/
lemma exists_smul_mulVec_mem_latticeBall {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≠ (0 : ℕ), ∀ {γ : U V.J} {g g' : G E s} {R : ℝ},
      (g⁻¹ * V.ratEmbed γ * g').2 ∈ Ω →
      (∀ w : NumberField.InfinitePlace E,
        ‖(((g⁻¹ * V.ratEmbed γ * g').1 w).val.val : Matrix n n ℂ)‖ ≤ R) →
      ∀ y : n → E, y ∈ (V.move g').baseLattice →
        (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by
  -- One integer `c` clears the denominators of all matrices in `Ω`.
  obtain ⟨c, hc, h_integral⟩ := exists_natCast_smul_mem_of_isCompact E
    (hΩ.image_of_continuous fun k : Gf E n ↦ (k.val.val : Matrix n n (𝔸f E)))
    (isOpen_Ô.matrix.mem_nhds (Ô E).matrix.zero_mem)
  refine ⟨c, hc, fun {γ g g' R} h_mem h_norm y hy ↦ ?_⟩
  -- The matrix of `g⁻¹ γ g'` takes the coordinates of `y` at `g'` to those of `γ y` at `g`.
  have h_crd : (V.move g).vecAtPoint ((c : E) • γ *ᵥ y) =
      c • (g⁻¹ * V.ratEmbed γ * g').adeleMatrix *ᵥ (V.move g').vecAtPoint y := by
    simp [vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, ← G.adeleMatrix_mul, funext_iff]
  have h_entries : ∀ i j : n, (c : 𝔸f E) * ((g⁻¹ * V.ratEmbed γ * g').adeleMatrix i j).2 ∈ Ô E :=
    h_integral _ ⟨_, h_mem, rfl⟩
  exact ⟨mem_baseLattice_of_vecAtPoint_eq h_crd h_entries hy,
    norm_archCoords_le_of_vecAtPoint_eq (k := (g⁻¹ * V.ratEmbed γ * g').adeleMatrix) h_norm h_crd⟩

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

/-! ## The first minimum of the lattice of an orthogonal sum of spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on adelic unitary groups, the Petersson product and rapid decay

This file studies functions on the adelic unitary group G = G_∞ × G_f of a hermitian space V over E
with signs s. Here Γ = `V.Γ` is its group of rational points, and `V.quotMeasure` is the measure for
integrals over Γ\G. The forms of type e (see `New.Space.IsForm` below) make up an inner product
space under the Petersson product and carry an action of G_f. The height `New.Space.height` is the
inverse of the first minimum `New.Space.firstMinimum`, cut off at `1`. Moderate growth and rapid
decay are measured against the height, and the rapidly decaying automorphic functions form a
subrepresentation. When Γ is cocompact, in particular when all signs of V are equal, every
automorphic function has rapid decay.

## Main definitions and results

* `New.Space.IsAutomorphic`: continuous, left Γ-invariant functions with a level.
* `New.Space.IsForm`: bounded automorphic functions that are fixed by convolution with a kernel e if
  e is integrable (for e not integrable this condition is empty). A form is bounded and measurable
  (`IsBoundedMeasurable`, which follows from bounded and continuous), hence lies in L²(Γ\G).
* `New.Space.Form`: the space of these forms, an inner product space under the Petersson product
  `New.Space.petersson`, with the action `New.Space.formRep` of G_f.
* `New.Space.rapidFunctions`: the automorphic functions of rapid decay form a subrepresentation.
* `New.Space.isRapid_of_isCocompact`: continuous Γ-invariant functions are rapid when Γ is
  cocompact.
* `New.Space.IsAutomorphic.mem_rapidFunctions`: automorphic functions are rapid when all signs are
  equal.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Γ`: for a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational
  unitary group.
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.IsModerate`, `New.Space.IsRapid`: |F| ≤ C·ht^B for some C and B; |F|·ht^B is bounded
  for every B.

## Relation to the literature

Known result: automorphic forms on unitary groups and their rapid decay. Cusp forms are treated in
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

noncomputable section

/-!
## Automorphic functions, automorphic forms and the Petersson product

* `New.typeKernel`, `New.realConv`: the product kernel on G_∞ of given parameters, and right
  convolution over G_∞.
* `New.ThetaKernel`: the data of a kernel on the product of two groups that is invariant under the
  rational points; it is used for theta lifts of forms.
-/

section Defs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Submodule

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) (e : GInf E s → ℂ) (F F' : G E s → ℂ)

namespace Space

lemma isAutomorphic_const (c : ℂ) : V.IsAutomorphic fun _ : G E s ↦ c where
  continuous := continuous_const
  rat_mul _ _ _ := rfl
  exists_level := ⟨⊤, fun _ _ _ ↦ rfl⟩

/-- The Petersson product ⟨F, F'⟩ = ∫_{Γ\G} conj(F) F', taken with the measure
`New.Space.quotMeasure`. -/
def petersson : ℂ := ∫ g : G E s, starRingEnd ℂ (F g) * F' g ∂V.quotMeasure

variable {V e F F'}

/-- For automorphic functions F, F' and a function f of two complex variables that is jointly
continuous, the function g ↦ f(F(g), F'(g)) is automorphic. The continuity may be omitted when
`fun_prop` proves it. -/
lemma IsAutomorphic.map₂ (hF : V.IsAutomorphic F) (hF' : V.IsAutomorphic F') (f : ℂ → ℂ → ℂ)
    (hf : Continuous ↿f := by fun_prop) :
    V.IsAutomorphic fun g : G E s ↦ f (F g) (F' g) := by
  obtain ⟨h_cont, h_rat, K, hK⟩ := hF
  obtain ⟨h_cont', h_rat', L, hL⟩ := hF'
  exact
    { continuous := by fun_prop
      rat_mul := fun γ hγ g ↦ by simp only [h_rat γ hγ g, h_rat' γ hγ g]
      -- the intersection of the two levels is a level
      exists_level := ⟨K ⊓ L, fun k hk g ↦ by simp only [hK k hk.1 g, hL k hk.2 g]⟩ }

lemma IsAutomorphic.conj (hF : V.IsAutomorphic F) : V.IsAutomorphic (star F) :=
  hF.map₂ hF fun _ z ↦ star z

/-- A right translate g ↦ F(ga) of an automorphic function F by a point a of G is automorphic. -/
lemma IsAutomorphic.comp_mul_right (hF : V.IsAutomorphic F) (a : G E s) :
    V.IsAutomorphic fun g : G E s ↦ F (g * a) := by
  obtain ⟨h_cont, h_rat, K, hK⟩ := hF
  -- the translate by `a` has the level `K` conjugated by `a.2`
  let conjLevel : OpenSubgroup (Gf E n) :=
    K.comap (MulAut.conj a.2).symm (.mul_const (by fun_prop) _)
  refine ⟨by fun_prop, fun γ hγ g ↦ by rw [mul_assoc, h_rat γ hγ], conjLevel, fun k hk g ↦ ?_⟩
  have h_conj : a.2⁻¹ * k * a.2 ∈ K := hk
  calc
    F (g * (1, k) * a) = F (g * a * (1, a.2⁻¹ * k * a.2)) := by simp [Prod.mul_def, mul_assoc]
    _ = F (g * a) := hK _ h_conj _

/-- The right translate g ↦ F(g·(1, a)) of a form F of type e by a finite point a is again a form
of type e. -/
lemma IsForm.comp_mul_right (hF : V.IsForm e F) (a : Gf E n) :
    V.IsForm e fun g : G E s ↦ F (g * (1, a)) := by
  obtain ⟨h_aut, ⟨C, hC⟩, h_fix⟩ := hF
  refine ⟨h_aut.comp_mul_right _, ⟨C, fun g ↦ hC _⟩, fun he ↦ funext fun g ↦ ?_⟩
  -- the finite point `(1, a)` commutes with the real points over which `realConv` integrates
  have h_comm (x : GInf E s) : g * (x, 1) * (1, a) = g * (1, a) * (x, 1) := by simp [mul_assoc]
  simpa only [realConv, h_comm] using congrFun (h_fix he) (g * (1, a))

variable (V e)

lemma isForm_zero : V.IsForm e 0 where
  toIsAutomorphic := V.isAutomorphic_const 0
  bounded := ⟨0, by simp⟩
  realConv_eq := by simp [funext_iff, realConv]

end Space

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

/-! ## Rapid decay on definite spaces -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.IntegralSections
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {f : ℂ → ℂ} {m : ℕ}

/-! ### Sections as polynomials in `x` and `y` -/

/-! ### Units at the points `t / 2 ^ i`

The lemmas of this part prove the case of the theorem on Siegel units (Ramachandra, Robert) that is
used. The proof follows the pair `w(u) = (ιₚ θ[u] ^ 2, ιₚ σ[u] ^ 2)` of elements of `ℂ_p`, that is
`squarePair u`, under doubling. -/

/-- The points `tᵢ = t / 2 ^ i`, where `t` is the chosen point of order two modulo the lattice. -/
noncomputable def halvingPoint (i : ℕ) : ℂ := C.t / 2 ^ i

/-! ### Interpolation and the integrality principle -/

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCompletion
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDivisibleByDiscreteUnitsInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteAddMonoidHomDiscreteUnits _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instInfiniteFinPlace _root_.GRHReadable.New.instIsAddHaarMeasureLocFieldVolume _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isGalois_fixedFieldOf _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.DiscreteUnits.val_ofBase _root_.GRHReadable.New.DiscreteUnits.val_unitsRep _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlace _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalAt_singleGL _root_.GRHReadable.New.evalAt_singleGL_of_ne _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.norm_localNorm _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.volume_LocInt _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition groups of places above p as Galois groups of local fields in ℚ̄_p

Let `Ω` be an algebraic closure of a number field `K` and `Γ` its Galois group. A place of `Ω` is a
valuation subring `A` of `Ω` (the type `ClosurePlace`), and `New.IsPlaceOver A v` says that it lies
over the prime `v` of `K`.

`New.decompGroup Γ A` is the stabiliser of `A`, `New.Gp p` is `Gal(ℚ̄_p/ℚ_p)`, and `New.intQpBar p`
is the valuation ring of `ℚ̄_p`. Every place above `p` is induced by an embedding `Ω → ℚ̄_p`, and
the decomposition group then embeds as an open subgroup of `New.Gp p`, acting as the Galois group
over the completion at `v`.

## Main definitions and results

* `New.Period.isLocalGalois_of_isOpenEmbedding`: let `j` be an open embedding of a group in
  `Gal(ℚ̄_p/ℚ_p)`. Then the group is the absolute Galois group of the subfield of `ℚ̄_p` fixed by
  the image of `j`.
* `New.exists_comap_intQpBar_eq`: every place of an algebraic closure of `ℚ` above `p` is induced by
  an embedding in `ℚ̄_p`.
* `New.IsCompletionEmb`: the decomposition group of `A` acts on `ℚ̄_p` as the Galois group over the
  completion at `v`, compatibly with an embedding `j : Ω → ℚ̄_p` that induces `A`.
* `New.IsPlaceOver.exists_isCompletionEmb`: such data exist for every place `A` of `Ω` over `v`.
* `New.IsPlaceOver.isLocalGalois_and_residueCard_eq_and_isUniformiser`: the fixed field is local
  (`New.IsLocalGalois`), with the same residue order, and uniformisers of `K` remain uniformisers.
* `New.IsPlaceOver.ramification_in_tower`: ramification index and residue degree in a finite
  extension of `K`.

Notions from other files:
* `New.IsLocalGalois Γ K A`: `Γ` acts as the profinite Galois group of the algebraically closed
  field `Ω` over `K` and stabilises the valuation ring `A`, and `A ∩ K` (`New.valRingBelow`) is a
  discrete valuation ring with finite residue field.
* `New.PadicField F p`: a normed field `F` that is a normed algebra over `ℚ_p`, not necessarily
  complete.
* `New.residueCard K A`: the number of elements of the residue field of the valuation ring of `K`
  induced by `A` (zero if infinite).
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.ordRat K A`: the order normalised on `K`: a chosen additive f : Ω^× → ℚ with n f(x) = a
  exactly when x^n and π^a have equal valuation, for uniformisers π of `K`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

namespace New

/-!
## Decomposition groups above p as open subgroups of the Galois group of ℚ_p
-/

/-!
## Places of number fields from p-adic embeddings

`New.placeOfEmb σ` is the prime induced by an embedding `σ`, and `New.LocField v` is the completion
at `v`.
-/

/-!
## The decomposition group as a local Galois group; orders and towers

For a map `x : G → M` with `x(gk) = x(g) + a(g)x(k)`, the zero set of `x` is a subgroup when `a` is
a monoid homomorphism (`New.cocycleKer`).

For a place `A` of `Ω` over the prime `v` of `K`, the field fixed by `decompGroup Γ A` is a local
field with the residue field of `v`.
-/

section DecompositionLocal

/-! ### Maps with the cocycle relation -/

variable {G : Type*} {R : Type*} {M : Type*} [Group G] [AddCommGroup M] {a : G → R} {x : G → M}

variable [Ring R] [Module R M]

namespace IsPlaceOver

open _root_.NumberField _root_.Pointwise _root_.Rat _root_.Units _root_.NumberField.Units _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.WithZero _root_.GRHReadable.New.Cohomology _root_.IsLocalRing _root_.RingHom _root_.GRHReadable.Valuation _root_.Valuation

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

/-! ### The decomposition field -/

/-! ### The normalised order -/

variable {Γ}

/-! ### Towers and generation of the decomposition group -/

/-- Let `L / K` be number fields embedded in `Ω` (`EmbeddedNumberField`), with `U`, open in `Γ`, the
Galois group of `Ω / L`; let `A` lie over `v` in `K` and over `w` in `L`; `e` and `f = inertiaDeg`
are the ramification index and residue degree of `w` over `K`. If the decomposition group lies in
`U`, the residue fields have the same order and `ordRat L A = ordRat K A`, where `ordRat K A` is a
chosen additive order `Ωˣ → ℚ` for the valuation of `A`, normalised so that uniformisers of `K` have
order 1. If inertia lies in `U`, then `e = 1`. The index of `U ⊓ decompGroup Γ A` in
`decompGroup Γ A` is `e * f`. -/
lemma ramification_in_tower (h : IsPlaceOver A v) (U : Subgroup Γ) [hU_open : Fact U.IsOpen]
    {L : Type*} [Field L] [EmbeddedNumberField L] [IsProGalois U L Ω] [Algebra K L]
    [IsScalarTower K L Ω] {w : FinPlace L} (hw : IsPlaceOver A w) :
    let e := w.asIdeal.ramificationIdx (𝓞 K)
    (decompGroup Γ A ≤ U → w.q = v.q ∧ ordRat L A = ordRat K A) ∧
    (inertiaGroup Γ A ≤ U → e = 1) ∧
    U.relIndex (decompGroup Γ A) = e * w.asIdeal.inertiaDeg (𝓞 K) := by
  -- Pass to the decomposition fields, which are local. For the open subgroup
  -- `V = U ∩ decompGroup Γ A`, `IsLocalGalois.of_finite` gives `e`, `f` with `e * f = V.index`,
  -- `q' = q ^ f`, `ord' = e • ord`, and `e = 1` if inertia lies in `V`; then identify `e` and
  -- `f` with the ramification index and the residue degree of `w`.
  -- `A` lies over the prime of `K` below `w`, which is therefore `v`.
  have h_below : v = w.below K := h.unique hw.isPlaceOver_below
  have h_lies : w.asIdeal.LiesOver v.asIdeal := by
    rw [h_below]
    exact ⟨rfl⟩
  obtain ⟨π, hπ, -⟩ := h.exists_uniformiser Γ
  -- `id` keeps `V` folded, so that instance search finds the Galois structure over its fixed field.
  let V : OpenSubgroup (decompGroup Γ A) := id ⟨U.subgroupOf _, hU_open.out.preimage_val⟩
  obtain ⟨-, ⟨e, f, ⟨h_ef, hq, h_ord⟩, h_unram⟩, -⟩ :=
    (h.isLocalGalois_decompGroup Γ).of_finite V
  -- The fixed field of `V` is the decomposition field of `A` over `L`.
  have h_same_set : (fixedFieldOf (decompGroup U A) : Set Ω) =
      fixedFieldOf (U.subgroupOf (decompGroup Γ A)) := by aesop
  -- `erw` here and in the next two steps: the two fields are equal as sets only, so the rewrites
  -- go through a copy of the field, equal to it by definition.
  erw [← (fixedFieldOf (U.subgroupOf _)).copy_eq (fixedFieldOf (decompGroup U A)) h_same_set]
    at hq h_ord
  have h_q : w.q = v.q ^ f := by
    erw [← h.residueCard_fixedFieldOf_decompGroup Γ, ← hw.residueCard_fixedFieldOf_decompGroup U,
      hq]
  have h_ord_L : ordRat L A = e • ordRat K A := by
    erw [← h.ordRat_fixedFieldOf_decompGroup Γ, ← hw.ordRat_fixedFieldOf_decompGroup U, h_ord]
  have h_norm : v.q ^ w.asIdeal.inertiaDeg (𝓞 K) = w.q :=
    absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  obtain rfl : w.asIdeal.inertiaDeg (𝓞 K) = f :=
    Nat.pow_right_injective v.one_lt_q (h_norm.trans h_q)
  -- The order in `L` of the uniformiser `π` of `K` is `e`, and is the ramification index.
  have hπ_image : (ofBase Γ Ω (.ofMul π) : DiscreteUnits Ω) =
      ofBase U Ω (.ofMul (π.map (algebraMap K L).toMonoidHom)) :=
    _root_.Units.ext (IsScalarTower.algebraMap_apply K L Ω π)
  have hπL : ordRat L A (ofBase Γ Ω (.ofMul π)) = -(w.valuation L (algebraMap K L π)).log := by
    simpa [hπ_image] using hw.ordRat_ofBase (π.map (algebraMap K L).toMonoidHom)
  have h_ord_π_L : ordRat L A (ofBase Γ Ω (.ofMul π)) = e := by
    simp [h_ord_L, h.ordRat_ofBase, hπ]
  have h_log :
      -((w.valuation L (algebraMap K L π)).log : ℚ) = w.asIdeal.ramificationIdx (𝓞 K) := by
    simp [← v.valuation_liesOver L, hπ, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot]
  obtain rfl : e = w.asIdeal.ramificationIdx (𝓞 K) := by
    exact_mod_cast h_ord_π_L.symm.trans (hπL.trans h_log)
  -- If `U` contains inertia, so does `V`, and then `e = 1`.
  refine ⟨fun hU ↦ ?_, fun hI ↦ h_unram fun g hg ↦ hI hg, h_ef.symm⟩
  -- If `decompGroup Γ A ≤ U`, the index `e * f` is `1`, so `e = f = 1`.
  obtain ⟨h_e, h_f⟩ := mul_eq_one.mp (h_ef.trans (U.relIndex_eq_one.mpr hU))
  simp [h_q, h_ord_L, h_e, h_f]

end IsPlaceOver

end DecompositionLocal

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.FinPlace end GRHReadable.New.FinPlace
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The global Artin map: product of local symbols, continuity, splitting and norms

Γ is the Galois group of an algebraic closure Ω of a number field K (`New.IsProGalois`), and
`New.QZChar.abelianLift χ` is a continuous character χ : Γ → ℚ/ℤ seen on Γ^ab, written
multiplicatively. `New.artinAt` and `New.artinMap` are the local and global Artin maps with values
in Γ^ab; `New.decompGroup` and `New.inertiaGroup` are the decomposition and inertia groups of a
valuation subring A.

* `New.IsPlaceOver.range_abelianLift_comp_artinAt`,
  `New.IsPlaceOver.artinAt_units_trivial_iff_inertiaGroup_le`: the local symbols at v give the
  values of χ on the decomposition group; those of units vanish iff χ kills inertia.
* `New.IsPlaceOver.q_eq_and_comap_ne_self_of_decompGroup_le`: v splits completely in a Galois
  extension L of K whose group Gal(Ω/L) contains the decomposition group.
* `New.abelianLift_artinMap_eq_finprod`: the global symbol is the product of the local symbols.
* `New.continuous_artinMap`: the global Artin map is continuous.
* `New.artinMap_map_adeleNorm`: the Artin maps of K and of an extension L are compatible with the
  norm.

Notions from other files:
* `New.IsPlaceOver A v`: the valuation subring A of Ω lies over the finite place v of K.
* `New.ideleAt v a` is the component at v of a finite idele a; `New.locIdele v x` is the finite
  idele with component x at v and 1 elsewhere; `New.idelesUnitOff S` is the group of finite ideles
  that are units at every place outside S.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.Module _root_.GRHReadable.New.QZChar _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.FinPlace _root_.IsGalois

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]

namespace IsPlaceOver

/- `A` is a place of `Ω` over the finite place `v` of `K` (hypothesis `h`), `χ` a character of
`Γ`, `L ⊂ Ω` a finite Galois extension of `K`, and `U` the subgroup Gal(Ω/L) of `Γ`. -/
variable {A : ClosurePlace} {v : FinPlace K} (χ : QZChar Γ)
  {L : Type*} [Field L] [EmbeddedNumberField L] [Algebra K L]
  (h : IsPlaceOver A v) [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (U : Subgroup Γ) [IsGalois K L] [IsScalarTower K L Ω] [Fact U.IsOpen] [IsProGalois U L Ω]

include h

/-! ### One place: splitting and the local symbol -/

/-- Let `L / K` be Galois with `U = Gal(Ω/L)`, and let `A` be a place of `Ω` over `v`. The number of
places of `L` over `v` times the index of `U ⊓ D` in the decomposition group `D` of `A` is
`[L : K]`. -/
lemma ncard_above_mul_relIndex_eq_finrank :
    {u : FinPlace L | u.below K = v}.ncard * U.relIndex (decompGroup Γ A) = finrank K L := by
  -- For the place `u` of `L` under `A` the index is `e f`, and `e f g = n`.
  obtain ⟨u, hu, rfl⟩ := h.exists_above (L := L)
  obtain ⟨-, -, h_index : U.relIndex (decompGroup Γ A) =
      u.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
        u.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)⟩ :=
    h.ramification_in_tower U hu
  rw [h_index, u.ncard_mul_ramificationIdx_mul_inertiaDeg]

variable {U}

/-- Let `L / K` be Galois with `U = Gal(Ω/L)`, and let `A` be a place of `Ω` over `v` whose
decomposition group lies in `U`. Then `v` splits completely: a place `u` of `L` over `v` has the
residue cardinality of `v`, and no nontrivial element of `Gal(L/K)` fixes `u`. -/
lemma q_eq_and_comap_ne_self_of_decompGroup_le (h_dec : decompGroup Γ A ≤ U) (u : FinPlace L)
    (hu : u.below K = v) :
    u.q = v.q ∧ ∀ σ : Gal(L/K), σ ≠ 1 → u.comap σ ≠ u := by
  -- The index in `ncard_above_mul_relIndex_eq_finrank` is `1`, so there are `n = [L : K]` places
  -- over `v`.
  have h_card : {u : FinPlace L | u.below K = v}.ncard = finrank K L := by
    simp [← h.ncard_above_mul_relIndex_eq_finrank (L := L) U, Subgroup.relIndex_eq_one.mpr h_dec]
  refine ⟨?_, fun σ hσ h_fix ↦ hσ ?_⟩
  · -- In `e f g = n` (`ncard_mul_ramificationIdx_mul_inertiaDeg`) we have `g = n`, so the residue
    -- degree `f` is `1`, and the norm of `u` is the norm of `v` to the power `f`.
    have h_efg := u.ncard_mul_ramificationIdx_mul_inertiaDeg (K := K)
    have h_ef : u.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
        u.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) = 1 := by
      rw [hu, h_card] at h_efg
      simpa [finrank_pos.ne'] using h_efg
    obtain ⟨-, h_f⟩ := mul_eq_one.mp h_ef
    simp [← hu, ← (u.below K).asIdeal.absNorm_pow_inertiaDeg, h_f]
  · -- The orbit of `u` contains all `[L : K]` places over `v`, so the orbit map is injective.
    let orbit (σ : Gal(L/K)) : FinPlace L := u.comap σ
    have h_le : Nat.card Gal(L/K) ≤ (range orbit).ncard := by
      rw [card_aut_eq_finrank, ← h_card]
      exact ncard_le_ncard fun u' hu' ↦ exists_gal_comap_eq (hu.trans hu'.symm)
    have h_inj : Function.Injective (rangeFactorization orbit) :=
      (rangeFactorization_surjective.bijective_of_nat_card_le h_le).injective
    exact h_inj (Subtype.ext h_fix)

end IsPlaceOver

/-! ### The global Artin map -/

/- `χ` is a character of `Γ` and `L` a number field over `K`. -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_sum _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_normNegOne_mul_self _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.SUnit end GRHReadable.New.SUnit
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real place symbols, the second inequality and Albert–Brauer–Hasse–Noether

Let `K` be a number field and let `Γ` act as the Galois group of `Ω/K`, where `Ω` (`New.Ω`) is the
algebraic closure of `ℚ`. The first section treats complex conjugations in `Γ` and the symbols of
totally positive elements of `K`. The second section proves the second inequality for a Galois
extension `L / K`; the proof compares Dirichlet densities of primes of degree one. In the last
section `L` is the field cut out by a character `χ` of `Γ`; it treats local norms and Artin symbols,
proves Hasse's norm theorem in prime degree when the real places of `K` stay real in `L` and deduces
the Albert–Brauer–Hasse–Noether theorem.

## Main definitions and results

* `New.IsTotallyPositive.exists_resH2_cyclicClass_eq_zero`: the symbol of a totally positive `x`
  restricts to zero on an open subgroup containing every complex conjugation.
* `New.second_inequality`: for `L / K` Galois, an open subgroup `W` of the finite ideles that
  contains the totally positive principal ideles and the norms from `L` has index at most `[L : K]`.
  Each of its cosets contains the uniformiser idele `ϖ_v` for infinitely many `v` of prime norm
  (`New.frequently_prime_uniformizer_div_mem_of_adeleNorm_mem`).
* `New.exists_hasPrimeDensity_addChar_uniformizer`: the values of a character `f` of the quotient by
  `W` at the `ϖ_v` have mean `1 - m` if `f` is trivial and `-m` otherwise, for some `m : ℕ`.
* `New.exists_localNorm_of_abelianLift_artinAt`: an element of a completion with trivial local
  symbol is a local norm.
* `New.albert_brauer_hasse_noether`: a class in H²(Γ, Ωˣ) is zero if it dies at every finite place
  and over a finite extension in which the real places stay real.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab: the Artin map to the abelianised decomposition
  group of the chosen place above v, followed by the map induced by inclusion.

## Relation to the literature

Known result: Global class field theory, comprising Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, with real places handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, with the auxiliary character chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

See also `Lib.ClassField.Places.LocalFields` and `Lib.ClassField.HeckeL.ContinuationAtOne`.
-/

/-!
## Symbols of totally positive elements at the real places

`New.IsComplexConj c` says that `c` acts as complex conjugation under some embedding of `Ω` in `ℂ`.
`New.cyclicClass _ χ w` is the class in `H²` of the cocycle `(g, h) ↦ carry (χ g) (χ h) • w`, which
stands for `δχ ∪ w`. For `w` coming from `x : Kˣ` with coefficients `Ωˣ`, it is the symbol `(χ, x)`.
-/

namespace New

open _root_.NumberField _root_.Complex _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.DiscreteModule _root_.NumberField.ComplexEmbedding _root_.NeZero _root_.PadicInt _root_.Units _root_.NumberField.Units

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K]

variable {c : Γ} [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

/-- For a character `χ` of `Γ` and a totally positive `x : Kˣ` there is an open subgroup `U` that
(a) contains every complex conjugation (the real places of `K` stay real in its fixed field)
and (b) on which the symbol `(χ, x) ∈ H²(Γ, Ωˣ)` restricts to zero. Here `Ω` is the field `New.Ω`,
the algebraic closure of `ℚ`, on which `Γ` acts as the Galois group over `K`. -/
lemma IsTotallyPositive.exists_resH2_cyclicClass_eq_zero {χ : ↥(QZChar Γ)} {x : Kˣ}
    (hx : IsTotallyPositive x.val) :
    ∃ U : OpenSubgroup Γ,
      (∀ c : Γ, IsComplexConj c → c ∈ U) ∧
      (unitsModule Γ).resH2 U
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) = 0 := by
  -- Take a square root `y` of `x` in `Ω`. The symbol `(χ, y ^ 2)` dies on the elements that fix
  -- `y` and lie in the kernel of `χ + χ`, and every complex conjugation is among them.
  obtain ⟨y, hy⟩ : ∃ y : DiscreteUnits Ω, 2 • y = (DiscreteUnits.ofBase Γ Ω (.ofMul x)).val :=
    exists_nsmul _ two_ne_zero
  let U : OpenSubgroup Γ := ⟨_, G.isOpen_stabilizer (y.toMul : Ω)⟩ ⊓ ⟨_, isOpen_ker (χ + χ)⟩
  have h_on_U (g : U.toSubgroup) : (unitsModule Γ).ρ g y = y ∧ 2 • χ.val g = 0 := by
    obtain ⟨hg_fix, hg_ker⟩ := g.property
    exact ⟨DiscreteUnits.ext hg_fix, (two_nsmul _).trans hg_ker⟩
  refine ⟨U, fun c hc ↦ ⟨?_, ?_⟩, resH2_cyclicClass_eq_zero hy h_on_U⟩
  · -- The square of `j y` is the value of `x` at a real embedding, which is positive; so `j y` is
    -- real and `c` fixes `y`.
    obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ x : Ω, j (c • x) = star (j x) := hc
    let φ : K →+* ℝ := (isReal_comp_algebraMap hj).embedding
    have h_sq : j (y.toMul : Ω) ^ 2 = φ x := by
      simpa [φ, toMul_nsmul, val_pow_eq_pow_val] using
        congrArg (fun z : DiscreteUnits Ω ↦ j (z.toMul : Ω)) hy
    have h_real : (j (y.toMul : Ω)).im = 0 := by simpa [← sq_nonneg_iff, h_sq] using (hx φ).le
    exact j.injective ((hj _).trans (conj_eq_iff_im.mpr h_real))
  · -- `χ c + χ c = χ (c * c) = 0`, as `c` is an involution.
    exact map_mul_eq_one (toHom χ) hc.mul_self

/-- A totally complex field `K` has no complex conjugation `c` (`hc`) in `Γ`: it would give a real
embedding of `K`. -/
lemma IsComplexConj.false_of_isTotallyComplex (hc : IsComplexConj c) [t : IsTotallyComplex K] :
    False := by
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ x : Ω, j (c • x) = star (j x) := hc
  exact t.complexEmbedding_not_isReal _ (isReal_comp_algebraMap hj)

end New

/-! ## The second inequality and equidistribution of primes in norm cosets -/

/-!
## Albert–Brauer–Hasse–Noether with a stronger hypothesis at real places

Γ is the Galois group of an algebraic closure Ω of a number field K, and χ is a character of Γ
(`New.QZChar`). L is the field cut out by χ, that is, the fixed field of its kernel. The local
symbol of x at v is `New.QZChar.abelianLift χ (New.artinAt Γ v x)`, and `New.adeleNorm` is the
adelic norm.
-/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField _root_.GRHReadable.New.Cohomology _root_.Units _root_.NumberField.Units _root_.NeZero _root_.Algebra _root_.Ideal.Algebra _root_.GRHReadable.New.QZChar

variable {Γ K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] {χ : QZChar Γ} [IsProGalois (ker χ) L Ω]

open _root_.NumberField.InfinitePlace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.SUnit _root_.GRHReadable.New.DiscreteModule _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function

omit [NumberField K] [NumberField L] in
/-- If `χ` kills all complex conjugations, the real places stay real in the field `L` it cuts out:
`L / K` is unramified at the infinite places. -/
lemma isUnramifiedAtInfinitePlaces_of_mem_ker (hc : ∀ c : Γ, IsComplexConj c → c ∈ ker χ) :
    IsUnramifiedAtInfinitePlaces K L := by
  refine ⟨(comap_surjective (K := Ω)).forall.mpr ?_⟩
  rintro ⟨_, j, rfl⟩
  refine isUnramified_iff.mpr ((isReal_or_isComplex _).imp_left fun h_real ↦ ?_)
  -- If `j` is real on `K`, it differs from its conjugate by a complex conjugation `g` fixing `L`.
  replace h_real : (InfinitePlace.mk (j.comp (algebraMap K Ω))).IsReal := by
    rwa [IsScalarTower.algebraMap_eq K L Ω]
  obtain ⟨g, hg⟩ : ∃ g : Γ, ∀ x : Ω, j (g • x) = star j x :=
    exists_apply_smul_eq_of_comp_algebraMap_eq Γ j (star j) (isReal_mk_iff.mp h_real).symm
  exact ⟨_, isReal_comp_algebraMap (c := (⟨g, hc g ⟨j, hg⟩⟩ : ker χ)) hg, rfl⟩

attribute [local simp] _root_.GRHReadable.New.map_adeleNorm_principalIdele
/-- Let `L / K` be Galois of prime degree `l`, cut out by `χ`. A finite place `v` of `K` either
splits into `l` places of `L`, and the local symbol `χ ∘ artinAt Γ v` takes one value, or has one
place above it, and the local symbol takes `l` values. In both cases
`#(range of the local symbol) ^ (l - 1) * l ^ #(places above v) = l ^ l`. -/
lemma card_range_abelianLift_comp_artinAt [IsGalois K L] {l : ℕ} (hl : l.Prime)
    (hL : Module.finrank K L = l) (v : FinPlace K) :
    Nat.card ((abelianLift χ).comp (artinAt Γ v)).range ^ (l - 1) *
      l ^ {w : FinPlace L | w.below K = v}.ncard = l ^ l := by
  -- The local symbol has the same range as `χ` on the decomposition group, and the number of places
  -- above `v` times the order of this range is the prime `l`.
  have h_mul : {w : FinPlace L | w.below K = v}.ncard *
      (ker χ).relIndex (decompGroup Γ (placeOver v)) = l :=
    (v.isPlaceOver_placeOver.ncard_above_mul_relIndex_eq_finrank (ker χ)).trans hL
  rw [v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt, ← relIndex_ker]
  rw [← h_mul] at hl
  rcases Nat.prime_mul_iff.mp hl with ⟨-, h_range_one⟩ | ⟨h_range_prime, h_one_place⟩
  · -- `v` splits into `l` places, and the local symbol takes one value.
    simp [← h_mul, h_range_one]
  · -- One place lies above `v`, and the local symbol takes `l` values.
    simp [← h_mul, h_one_place, h_range_prime.pos]

/-- The local count in Hasse's norm theorem. Let `L / K` be Galois of prime degree `l`, cut out by
`χ`, and let `S` be a finite set of finite places of `K`, with a finite set `T` of places of `L`
above it (`hT`). Then the index `i` of the kernel of the local symbols at `S` in the ideles that
are units off `S` satisfies `i ^ (l - 1) * l ^ #T = (l ^ l) ^ #S`. -/
lemma relIndex_ker_localSymbols_pow_mul_pow [IsGalois K L]
    (hl : (Module.finrank K L).Prime) (S : Finset (FinPlace K))
    (hT : (FinPlace.comap (algebraMap K L) ⁻¹' (S : Set (FinPlace K))).Finite) :
    (localSymbols χ S).ker.relIndex (idelesUnitOff S) ^ (Module.finrank K L - 1) *
        Module.finrank K L ^ (FinPlace.comap (algebraMap K L) ⁻¹' (S : Set (FinPlace K))).ncard =
      (Module.finrank K L ^ Module.finrank K L) ^ #S := by
  classical
  -- The local symbols map `idelesUnitOff S` onto the product of their ranges: use ideles with one
  -- component.
  have h_onto : (idelesUnitOff S).map (localSymbols χ S) = ⊤ := by
    refine (eq_top_iff' _).mpr fun a ↦ pi_mem_of_mulSingle_mem a fun v ↦ ?_
    obtain ⟨y, hy⟩ : ∃ y, (abelianLift χ).comp (artinAt Γ v) y = a v := (a v).prop
    refine ⟨locIdele v.val y, ?_, eq_update_iff.mpr ?_⟩
    · simp +contextual [← and_forall_ne v.val]
    · unfold localSymbols
      aesop
  -- So the index of the kernel is the order of the product of the ranges.
  have h_index : (localSymbols χ S).ker.relIndex (idelesUnitOff S) =
      ∏ v ∈ S, Nat.card ((abelianLift χ).comp (artinAt Γ v)).range := by
    rw [relIndex_ker, h_onto, card_top, Nat.card_pi, ← prod_coe_sort S]
  -- `T` is the union of the fibres over `S`.
  have h_card : (FinPlace.comap (algebraMap K L) ⁻¹' (S : Set (FinPlace K))).ncard =
      ∑ v ∈ S, {w : FinPlace L | w.below K = v}.ncard :=
    card_preimage_eq_sum_card_image_eq fun v hv ↦ hT.subset fun w (hw : _ = v) ↦ by simpa [hw]
  -- Multiply the local counts `card_range_abelianLift_comp_artinAt` over `S`.
  rw [h_index, h_card, ← prod_pow, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_eq_pow_card fun v _ ↦ card_range_abelianLift_comp_artinAt hl rfl v

/-- Hasse's norm theorem in prime degree. Let `L / K` be Galois of prime degree, cut out by `χ`, and
let `χ` kill every complex conjugation. If `x` in `Kˣ` has trivial local symbol
`χ (artinAt Γ v x)` at every finite place `v` of `K`, then `x` is the norm of some `z` in
`Lˣ`. -/
lemma exists_map_norm_eq_of_abelianLift_artinAt_eq_one [IsGalois K L]
    (hl : (Module.finrank K L).Prime) (hc : ∀ c : Γ, IsComplexConj c → c ∈ ker χ) {x : Kˣ}
    (hx : ∀ v : FinPlace K, abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1) :
    ∃ z : Lˣ, z.map (Algebra.norm K) = x := by
  classical
  -- For `S` large let `τ` be the tuple of the local symbols at `S`. Among the `S`-units, the norms
  -- lie in the kernel of `τ`, and a count shows that the two groups have the same index.
  -- `S` holds the ramified places, the divisor of `x`, the divisors of the norms of ideles `rep c`
  -- that represent the ideal classes of `L`, and generators of the class group of `K`.
  obtain ⟨cl, h_cl : cl.ker = principalIdele.range ⊔ idelesUnitOff ∅⟩ :=
    exists_idele_classGroup_hom (K := L)
  let rep : ClassGroup (𝓞 L) → (𝔸f L)ˣ := invFun cl
  have h_rep : (⋃ c : ClassGroup (𝓞 L), {v | Valued.v (adeleNorm K L (rep c).val v) ≠ 1}).Finite :=
    Set.finite_iUnion fun c ↦ finite_setOf_valued_val_ne_one (.map (adeleNorm K L) (rep c))
  obtain ⟨S, hS : S.Finite, h_sub, h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤⟩ :=
    exists_superset_sup_idelesUnitOff_eq_top
      ((h_rep.union (finite_ramified (isOpen_ker χ))).union
        (finite_setOf_valued_val_ne_one (principalIdele x)))
  obtain ⟨S, rfl⟩ : ∃ s' : Finset (FinPlace K), s' = S := hS.exists_finset_coe
  have h_off (v : FinPlace K) (hv : v ∉ SetLike.coe S) :
      ((∀ c : ClassGroup (𝓞 L), Valued.v (adeleNorm K L (rep c).val v) = 1) ∧
        ∀ A : ClosurePlace, IsPlaceOver A v → inertiaGroup Γ A ≤ ker χ) ∧
      v.valuation K x.val = 1 := by
    simpa using Set.notMem_subset h_sub hv
  let τ : (𝔸f K)ˣ →* (i : S) → ((abelianLift χ).comp (artinAt Γ i)).range := localSymbols χ S
  have h_norm (y : (𝔸f L)ˣ) : τ (Units.map (adeleNorm K L) y) = 1 :=
    funext fun _ ↦ Subtype.ext (abelianLift_artinAt_eq_one_of_mem_closure adeleNorm_mem_closure)
  -- Second inequality: the group `W = Kˣ (ker τ ∩ idelesUnitOff S)` is open and contains all norms,
  -- as every idele of `L` is `rep c` times a principal idele times a unit idele; so the index of
  -- `W` is at most the degree `l`.
  let W : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ τ.ker ⊓ idelesUnitOff S
  have h_open : IsOpen (SetLike.coe W) := by
    refine W.isOpen_of_mem_nhds ((eventually_artinAt_eq_one χ).mono ?_)
    rintro a ⟨h_unit, h_symbol⟩
    refine mem_sup_right ⟨funext fun v ↦ Subtype.ext (h_symbol v), ?_⟩
    exact mem_idelesUnitOff.2 fun v _ ↦ mem_idelesUnitOff.1 h_unit v (Set.notMem_empty v)
  have h_norms (y : (𝔸f L)ˣ) : Units.map (adeleNorm K L) y ∈ W := by
    obtain ⟨_, ⟨z, rfl⟩, u, hu, h_eq⟩ :
        ∃ a ∈ principalIdele.range, ∃ u ∈ idelesUnitOff ∅, a * u = (rep (cl y))⁻¹ * y :=
      mem_sup.mp (h_cl.le (cl.eq_iff.mp (invFun_eq ⟨y, rfl⟩).symm))
    rw [← mul_eq_of_eq_inv_mul h_eq, mul_rotate', map_mul]
    -- The norm of `rep (cl y)` times a unit idele is killed by `τ` and is a unit off `S`.
    have hu_val (w : FinPlace L) : Valued.v (u.val w) = 1 :=
      mem_idelesUnitOff.1 hu w (Set.notMem_empty w)
    exact Subgroup.mul_mem_sup (by simp)
      (by simp +contextual [h_norm, h_off, v_adeleNorm_eq_one, hu_val])
  have h_index : W.index ≤ Module.finrank K L :=
    index_le_finrank_of_adeleNorm_mem L h_open (fun y _ ↦ mem_sup_left ⟨y, rfl⟩) h_norms
  set l : ℕ := Module.finrank K L
  let T : Set (FinPlace L) := FinPlace.comap (algebraMap K L) ⁻¹' S
  have hT : T.Finite := by simpa using tendsto_place_comap_cofinite _ hS.compl_mem_cofinite
  let E : Subgroup Kˣ := (SetLike.coe S).unit K
  let N : Subgroup Kˣ := (T.unit L).map (Units.map (norm K))
  -- The local count: the index of `τ.ker` among the units off `S`.
  have h_local : τ.ker.relIndex (idelesUnitOff S) ^ (l - 1) * l ^ T.ncard = (l ^ l) ^ #S :=
    relIndex_ker_localSymbols_pow_mul_pow (χ := χ) hl S hT
  -- Compare with Tate's formula; the infinite places contribute the same power of `l`.
  have h_count : N.relIndex E * l = τ.ker.relIndex (idelesUnitOff S) := by
    have h_unr (w : FinPlace L) (hw : w.below K ∉ SetLike.coe S) :
        w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
      have h_above : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
      obtain ⟨⟨-, h_inertia⟩, -⟩ := h_off (w.below K) hw
      obtain ⟨-, h_unramified : inertiaGroup Γ (placeOver w) ≤ ker χ → _ = 1, -⟩ :=
        h_above.isPlaceOver_below.ramification_in_tower (ker χ) h_above
      exact h_unramified (h_inertia _ h_above.isPlaceOver_below)
    have h_tate : (N.relIndex E * l) ^ (l - 1) * l ^ (T.ncard + Fintype.card (InfinitePlace L)) =
        (l ^ l) ^ ((S : Set (FinPlace K)).ncard + Fintype.card (InfinitePlace K)) :=
      relIndex_norm_unit_pow hl rfl hS h_gen h_unr rfl
    rw [Set.ncard_coe_finset, pow_add (l ^ l), ← h_local, mul_assoc, ← pow_mul, ← pow_add,
      (isUnramifiedAtInfinitePlaces_of_mem_ker hc).card_infinitePlace K L, mul_comm l] at h_tate
    exact (pow_left_inj hl.pred_pos.ne').mp (mul_right_cancel₀ (pow_ne_zero _ hl.ne_zero) h_tate)
  -- By `relIndex_mul_index_sup` the right side of `h_count` is `W.index ≤ l` times the index of the
  -- kernel.
  have h_le : N.relIndex E ≤ (τ.ker.comap principalIdele).relIndex E := by
    grw [← Nat.mul_le_mul_right_iff hl.pos, h_count,
      ← relIndex_mul_index_sup h_gen principalIdele_mem_idelesUnitOff, h_index]
  -- So `N` is all of the kernel of `τ` on the `S`-units, which contains `x`.
  have h_ker : N ≤ τ.ker.comap principalIdele := by
    rintro _ ⟨z, -, rfl⟩
    rw [Subgroup.mem_comap, ← map_adeleNorm_principalIdele]
    exact h_norm (principalIdele z)
  -- Index zero would make the left side of `h_local` vanish.
  have h_finite : (N.subgroupOf E).FiniteIndex := ⟨fun h_zero : N.relIndex E = 0 ↦ by
    simp [← h_count, h_zero, Nat.sub_ne_zero_of_lt hl.one_lt, eq_comm] at h_local⟩
  have h_eq : N.subgroupOf E = (τ.ker.comap principalIdele).subgroupOf E :=
    (comap_mono (f := E.subtype) h_ker).eq_of_not_lt fun h ↦ h_le.not_gt (index_strictAnti h)
  obtain ⟨z, -, hz⟩ : x ∈ N :=
    h_eq.ge (x := ⟨x, fun v hv ↦ (h_off v hv).right⟩) (funext fun v ↦ Subtype.ext (hx v))
  exact ⟨z, hz⟩

/-- Albert–Brauer–Hasse–Noether. Let α be a class in H²(Γ, Ωˣ), where Γ acts as the Galois group of
`New.Ω` (the algebraic closure of ℚ) over the number field K. If α restricts to zero on the
decomposition group of every place of Ω over a finite place of K (`h_dec`) and on an open subgroup
U of Γ containing all complex conjugations (`h_conj`, `h_res`: over an extension in which the real
places stay real), then α = 0. -/
lemma albert_brauer_hasse_noether (α : (unitsModule Γ).H2)
    (h_dec : ∀ {A : ClosurePlace} {v : FinPlace K}, IsPlaceOver A v →
      (unitsModule Γ).resH2 (decompGroup Γ A) α = 0)
    (U : OpenSubgroup Γ) (h_conj : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U α = 0) :
    α = 0 := by
  -- Reduce to the case where `U` is normal of prime index.
  wlog hU : U.Normal ∧ U.index.Prime with h_step
  · -- `α` dies on the normal core `W` of `U`; climb to `Γ` in steps `V ≤ U'` of prime index
    -- (`mem_of_prime_step`), applying the reduced case over the fixed field of `U'`.
    have h_finiteIndex : U.toSubgroup.FiniteIndex := U.finiteIndex_of_finite_quotient
    let W : OpenSubgroup Γ :=
      ⟨U.normalCore, isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ U.isClosed)⟩
    -- Restriction to `W` factors through restriction to `U`.
    have h_factor : (unitsModule Γ).resH2 W α =
        (pairMapH2 (.mk (inclusion U.normalCore_le)) .id) ((unitsModule Γ).resH2 U α) := by
      induction α using QuotientAddGroup.induction_on
      rfl
    have hW : (unitsModule Γ).resH2 W α = 0 := by rw [h_factor, h_res, map_zero]
    refine mem_of_prime_step ⊥ hW fun U' V hV _ h_le h_index s hs h_resV ↦ ⟨s, hs, ?_⟩
    obtain rfl : s = 0 := hs
    rw [sub_zero] at h_resV ⊢
    refine h_step ((unitsModule Γ).resH2 U' α) ?_ V ?_ h_resV ⟨hV, h_index⟩
    · -- `α` dies on the decomposition group in `Γ`, so on its intersection with `U'`, which is the
      -- decomposition group in `U'`.
      intro A v hA
      refine resH2_subgroupOf_eq_zero_symm (M := unitsModule Γ) (U := U') (V := decompGroup Γ A) ?_
      rw [h_dec hA.isPlaceOver_below, map_zero]
    · -- The conjugates of a complex conjugation are complex conjugations, so lie in `U`.
      rintro g ⟨j, hj⟩
      refine h_le fun b ↦ h_conj _ ⟨j.comp (toRingHom _ _ b⁻¹), fun x ↦ ?_⟩
      -- `b⁻¹ • (b g b⁻¹) • x = g • (b⁻¹ • x)`, so this is `hj` at `b⁻¹ • x`.
      simpa [mul_smul, Subgroup.smul_def] using hj (b⁻¹ • x)
  -- Now `U` is the kernel of a character `χ`, so `α` is a symbol `(χ, x)` (`cyclicClass_spec`). The
  -- local symbols of `x` are trivial, so `x` is a norm.
  obtain ⟨h_normal, h_prime⟩ := hU
  obtain ⟨U, hU_open⟩ := U
  obtain ⟨χ, rfl⟩ : ∃ χ : QZChar Γ, ker χ = U :=
    exists_ker_eq_of_isCyclic ⟨U, hU_open⟩ (isCyclic_of_prime_card (hp := ⟨h_prime⟩) rfl)
  obtain ⟨x, rfl⟩ : ∃ x : Kˣ, α = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (.ofMul x)) :=
    ((cyclicClass_spec χ).left α).mp h_res
  have h_symbol (v : FinPlace K) :
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 :=
    v.isPlaceOver_placeOver.abelianLift_artinAt_eq_one_iff.mpr (h_dec v.isPlaceOver_placeOver)
  exact (cyclicClass_eq_zero_iff_norm (L := fixedFieldOf (ker χ)) x).mpr
    (exists_map_norm_eq_of_abelianLift_artinAt_eq_one (by rwa [finrank_fixedFieldOf]) h_conj
      h_symbol)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ArtinReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Artin's reciprocity law and the sign law

Global reciprocity for a number field `K` with absolute Galois group `Γ`, on finite ideles.

## Overview of this theory

Class field theory, local duality and Hecke `L`-functions, in the cases that the proof uses. Here
`K` is a number field and `Γ` an absolute Galois group.

* `New.IsHeckeOfType.eulerProd_ne_zero`: for a Hecke character `ψ` of `K` whose infinity type is
  given by an integer at each infinite place, with `ψ ^ 2 ≠ 1`, and a finite set `S` of primes, the
  partial `L`-function `L^S(s, ψ)` is nonzero for real `s ≥ 1`.
* `New.IsLocalGalois.classOfInvariant_bijective`: for a henselian local field `k` of characteristic
  `0`, not necessarily complete, the map from `ℚ/ℤ` to `H²(Γ, k̄ˣ)` is bijective. So the Brauer
  group of `k` is `ℚ/ℤ`.
* `New.exists_comp_artinMap`: for totally complex `K`, a continuous homomorphism from the finite
  ideles `𝔸_fˣ` to a `T₁` group that is trivial on `Kˣ` factors continuously through `Art`.
* `New.card_mul_card_le_of_orthogonal`: let `k` be local with valuation ring `O`, `l` a prime with
  `#(O/l) = l ^ d`, and `M` a finite Galois module killed by `l ^ r`. Suppose `M` is fixed by a
  subgroup `Q` containing an `l`-power of every element. If groups of 1-cocycles `X` in
  `Hom(M, k̄ˣ)` and `W` in `M` are orthogonal under cup product, then `#X · #W ≤ #M ^ (2 + d)`.
* `New.RelationSetting.exists_card_cocycles_le`: let `K` be totally complex and `M` finite, killed
  by `ℓ ^ r`, unramified outside a finite set `S`, with local conditions at `S` that contain the
  coboundaries. Relations are equivariant homomorphisms from an open normal subgroup `U` to the dual
  of `M` that obey the reciprocity law at the primes split for `U`. If some element is central
  modulo `U`, fixes the roots of unity of `ℓ`-power order and fixes no nonzero vector, the number of
  relations is bounded from below by the number of Selmer cocycles and the local terms.

These replace local and global class field theory (finite ideles only, no Weil group), local Tate
duality and the Greenberg–Wiles formula (inequalities for cocycles; no perfect pairing, no dual
Selmer group), and the continuation of Hecke `L`-functions (infinity type given by integers, real
`s` only).

`Places` and `GaloisCohomology` give the setting. `Local` builds the invariant and the local Artin
map, and `LocalDuality` counts by Kummer theory and dévissage. In `Global`, prime densities from
`HeckeL` give the second inequality. This gives Chebotarev and, with Tate's index formula for
`S`-units, Albert–Brauer–Hasse–Noether. Norm and existence theorems come next. `GreenbergWiles`
counts cocycles by `S`-units and power residue reciprocity. `Grunwald`, `Avatar` and
`HeckeCharacter` hold applications. `New.exists_avatar` is in `Lib.PadicHodge.Characters`.

## This file

* `New.artin_reciprocity`: if the symbol `(ξ, x)` dies on an open subgroup containing the complex
  conjugations, the character `ξ` kills the Artin symbol of `x ∈ Kˣ`. This applies when `ξ` kills
  the conjugations (`New.abelianLift_artinMap_principalIdele_eq_one`) or `x` is totally positive
  (`New.artinMap_principalIdele_eq_one_of_isTotallyPositive`).
* `New.abelianLift_artinMap_principalIdele_eq_one_iff`: the sign law for characters nontrivial on
  all conjugations.

The case `K(μ_q)` is `New.artin_reciprocity_cyclotomic`. Characters `χ : New.QZChar Γ` are
continuous with values in `ℚ/ℤ`. `New.QZChar.abelianLift χ` is the induced map on the
abelianisation, written multiplicatively. `artinMap Γ (principalIdele x)` is the Artin symbol of the
finite idele of `x`. Only `Γ` is an explicit argument of `artinMap`; `ideleAt v` takes the component
at `v` of an idele. There are no components at the real places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K (Ω the fixed algebraic
  closure of ℚ; `EmbeddedNumberField K` puts the number field `K` inside Ω) as its Galois group,
  with open stabilisers.
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(Γ, M) of a character χ : Γ → ℚ/ℤ and an
  invariant w; here M = Ωˣ (`New.unitsModule`), and `DiscreteUnits.ofBase` sends `x ∈ Kˣ` to an
  invariant of Ωˣ, and `resH2` restricts classes to a subgroup.
* `New.artinAt`: The local Artin map K_v^× → Γ^ab, through the decomposition group of the chosen
  valuation subring `New.placeOver v` over v.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Algebra _root_.IsCyclotomicExtension _root_.GRHReadable.New.Cohomology _root_.MulSemiringAction _root_.NumberField.HeightOneSpectrum _root_.Polynomial _root_.GRHReadable.Valuation _root_.Valuation _root_.IsAlgClosed _root_.ZMod

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- Artin's law for `K(μ_q)`, `q` an odd prime. Some character `χ` (a) has the same kernel as the
cyclotomic character modulo `q`, and (b) kills the Artin symbol of the finite idele of `x ∈ Kˣ`
exactly when the norm of `x` to `ℚ` is positive. The norm carries the law down to `ℚ`, where `-1`
and the primes generate: `q = N (ζ - 1)`, and a unit at `q` multiplies `ζ - 1` by its residue. -/
lemma artin_reciprocity_cyclotomic {q : ℕ} [P : Fact q.Prime] (hq : Fact (2 < q)) :
    ∃ χ : QZChar Γ,
      ker χ = (cyclotomicCharMod Ω q).ker ∧
      ∀ x : Kˣ, abelianLift χ (artinMap Γ (principalIdele x)) = 1 ↔ 0 < Algebra.norm ℚ x.val := by
  classical
  -- We prove the law for `ℚ` and a character `ξ` of `Gal(Ω/ℚ)`, then pull `ξ` back to `Γ`.
  obtain ⟨ξ, hξ⟩ : ∃ ξ : QZChar Gal(Ω/ℚ), ker ξ = cycloGalGroup q :=
    exists_ker_eq_of_isCyclic ⟨cycloGalGroup q, isOpen_ker_cyclotomicCharMod.out⟩
      (isCyclic_of_injective _ (QuotientGroup.kerLift_injective _))
  -- `v` is the place of `q`: `q` is a uniformiser at `v` and a unit at the other places.
  obtain ⟨v, ⟨rfl, hq_unit⟩, hq_val, -⟩ := exists_rat_place_of_prime P.out
  have h_over (w : FinPlace ℚ) : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  have h_frob (w : FinPlace ℚ) : ∃ σ : Gal(Ω/ℚ), IsFrob (placeOver w) w.q σ :=
    (h_over w).exists_isFrob Gal(Ω/ℚ)
  choose σ hσ using h_frob
  -- `F x` and `Floc w x` are the values of `ξ` on the global symbol and on the symbol at `w`.
  let F : ℚˣ →* Multiplicative QZ := (abelianLift ξ).comp ((artinMap _).comp principalIdele)
  let Floc (w : FinPlace ℚ) (x : ℚˣ) : Multiplicative QZ :=
    abelianLift ξ (artinAt _ w (ideleAt w (principalIdele x)))
  -- From here on `q` is `v.q`. At a place `A` over `v` one has `(ζ - 1) ^ (q - 1) * ε = q` with a
  -- unit `ε`. For a `(q - 1)`-th root `η` of `ε`, `(ζ - 1) * η` is a `(q - 1)`-th root of `q`.
  let A : ClosurePlace := placeOver v
  have h_unif : IsUniformiser A (v.q : ℚ) := (h_over v).isUniformiser_iff.mpr hq_val
  have h_pos : 0 < v.q - 1 := tsub_pos_of_lt P.out.one_lt
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ v.q := HasEnoughRootsOfUnity.prim
  obtain ⟨ε, hε⟩ : ∃ ε : Aˣ, (ζ - 1) ^ (v.q - 1) * ε = v.q := by
    have h_lift_eq : algebraMap (𝓞 Ω) Ω hζ.toInteger = ζ := hζ.coe_toInteger
    simpa [Associated, Subtype.ext_iff, h_lift_eq] using
      (Rat.associated_zeta_sub_one_pow_prime _ hζ).map
      ((algebraMap (𝓞 Ω) Ω).codRestrict A (algebraMap_ringOfIntegers_mem A))
  obtain ⟨η, hη⟩ : ∃ η : Ω, η ^ (v.q - 1) = ε := exists_pow_nat_eq (ε : Ω) h_pos
  have hη_unit : A.valuation η = 1 := by simpa [h_pos.ne', ← hη] using A.valuation_unit ε
  have h_root : ((ζ - 1) * η) ^ (v.q - 1) = algebraMap ℚ Ω v.q := by simp [mul_pow, hη, hε]
  have hζ_cong : A.valuation (ζ - 1) < 1 := by
    simpa [← hε, pow_lt_one_iff h_pos.ne'] using
      (mod_cast h_unif.valuationVia_lt_one : A.valuation v.q < 1)
  -- The symbol at `v` of an integer `k` that is a unit at `v` acts on `ζ` as the power `k`.
  have h_tame (k : ℤ) (g : Gal(Ω/ℚ)) (x : ℚˣ) (hu : v.valuation ℚ x = 1) (hx : x.val = k) :
      Floc v x = toHom ξ g ↔ k = (cyclotomicCharMod Ω v.q g).val :=
    abelianLift_artinAt_eq_toHom_iff_of_tame hξ hq.out h_unif hζ hζ_cong hη_unit h_root k g x hu hx
  -- At the places `w ≠ v` the character `ξ` is unramified.
  have hq_val' (w : FinPlace ℚ) (hw : w ≠ v) : (placeOver w).valuation v.q = 1 :=
    (h_over w).valuationVia_eq_one_iff.mpr (hq_unit w hw)
  have h_unr (w : FinPlace ℚ) (hw : w ≠ v) (x : ℚˣ) :
      Floc w x = .ofAdd ((w.valuation ℚ x).log • ξ.val (σ w)) :=
    (h_over w).abelianLift_artinAt_of_inertiaGroup_le_ker ξ
      (fun g hg ↦ hξ.ge (cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg (hq_val' w hw))) (hσ w) x
  -- So if `x` is a unit away from `w`, only `v` and `w` contribute to the global symbol.
  have h_two (w : FinPlace ℚ) (x : ℚˣ) (hx : ∀ u ≠ w, u.valuation ℚ x = 1) :
      F x = ∏ u ∈ {v, w}, Floc u x := by
    have h_support : Function.mulSupport (fun u ↦ Floc u x) ⊆ ({v, w} : Finset (FinPlace ℚ)) := by
      simp +contextual [subset_def, not_imp_comm, h_unr, hx]
    exact (abelianLift_artinMap_eq_finprod ξ (principalIdele x)).trans
      (finprod_eq_prod_of_mulSupport_subset (fun u ↦ Floc u x) h_support)
  have h_prime (p : ℕ) (hp : p.Prime) (h0 : (p : ℚ) ≠ 0) : F (.mk0 p h0) = 1 := by
    obtain ⟨w, ⟨rfl, hp_unit⟩, hp_val, -⟩ := exists_rat_place_of_prime hp
    rw [h_two w (.mk0 _ h0) hp_unit]
    obtain rfl | hw := eq_or_ne w v
    · -- `q` is the norm of `ζ - 1` from the field cut out by `ξ`, so its symbol vanishes.
      obtain ⟨z, hz⟩ : ∃ z : fixedFieldOf (K := ℚ) (Ω := Ω) (ker ξ), norm ℚ z = w.q := by
        rw [hξ]
        exact ⟨_,
          norm_zeta_sub_one_of_prime_ne_two _ (cyclotomic.irreducible_rat hp.pos) hq.out.ne'⟩
      simpa using abelianLift_artinAt_eq_one_of_mem_closure (subset_closure ⟨z, congrArg _ hz⟩)
    · -- For `p ≠ q` the symbol at `v` is `ξ` of a Frobenius at `p`, that at `w` its inverse.
      have h_cyc : (w.q : ℤ) = (cyclotomicCharMod Ω v.q (σ w)).val := by
        simp [(hσ w).cyclotomicCharMod_eq (hq_val' w hw)]
      have h_v : Floc v (.mk0 _ h0) = .ofAdd (ξ.val (σ w)) :=
        (h_tame w.q _ _ (hp_unit v hw.symm) rfl).mpr h_cyc
      simp [Finset.prod_pair hw.symm, h_v, h_unr w hw, hp_val]
  -- The symbol of `-1` acts on `ζ` as the power `-1`, which is not `1` as `2 < q`.
  have h_neg : F (-1) ≠ 1 := by
    simpa [h_two v, neg_one_ne_one] using h_tame (-1) 1 (-1) (by simp) rfl
  -- The Artin symbol of `x` over `K` restricts to that of its norm over `ℚ`.
  let res : Γ →ₜ* Gal(Ω/ℚ) := ⟨toAlgAut Γ ℚ Ω, continuous_of_equivariant_emb 1 fun _ _ ↦ rfl⟩
  refine ⟨comap res ξ, congrArg (Subgroup.comap res.toMonoidHom) hξ, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Γ (principalIdele x))
  have h_res : artinMap Gal(Ω/ℚ) (principalIdele (x.map (norm ℚ))) = res g := by
    rw [← map_adeleNorm_principalIdele]
    exact artinMap_map_adeleNorm hg.symm 1 (by simp) fun _ ↦ rfl
  have h_law : F (x.map (norm ℚ)) = 1 ↔ 0 < (x.map (norm ℚ)).val :=
    map_eq_one_iff_pos F h_prime h_neg (x.map (norm ℚ))
  have h_comap : (comap res ξ).val g = ξ.val (res g) := rfl
  simpa [F, h_res, ← hg, h_comap] using h_law

/-! ### The law in general -/

/-- Artin's lemma: for a Frobenius `σ` at a place `A` of `Ω` over the finite place `v` of `K` (`v.q`
the size of its residue field), a prime `l` and `m ≠ 0`, some character `χ` that satisfies the
reciprocity law has `m • χ σ` of order not prime to `l`. -/
lemma exists_reciprocity_character {A : ClosurePlace} {v : FinPlace K} (hA : IsPlaceOver A v)
    {σ : Γ} (hσ : IsFrob A v.q σ) {l m : ℕ} (hl : l.Prime) (hm : m ≠ 0) :
    ∃ χ : QZChar Γ,
      (∀ y : Kˣ, abelianLift χ (artinMap Γ (principalIdele y)) = 1) ∧
      ∀ a : ℕ, l.Coprime a → a • m • χ.val σ ≠ 0 := by
  obtain ⟨p, hp, hp_odd, h_isUnit, h_order⟩ :=
    exists_prime_dvd_orderOf hl (one_lt_pow (n := 2 * m) (by simpa) v.one_lt_q)
  have : Fact p.Prime := ⟨hp⟩
  -- Twice the character `χ` that cuts out the `p`-th roots of unity satisfies the law: its value
  -- on the symbol of `y` is that of `χ` on the symbol of `y * y`, whose norm is positive.
  obtain ⟨χ, h_ker, h_sign⟩ := artin_reciprocity_cyclotomic (Γ := Γ) (K := K) (q := p) ⟨hp_odd⟩
  have h_law (y : Kˣ) : abelianLift (χ + χ) (artinMap Γ (principalIdele y)) = 1 := by
    simpa [abelianLift_add_eq_mul] using h_sign (y * y)
  refine ⟨χ + χ, h_law, fun a ha h0 ↦ ?_⟩
  -- `σ` raises these roots to the power `v.q`, so the order of `v.q ^ (2 * m)` modulo `p`, and
  -- with it `l`, would divide `a`.
  have h_unit : A.valuation p = 1 :=
    ((isUnit_iff_coprime _ p).mp (by simpa [hm] using h_isUnit)).valuation_eq_one
      hA.valuation_q_lt_one
  have h_mem : (σ ^ (2 * m)) ^ a ∈ ker χ := by
    rw [MonoidHom.mem_ker, QZChar.toHom_apply, ofAdd_eq_one]
    simpa [QZChar.apply_pow, mul_nsmul', two_nsmul] using h0
  have h_pow : ((v.q ^ (2 * m) : ℕ) : ZMod p) ^ a = 1 := by
    simpa [Units.ext_iff, hσ.cyclotomicCharMod_eq h_unit] using h_ker.le h_mem
  exact hl.coprime_iff_not_dvd.mp ha (h_order.trans (orderOf_dvd_of_pow_eq_one h_pow))

/-- The local step of Artin's reciprocity law. Let `σ v` be a Frobenius at each place `v` of `K`,
and let `n v` be the order of `ξ` at the local Artin symbol of `x` at `v`. Let the symbol `(ξ, x)`
die on an open subgroup `U` that contains the complex conjugations, and let `χ` be a character such
that, for each `v` and each prime `l ∣ n v`, no `a • n v • χ (σ v)` with `a` prime to `l` vanishes.
Then `(ξ, x)` dies on the kernel of `χ`. -/
lemma resH2_ker_cyclicClass_eq_zero {ξ χ : QZChar Γ} {x : Kˣ} (U : OpenSubgroup Γ)
    (hU : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0)
    {σ : FinPlace K → Γ} (hσ : ∀ v : FinPlace K, IsFrob (placeOver v) v.q (σ v))
    (hχ : ∀ (v : FinPlace K) (l : ℕ), l.Prime →
      l ∣ orderOf (abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))) →
      ¬∃ a : ℕ, l.Coprime a ∧
        a • orderOf (abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))) •
          χ.val (σ v) = 0) :
    (unitsModule Γ).resH2 (⟨ker χ, isOpen_ker χ⟩ : OpenSubgroup Γ)
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0 := by
  -- Apply `albert_brauer_hasse_noether` over the fixed field of `ker χ`: the class dies locally,
  -- as the local degree at each `v` is divisible by `n v`.
  let s (v : FinPlace K) : Multiplicative QZ :=
    abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))
  refine albert_brauer_hasse_noether _ (fun {A w} hw ↦ ?_)
    (U.comap _ (subgroupIncl _).continuous_toFun) (fun g ↦ hU g)
    (DiscreteModule.resH2_subgroupOf_eq_zero_symm (congrArg _ h_res) :)
  let v : FinPlace K := w.below K
  have hv : IsPlaceOver A v := hw.isPlaceOver_below
  let V : OpenSubgroup (decompGroup Γ A) := ⟨_, isOpen_ker (comap (subgroupIncl _) χ)⟩
  -- The group `χ (decompGroup Γ A)` depends on `v` only, being the range of `χ` on the local
  -- symbols, and so contains `χ (σ v)`. Its order is the index of `V`.
  have h_frob_mem : toHom χ (σ v) ∈ (decompGroup Γ A).map (toHom χ) :=
    (hv.range_abelianLift_comp_artinAt _).le
      ((v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt _).ge ⟨_, (hσ v).left, rfl⟩)
  have h_frob : orderOf (toHom χ (σ v)) ∣ V.toSubgroup.index :=
    (orderOf_dvd_natCard _ h_frob_mem).trans (relIndex_ker ..).symm.dvd
  have h_dvd : orderOf (s v) ∣ V.toSubgroup.index :=
    dvd_of_addOrderOf_dvd_of_forall_nsmul_ne_zero (by rwa [← orderOf_ofAdd_eq_addOrderOf]) (hχ v)
  -- Restriction to `V` multiplies the local invariant, of order `n v`, by the index of `V`.
  have hr : V.toSubgroup.index • (s v).toAdd = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h_dvd
  have h_cls :
      (unitsModule (decompGroup Γ A)).resH2 V
        (classOfInvariant _ (fixedFieldOf (K := K) (decompGroup Γ A)) A (s v).toAdd) = 0 :=
    (hv.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ).left.resH2_classOfInvariant_eq_zero V
      hr
  -- The restricted class lives in `restrictTo` of the module, which is
  -- `unitsModule (decompGroup Γ A)` only after unfolding, hence `erw`.
  erw [hv.abelianLift_artinAt_principal, _root_.map_neg, neg_eq_zero] at h_cls
  exact (unitsModule ..).resH2_subgroupOf_eq_zero_symm (V := decompGroup ..) h_cls

/-- Artin's reciprocity law for the number field `K`, with `Ω` an algebraic closure of `ℚ` and
`Γ` the Galois group of `Ω/K`. If the symbol `(ξ, x) = δξ ∪ x ∈ H²(Γ, Ωˣ)` restricts to zero on an
open subgroup `U` that contains the complex conjugations, then `ξ` kills the Artin symbol of the
finite idele of `x`. -/
lemma artin_reciprocity {ξ : QZChar Γ} {x : Kˣ} (U : OpenSubgroup Γ)
    (hU : ∀ g : Γ, IsComplexConj g → g ∈ U)
    (h_res : (unitsModule Γ).resH2 U
      (cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))) = 0) :
    abelianLift ξ (artinMap Γ (principalIdele x)) = 1 := by
  -- Artin's lemma and a covering argument give a character `χ` that satisfies the law; then
  -- `(ξ, x)` dies on `ker χ` and is a symbol `(χ, y)` with the same local symbols, of product `1`.
  set α : H2 (unitsModule Γ).ρ :=
    cyclicClass (unitsModule Γ).ρ ξ (DiscreteUnits.ofBase Γ Ω (.ofMul x))
  have h_frob_exists (v : FinPlace K) : ∃ σ : Γ, IsFrob (placeOver v) v.q σ :=
    v.isPlaceOver_placeOver.exists_isFrob Γ
  choose σ hσ using h_frob_exists
  -- The local symbol `s v` is minus the local invariant of `α` (`abelianLift_artinAt_principal`).
  let s (v : FinPlace K) : Multiplicative QZ :=
    abelianLift ξ (artinAt Γ v (ideleAt v (principalIdele x)))
  let n (v : FinPlace K) : ℕ := orderOf (s v)
  have hn (v : FinPlace K) : n v ≠ 0 := (isAddTorsion (s v).toAdd).addOrderOf_pos.ne'
  have h_fin : (Function.mulSupport s).Finite := finite_mulSupport_abelianLift_artinAt ξ x
  let G : AddSubgroup (QZChar Γ) := reciprocityChars K
  have mem_G (χ : QZChar Γ) : χ ∈ G ↔ ∀ y : Kˣ, abelianLift χ (artinMap Γ (principalIdele y)) = 1 :=
    AddSubgroup.mem_iInf
  let H (i : Σ _ : FinPlace K, ℕ) : AddSubgroup G :=
    (QZChar.coprimeOrderSubgroup (σ i.fst) (n i.fst) i.snd).addSubgroupOf G
  have mem_H (v : FinPlace K) (l : ℕ) (χ : G) :
      χ ∈ H ⟨v, l⟩ ↔ ∃ a : ℕ, l.Coprime a ∧ a • n v • ((χ : QZChar Γ) : Γ → QZ) (σ v) = 0 :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, a.prop, ha⟩, fun ⟨a, ha, h0⟩ ↦ ⟨⟨a, ha⟩, h0⟩⟩
  -- By Artin's lemma these subgroups have infinite index.
  have h_index (v : FinPlace K) (l : ℕ) (hl : l.Prime) : (H ⟨v, l⟩).index = 0 := by
    by_contra h0
    obtain ⟨χ, hχ, h_ne⟩ :=
      exists_reciprocity_character v.isPlaceOver_placeOver (hσ v) hl (mul_ne_zero (hn v) h0)
    -- A multiple of `χ` by the index lies in `H ⟨v, l⟩`, which contradicts Artin's lemma.
    obtain ⟨a, ha, h_zero⟩ :=
      (mem_H v l _).mp ((H ⟨v, l⟩).nsmul_index_mem (⟨χ, (mem_G χ).mpr hχ⟩ : G))
    have h_zero' : a • (n v * (H ⟨v, l⟩).index) • χ.val (σ v) = 0 := by
      simpa [mul_smul] using h_zero
    exact h_ne a ha h_zero'
  -- Finitely many subgroups of infinite index do not cover `G`.
  obtain ⟨χ, hχ⟩ : ∃ χ : G, ∀ (v : FinPlace K) (l : ℕ), l.Prime → l ∣ n v → χ ∉ H ⟨v, l⟩ := by
    by_contra! h_cover
    -- Otherwise the `H ⟨v, l⟩` with `s v ≠ 1` and `l` a prime factor of `n v` cover `G`.
    let S : Finset (Σ _ : FinPlace K, ℕ) := h_fin.toFinset.sigma fun v ↦ (n v).primeFactors
    open _root_.Pointwise in
    have h_covers : ⋃ i ∈ S, (0 : (Σ _ : FinPlace K, ℕ) → G) i +ᵥ (H i : Set G) = univ := by
      refine eq_univ_of_forall fun χ ↦ ?_
      obtain ⟨v, l, hl, hln, hχ_mem⟩ := h_cover χ
      have hv : s v ≠ 1 := fun h_one ↦ by simp [n, h_one, hl.ne_one] at hln
      exact mem_iUnion₂.mpr ⟨⟨v, l⟩, by simp [S, hv, hl, hln, hn v], by simpa using hχ_mem⟩
    obtain ⟨⟨v, l⟩, hl, ⟨h_ne⟩⟩ :=
      AddSubgroup.exists_finiteIndex_of_leftCoset_cover (H := H) (g := 0) (s := S) h_covers
    exact h_ne (h_index v l (Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hl).right))
  -- The symbol dies on `ker χ`, as `χ` lies in no `H ⟨v, l⟩` with `l ∣ n v`.
  have h_ker : (unitsModule Γ).resH2 (⟨ker χ.val, isOpen_ker χ.val⟩ : OpenSubgroup Γ) α = 0 :=
    resH2_ker_cyclicClass_eq_zero U hU h_res hσ
      fun v l hl hln h_ex ↦ hχ v l hl hln ((mem_H v l χ).mpr h_ex)
  -- So `α = (χ, y)`, whose local symbols are those of `(ξ, x)`.
  obtain ⟨y, hy⟩ : ∃ y : Kˣ, α = cyclicClass _ χ.val (DiscreteUnits.ofBase Γ Ω (.ofMul y)) :=
    ((cyclicClass_spec χ.val).left α).mp h_ker
  calc abelianLift ξ (artinMap Γ (principalIdele x))
      = ∏ᶠ v, s v := abelianLift_artinMap_eq_finprod ξ (principalIdele x)
    _ = ∏ᶠ v, abelianLift χ.val (artinAt Γ v (ideleAt v (principalIdele y))) :=
        finprod_congr (abelianLift_artinAt_eq_of_cyclicClass_eq hy)
    _ = abelianLift χ.val (artinMap Γ (principalIdele y)) :=
        (abelianLift_artinMap_eq_finprod χ.val (principalIdele y)).symm
    _ = 1 := (mem_G χ.val).mp χ.prop y

/-- Artin reciprocity: if χ kills all complex conjugations, then χ kills the Artin image of the
principal finite idele of every x ∈ K^×, whatever the signs of x at the real places. -/
lemma abelianLift_artinMap_principalIdele_eq_one (χ : ↥(QZChar Γ)) (x : Kˣ)
    (h : ∀ c : Γ, IsComplexConj c → χ.val c = 0) :
    abelianLift χ (artinMap Γ (principalIdele x)) = 1 :=
  -- The symbol `(χ, x)` dies on the kernel of `χ`, which contains the complex conjugations.
  artin_reciprocity ⟨_, isOpen_ker χ⟩ h (((cyclicClass_spec χ).left _).mpr ⟨x, rfl⟩)

/-- If `x ∈ Kˣ` is totally positive, the Artin symbol `artinMap Γ (principalIdele x)` of its finite
idele is trivial.

This is a case of Artin's global reciprocity law (triviality on principal ideles), for totally
positive elements and the map on finite ideles. -/
lemma artinMap_principalIdele_eq_one_of_isTotallyPositive {x : Kˣ} (h : IsTotallyPositive x.val) :
    artinMap Γ (principalIdele x) = 1 := by
  refine abelianization_ext fun χ ↦ ?_
  obtain ⟨U, hU, h_res⟩ := h.exists_resH2_cyclicClass_eq_zero (χ := χ)
  simpa using artin_reciprocity U hU h_res

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.NormTheorems
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Surjectivity of the Artin map, Hasse's norm theorem and norm groups of cyclic extensions

Global class field theory for cyclic extensions of a number field `K`, deduced from the reciprocity
law, the second inequality `New.second_inequality` and `New.albert_brauer_hasse_noether`.

* `New.artinMap_surjective`: the Artin map from the finite ideles onto `Γ^ab` is surjective.
* `New.exists_isProGalois_ker_of_isCyclic`: a cyclic extension `L/K` is cut out by a character.
* `New.hasse_norm`: Hasse's norm theorem, for totally positive elements.
* `New.index_ker_abelianLift_comp_artinMap`, `New.abelianLift_artinMap_eq_one_iff`: if `χ` cuts out
  `L`, the kernel of `χ ∘ artinMap` has index `[L : K]` and consists of totally positive elements of
  `Kˣ` times norms from `L`.

Notions from other files:
* `New.Ω` is an algebraic closure of `ℚ`, and `New.EmbeddedNumberField K` is a number field `K`
  with an embedding in `Ω`. `New.IsProGalois Γ K Ω` says that `Γ` is the profinite Galois group of
  `Ω/K`.
* `New.artinMap Γ` is the global Artin map from the finite ideles `(𝔸f K)ˣ` of `K` to the
  topological abelianisation `Γ^ab` of `Γ`, chosen so that a character takes at `artinMap Γ a` the
  product of its values at the local Artin symbols of the components of `a`.
* A `χ : New.QZChar Γ` is a continuous character `Γ → ℚ/ℤ`; `New.QZChar.toHom χ` and
  `New.QZChar.abelianLift χ` are its multiplicative forms on `Γ` and `Γ^ab`. "`χ` cuts out `L`" is
  the instance `IsProGalois (ker χ) L Ω`, with `New.QZChar.ker`.
* `New.IsTotallyPositive x`: every ring homomorphism `K → ℝ` sends `x` to a positive number.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.QuotientGroup _root_.GRHReadable.Set _root_.Set _root_.Module _root_.GRHReadable.Function _root_.Function _root_.IsScalarTower _root_.Algebra _root_.IsScalarTower.Algebra

variable (Γ : Type)
  {K L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (χ : QZChar Γ) [Field L] [EmbeddedNumberField L] [Algebra K L]

open _root_.Pointwise in
/-- The image of the global Artin map from the finite ideles of `K` to `Γ^ab` is closed. -/
lemma isClosed_range_artinMap : IsClosed (artinMap (K := K) Γ).range.carrier := by
  -- `H` is open and contains the totally positive principal ideles, so it has finite index;
  -- thus the range is a finite union of translates of the compact image of the unit ideles.
  let H : Subgroup (𝔸f K)ˣ := idelesUnitOff ∅ ⊔ (artinMap Γ).ker
  have hH_fin : H.FiniteIndex :=
    finiteIndex_idele_subgroup_of_isOpen H (isOpen_mono le_sup_left (isOpen_idelesUnitOff _))
      fun x hx ↦ mem_sup_right (artinMap_principalIdele_eq_one_of_isTotallyPositive hx)
  let C : Set (TopologicalAbelianization Γ) := artinMap Γ '' idelesUnitOff (K := K) ∅
  have h_compact : IsCompact C := isCompact_idelesUnitOff_empty.image (by fun_prop)
  have h_range : (artinMap (K := K) Γ).range.carrier = ⋃ q : (𝔸f K)ˣ ⧸ H, artinMap Γ q.out • C := by
    show range (artinMap (K := K) Γ) = _
    simp [← image_univ, H, C, univ_eq_iUnion_smul H, image_iUnion, image_smul_distrib,
      ← coe_map, Subgroup.map_sup]
  rw [h_range]
  exact (isCompact_iUnion fun q : (𝔸f K)ˣ ⧸ H ↦ h_compact.smul (artinMap Γ q.out)).isClosed

/-- The global Artin map from the finite ideles of `K` to the topological abelianisation `Γ^ab` of
the absolute Galois group `Γ` of `K` is surjective.

A consequence of Artin's global reciprocity law. -/
lemma artinMap_surjective : Surjective (artinMap (K := K) Γ) := by
  -- The range of `artinMap` is closed, so by duality (`mem_of_forall_abelianLift`) it suffices to
  -- show that a character `ψ` killing it is trivial. In the fixed field of `ker ψ` every prime
  -- splits completely, and counting primes of degree one shows that this field is `K`.
  intro σ
  rw [← MonoidHom.mem_range]
  refine mem_of_forall_abelianLift (isClosed_range_artinMap Γ) σ fun ψ hψ ↦ ?_
  let U : Subgroup Γ := ker ψ
  let F : IntermediateField K Ω := fixedFieldOf U
  suffices h_index : U.index = 1 by
    have h_top : U = ⊤ := index_eq_one.mp h_index
    obtain ⟨g, rfl⟩ : ∃ g : Γ, (g : TopologicalAbelianization Γ) = σ :=
      QuotientGroup.mk_surjective σ
    rw [abelianLift_mk, ← QZChar.toHom_apply, ← MonoidHom.mem_ker]
    exact h_top.ge (mem_top g)
  -- `ψ` kills every local symbol, so all decomposition groups lie in `U` and every `v` splits.
  have h_count (v : FinPlace K) :
      {w : FinPlace F | w.below K = v ∧ w.q = v.q}.ncard = finrank K F := by
    have h_dec : decompGroup Γ (placeOver v) ≤ U :=
      (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le ψ).mp fun x ↦
        hψ (artinAt Γ v x) (MonoidHom.mem_range.mpr ⟨locIdele v x, artinMap_locIdele v x⟩)
    have h_card :
        {w : FinPlace F | w.below K = v}.ncard * U.relIndex (decompGroup Γ (placeOver v)) =
          finrank K F :=
      v.isPlaceOver_placeOver.ncard_above_mul_relIndex_eq_finrank (L := F) U
    have h_same_q (w : FinPlace F) (hw : w.below K = v) : w.q = v.q :=
      (v.isPlaceOver_placeOver.q_eq_and_comap_ne_self_of_decompGroup_le h_dec w hw).1
    rw [← h_card, relIndex_eq_one.mpr h_dec, mul_one]
    congr! with w
    exact and_iff_left_of_imp (h_same_q w)
  -- The family `v ↦ #{places of F over v with the same norm}` has density `1`
  -- (`hasPrimeDensity_card_degree_one`); by `h_count` it is the constant `[F : K]`, so
  -- `[F : K] ≤ 1`.
  have h_re_le : (finrank K F : ℂ).re ≤ (1 : ℂ).re :=
    (hasPrimeDensity_const (K := K) (finrank K F : ℂ)).re_le_re
      (hasPrimeDensity_card_degree_one F 1) (.of_forall fun v _ ↦ by simp [h_count v])
  -- The degree `[F : K]` is the index of `U` (`finrank_fixedFieldOf`).
  have h_le : finrank K F ≤ 1 := by simpa using h_re_le
  exact (finrank_fixedFieldOf U).symm.trans (h_le.antisymm finrank_pos)

variable {Γ} [IsScalarTower K L Ω] [hχ : IsProGalois (ker χ) L Ω] [IsGalois K L]

omit [IsGalois K L] in
/-- If the kernel of `χ` is the Galois group of `Ω / L`, then the kernel of `χ ∘ artinMap` has index
`[L : K]` in the finite ideles of `K`. -/
lemma index_ker_abelianLift_comp_artinMap :
    ((abelianLift χ).comp (artinMap Γ)).ker.index = finrank K L := by
  -- The index of `(abelianLift χ).ker` is unchanged by pulling back along the surjection
  -- `artinMap Γ`, and along the quotient map from `Γ`, where the kernel becomes the group `ker χ`
  -- fixing `L`.
  calc
    _ = (abelianLift χ).ker.index := index_comap_of_surjective _ (artinMap_surjective _)
    _ = (ker χ).index := (index_comap_of_surjective _ (mk'_surjective _)).symm
    _ = finrank K L := (eq_fixingSubgroup_of_isProGalois (Γ := Γ) (L := L)).right

/-- The norm group of the extension `L / K` cut out by `χ`: a finite idele `a` of `K` is killed by
`χ ∘ artinMap` exactly when it is a totally positive element of `Kˣ` times the norm of a finite
idele of `L`. A case of the Artin reciprocity law. -/
lemma abelianLift_artinMap_eq_one_iff (a : (𝔸f K)ˣ) :
    abelianLift χ (artinMap Γ a) = 1 ↔
      ∃ (x : Kˣ) (y : (𝔸f L)ˣ),
        IsTotallyPositive x.val ∧ a = principalIdele x * Units.map (adeleNorm K L) y := by
  -- Let `W` be the group generated by the totally positive elements and the norms from `L`. It lies
  -- in the kernel of `χ ∘ artinMap`, which has index `[L : K]`, while the second inequality
  -- (`second_inequality`) bounds the index of `W` by `[L : K]`. Hence the two groups are equal.
  let P : Subgroup Kˣ := ⨅ φ : K →+* ℝ, (Units.posSubgroup ℝ).comap (Units.map φ)
  have h_mem_P (x : Kˣ) : x ∈ P ↔ IsTotallyPositive x.val := mem_iInf
  let W : Subgroup (𝔸f K)ˣ := P.map principalIdele ⊔ (Units.map (adeleNorm K L)).range
  -- `W` is open: an idele `b` near `1` is a unit everywhere and `χ` kills its local symbols,
  -- so it is a norm.
  have h_norms_closed :
      IsClosed ((idelesUnitOff ∅).map (Units.map (adeleNorm K L)) : Set (𝔸f K)ˣ) :=
    (isCompact_idelesUnitOff_empty.image (by fun_prop)).isClosed
  have hW_open : IsOpen (W : Set (𝔸f K)ˣ) := by
    refine isOpen_of_mem_nhds _
      ((eventually_artinAt_eq_one χ).mono fun b ⟨hb_unit, hb_loc⟩ ↦ mem_sup_right ?_)
    -- The norms of the unit ideles form a closed group, so it suffices to treat the ideles with a
    -- single component of `b` (`mem_of_locIdele_mem`). Such a component, killed by `χ`, is the
    -- local norm of some `y` (`exists_localNorm_of_abelianLift_artinAt`), and `y` is a unit
    -- because its norm is.
    apply map_le_range _ (idelesUnitOff ∅)
    apply mem_of_locIdele_mem h_norms_closed
    intro v
    obtain ⟨w, rfl⟩ : ∃ w : FinPlace L, w.below K = v :=
      FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨y, hy_norm⟩ : ∃ y : (LocField w)ˣ, localNorm K w y = ideleAt (w.below K) b :=
      exists_localNorm_of_abelianLift_artinAt (hb_loc (w.below K))
    -- The norm of `y` has absolute value one, as `b` is a unit at every place.
    have h_norm_one : ‖(localNorm K w y).val‖ = 1 ↔ ‖(ideleAt (w.below K) b).val‖ = 1 := by
      rw [hy_norm]
    have hy_unit : Valued.v y.val = 1 := by
      simpa [mem_idelesUnitOff.mp hb_unit, ideleAt, le_antisymm_iff] using h_norm_one
    refine ⟨locIdele w y, locIdele_mem_idelesUnitOff hy_unit, ?_⟩
    rw [← hy_norm]
    exact adeleNorm_locIdele w y
  have hW_pos (x : Kˣ) (hx : IsTotallyPositive x.val) : principalIdele x ∈ W :=
    mem_sup_left ⟨x, (h_mem_P x).mpr hx, rfl⟩
  have hW_norm (y : (𝔸f L)ˣ) : Units.map (adeleNorm K L) y ∈ W := mem_sup_right ⟨y, rfl⟩
  -- `hW_fin` is used below as an instance, by `index_strictAnti`.
  obtain ⟨(hW_fin : W.FiniteIndex), (hW_index : W.index ≤ finrank K L), -⟩ :=
    second_inequality L hW_open hW_pos hW_norm
  -- `N` is the kernel of `χ ∘ artinMap`. Reciprocity puts the totally positive elements in it,
  -- norm compatibility the norms.
  let N : Subgroup (𝔸f K)ˣ := ((abelianLift χ).comp (artinMap Γ)).ker
  have h_pos_le : P.map principalIdele ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    simp [N, artinMap_principalIdele_eq_one_of_isTotallyPositive ((h_mem_P x).mp hx)]
  have h_norm_le : (Units.map (adeleNorm K L)).range ≤ N := by
    rintro _ ⟨y, rfl⟩
    exact abelianLift_artinMap_adeleNorm y
  -- A strict inclusion `W < N` would make the index of `N` smaller than `[L : K]`.
  have hW_eq : W = N := by
    refine eq_of_le_of_not_lt (sup_le h_pos_le h_norm_le) fun hlt ↦ ?_
    have h_lt : N.index < W.index := index_strictAnti hlt
    have h_ker_index : N.index = finrank K L := index_ker_abelianLift_comp_artinMap χ
    omega
  -- Membership in `W`, written out, is the right side.
  show a ∈ N ↔ _
  rw [← hW_eq]
  simp [W, mem_sup, h_mem_P, eq_comm]

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.ExistenceTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer characters, power indices and the existence theorem for totally complex fields

This file proves the existence theorem of class field theory for a totally complex number field `K`:
a continuous homomorphism from the finite ideles of `K` to a `T₁` group that is trivial on `Kˣ`
factors through the Artin map. The proof uses Kummer theory when `K` contains the `n`-th roots of
unity; otherwise it passes to a cyclic extension of `K` inside `K(μ_n)` and composes with the norm.

`Γ` is the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`.
`New.idelesPowAt S n` is the group of finite ideles that are `n`-th powers at the places of `S`.

* `New.exists_comp_artinMap`: the existence theorem.
* `New.exists_kummer_chars`: Kummer characters, and the ideles killed by those of the `S`-units.
* `New.index_pow_local_le`, `New.index_idelesPowAt_ne_zero_and_le`: bounds on the index of local
  `n`-th powers.
* `New.QZChar.eq_zero_of_unramified_off`, `New.sum_ord_smul_frob_eq_zero`: consequences of the
  product formula for `New.artinMap`.
* `New.OddPart.exists_detecting_points_hom`: finitely many points of `Γ` that detect the characters
  killed by `m` and unramified off `S`.

Notions from other files:
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the topological
  abelianisation of `Γ`.
* `New.QZChar.abelianLift`: the homomorphism that a character χ of Γ induces on Γ^ab, with values in
  ℚ/ℤ written multiplicatively.
* `New.idelesUnitOff S`: the finite ideles whose components at the finite places outside `S` are
  units.
* `New.cyclotomicCharMod`: the cyclotomic character Γ → (ℤ/n)^×; it is trivial iff Γ fixes μ_n.

## Relation to the literature

Known; see `Lib.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

namespace New

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.QZ _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.Pi _root_.Fact

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

/-- For a set `S` of finite places of `K`, the group of finite ideles of `K` whose components at
all places of `S` are `n`-th powers. -/
noncomputable abbrev idelesPowAt (n : ℕ) : Subgroup (𝔸f K)ˣ :=
  ⨅ v : S, (powMonoidHom n).range.comap (ideleAt v.val)

lemma idelesPowAt_one : idelesPowAt S 1 = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_iInf.2 fun v ↦ ⟨ideleAt v.val x, pow_one _⟩

/-- The component at `v` of the principal idele of `x ∈ Kˣ` is the image of `x` in `K_v`. -/
lemma val_ideleAt_principalIdele (v : FinPlace K) (x : Kˣ) :
    ((ideleAt v (principalIdele x) : (LocField v)ˣ) : LocField v) = algebraMap K (LocField v) x :=
  rfl

/-- As a rational number, the index `New.cokerKerIndex` of multiplication by `n` on `Additive Y` is
`[Y : Y ^ n] / #Y[n]`. -/
lemma cokerKerIndex_natCast_eq_index_range_powMonoidHom_div {Y : Type} [CommGroup Y]
    (n : ℕ) :
    cokerKerIndex (n : End ℤ (Additive Y)) =
      ((powMonoidHom n : Y →* Y).range.index : ℚ) / Nat.card (powMonoidHom n : Y →* Y).ker :=
  rfl

/-- Let `Y` be a commutative group and let `q = #(Y / Y ^ n) / #Y[n]` be the index
(`New.cokerKerIndex`) of multiplication by `n` on `Y` written additively. If `q ≠ 0` and `q = t`,
then the `n`-th powers have finite index `t * #Y[n]` in `Y`. -/
lemma index_range_pow_eq {Y : Type} [CommGroup Y] {n t : ℕ}
    (h_coker :
      let q := cokerKerIndex (n : End ℤ (Additive Y))
      q ≠ 0 ∧ q = t) :
    let f := (powMonoidHom n : Y →* Y)
    f.range.index ≠ 0 ∧ f.range.index = t * Nat.card f.ker := by
  intro f
  obtain ⟨h_coker_ne, h_coker_eq⟩ := h_coker
  rw [cokerKerIndex_natCast_eq_index_range_powMonoidHom_div] at h_coker_ne h_coker_eq
  obtain ⟨h_index_ne, h_ker_ne⟩ := div_ne_zero_iff.1 h_coker_ne
  exact ⟨Nat.cast_ne_zero.1 h_index_ne, mod_cast (div_eq_iff h_ker_ne).1 h_coker_eq⟩

/-! ### Indices of local powers -/

/-- Let `n ≠ 0` and let `v` be a finite place of `K`, with completion `LocField v`. The `n`-th
powers have finite index in `(LocField v)ˣ`, at most `n ^ 2` times the absolute norm of `v ^ a`,
where `a` is the multiplicity of `v` in the ideal `(n)`; that is, at most `n ^ 2 / |n|_v`. -/
lemma index_pow_local_le (v : FinPlace K) :
    let i := (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).range.index
    i ≠ 0 ∧ i ≤ n ^ 2 * (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
  -- View `K_v` as a local field inside `ℚ̄_p`, with integers `O`. The index of the `n`-th powers is
  -- `n * #(O / n)` times the number of `n`-th roots of unity, which is at most `n`
  -- (`cokerKerIndex_local_units`).
  let algebra_K_Ω : Algebra K Ω := (Ω.fieldEmb K).toAlgebra
  obtain ⟨p, hp_prime, h_alg, _j, ⟨hF⟩⟩ : ∃ (p : ℕ) (_ : Fact p.Prime)
      (_ : Algebra (LocField v) (PadicAlgCl p)) (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb v p Gal(Ω/K) (placeOver v) j) :=
    v.isPlaceOver_placeOver.exists_isCompletionEmb Gal(Ω/K)
  set a : ℕ := multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)})
  -- `n` has the valuation of `π ^ a` for a uniformiser `π`, so `#(O / n) = q ^ a = N(v ^ a)`.
  have h_val :
      (intQpBar p).valuation
          (algebraMap (LocField v) (PadicAlgCl p)
            ((n : valRingBelow (LocField v) (intQpBar p)) : LocField v)) =
        (intQpBar p).valuation
          (algebraMap (LocField v) (PadicAlgCl p) (uniformizer v : LocField v)) ^ a := by
    -- The valuation of `ℚ̄_p` restricts to one on `K_v` with the same valuation ring as `v`.
    have h_equiv : ((intQpBar p).valuation.comap (algebraMap (LocField v) (PadicAlgCl p))).IsEquiv
        (Valued.v : Valuation (LocField v) _) :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr hF.valRingBelow_eq
    rw [← map_pow, ← map_pow, ← Valuation.comap_apply, ← Valuation.comap_apply, h_equiv.eq_iff]
    simpa [v.intValuation_eq_exp_neg_multiplicity, NeZero.ne n] using
      v_algebraMap_eq_intValuation (w := v) n
  have h_card :
      (v.asIdeal ^ a).absNorm =
        Nat.card (valRingBelow (LocField v) (intQpBar p) ⧸
          Ideal.span {(n : valRingBelow (LocField v) (intQpBar p))}) := by
    rw [map_pow, ← FinPlace.q, ← hF.residueCard_eq,
      (hF.isUniformiser_iff.2 (v_uniformizer v)).card_quotient_span_eq_pow hF.toIsLocalGalois _
        h_val]
  rw [h_card, sq, mul_right_comm]
  intro i
  -- `[K_v^× : K_v^× ^ n] = n * #(O / n) * #μ_n(K_v)`, and `#μ_n(K_v) ≤ n`.
  obtain ⟨h_index_ne, h_index_eq⟩ :
      i ≠ 0 ∧
        i = n * Nat.card (valRingBelow (LocField v) (intQpBar p) ⧸
            Ideal.span {(n : valRingBelow (LocField v) (intQpBar p))}) *
          Nat.card (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).ker :=
    index_range_pow_eq
      (mod_cast cokerKerIndex_local_units hF.toIsLocalGalois n (AddEquiv.refl _))
  have h_roots_le :
      Nat.card (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).ker ≤ n :=
    card_rootsOfUnity (LocField v) n
  exact ⟨h_index_ne, h_index_eq.trans_le (mul_right_mono h_roots_le)⟩

/-- For `n ≠ 0` and a finite set `S` of finite places of `K`, the ideles that are `n`-th powers at
the places of `S` have finite index, at most `n ^ (2 |S| + [K : ℚ])`. -/
lemma index_idelesPowAt_ne_zero_and_le [Fintype S] :
    (idelesPowAt S n).index ≠ 0 ∧
      (idelesPowAt S n).index ≤ n ^ (2 * S.ncard + finrank ℚ K) := by
  have h_index_comap (v : FinPlace K) (H : Subgroup (LocField v)ˣ) :
      (H.comap (ideleAt v)).index = H.index :=
    index_comap_of_surjective _ fun x ↦ ⟨locIdele v x, ideleAt_locIdele v x⟩
  refine ⟨index_iInf_ne_zero fun v ↦
    (h_index_comap v.val _).trans_ne (index_pow_local_le n v.val).left, ?_⟩
  -- Multiply the bounds `n ^ 2 * N(v-part of (n))` of `index_pow_local_le`. The `v`-parts of
  -- `(n)` are coprime, so their product divides `(n)`, of norm `n ^ [K : ℚ]`.
  have h_dvd : ∏ v : S, v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)}) ∣
      Ideal.span {(n : 𝓞 K)} :=
    Fintype.prod_dvd_of_coprime
      (fun v w h_ne ↦ (v.val.isCoprime_of_ne w.val (Subtype.val_injective.ne h_ne)).pow)
      fun v ↦ pow_multiplicity_dvd v.val.asIdeal _
  have h_norm : (Ideal.span {(n : 𝓞 K)}).absNorm = n ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  calc (idelesPowAt S n).index
      ≤ ∏ v : S, n ^ 2 *
          (v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
        grw [index_iInf_le, (h_index_comap _ _).le, (index_pow_local_le n _).right]
    _ = (n ^ 2) ^ S.ncard * (∏ v : S,
          v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
        simp [Finset.prod_mul_distrib]
    _ ≤ (n ^ 2) ^ S.ncard * n ^ finrank ℚ K := by
        grw [Nat.le_of_dvd (by simp [h_norm, pos]) (map_dvd Ideal.absNorm h_dvd), h_norm]
    _ = n ^ (2 * S.ncard + finrank ℚ K) := by rw [pow_add, pow_mul]

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Characters with prescribed local behaviour -/

/-- Let `Γ` be the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`, let `n`
be any natural number (zero is allowed) and let `S` be a set of finite places of `K`. For a finite
place `w`, `placeOver w` is the chosen place of `Ω` over `w`. Let the character `χ` of `Γ` vanish on
the complex conjugations and on the inertia groups at `placeOver w` for `w ∉ S`, and let `n • χ`
vanish on the decomposition groups at `placeOver w` for `w ∈ S`. Then `χ` composed with the Artin
map (through `abelianLift`) kills the principal ideles and the ideles that are `n`-th powers at `S`
and units off `S`. -/
lemma QZChar.sup_le_ker_abelianLift_artinMap (n : ℕ) (χ : QZChar Γ)
    (h_conj : ∀ c : Γ, IsComplexConj c → χ.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), n • χ.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), χ.val g = 0) :
    principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S ≤
      (abelianLift χ).ker.comap (artinMap Γ) := by
  refine sup_le ?_ ?_
  · -- Principal ideles are killed by Artin reciprocity, as `χ` kills the complex conjugations.
    exact forall_mem_range.2 fun x ↦ abelianLift_artinMap_principalIdele_eq_one χ x h_conj
  · rintro a ⟨h_pow, h_unit⟩
    -- Every local factor of `χ (artinMap a)` is trivial.
    rw [mem_comap, MonoidHom.mem_ker, abelianLift_artinMap_eq_finprod]
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    by_cases hvS : v ∈ S
    · -- At `S`, `a_v = b ^ n` and the symbol of `b` is a value `χ g` on the decomposition group.
      obtain ⟨b, hb⟩ : ∃ b : (LocField v)ˣ, b ^ n = ideleAt v a := mem_iInf.1 h_pow ⟨v, hvS⟩
      obtain ⟨g, hg_decomp, hgb⟩ : ∃ g ∈ decompGroup Γ (placeOver v),
          toHom χ g = abelianLift χ (artinAt Γ v b) :=
        (v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt χ).le ⟨b, rfl⟩
      calc abelianLift χ (artinAt Γ v (ideleAt v a)) = toHom χ g ^ n := by
            rw [← hb, map_pow, map_pow, hgb]
        _ = 1 := by rw [QZChar.toHom_apply, ← ofAdd_nsmul, h_decomp v hvS g hg_decomp, ofAdd_zero]
    · -- Off `S`, `a_v` is a unit and `χ` is unramified.
      exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
        (h_inertia v hvS) _
        (mem_idelesUnitOff.1 h_unit v hvS)

/-- Let `S` be a set of finite places of `K` such that `Kˣ` and the ideles that are units outside
`S` generate the finite ideles. Let `z` be a continuous 1-cocycle of `Γ` with values in a discrete
abelian group `V` with trivial action, that is, a continuous homomorphism. If `z` vanishes on the
complex conjugations, on the decomposition groups at `placeOver w` for `w ∈ S` and on the inertia
groups at `placeOver w` for `w ∉ S`, then `z` is zero. -/
lemma QZChar.eq_zero_of_unramified_off (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (z : Z1 (Representation.trivial ℤ Γ V))
    (h_conj : ∀ c : Γ, IsComplexConj c → z.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), z.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), z.val g = 0) (g : Γ) :
    z.val g = 0 := by
  -- Test `z g` against every `u : V →+ ℚ/ℤ`. The character `χ = u ∘ z` kills all Artin symbols by
  -- `sup_le_ker_abelianLift_artinMap` with `n = 1`, and `artinMap` is onto.
  refine eq_zero_of_forall_hom_eq_zero fun u ↦ ?_
  obtain ⟨hz_cont, hz_add⟩ := z.property
  let χ : QZChar Γ := ⟨u ∘ z.val, by fun_prop, fun g h ↦ by simp [hz_add]⟩
  have hχ_apply (g : Γ) : χ.val g = u (z.val g) := rfl
  obtain ⟨a, ha⟩ : ∃ a : (𝔸f K)ˣ, artinMap Γ a = g := artinMap_surjective Γ g
  have h_le : principalIdele.range ⊔ idelesPowAt S 1 ⊓ idelesUnitOff S ≤
      (abelianLift χ).ker.comap (artinMap Γ) :=
    sup_le_ker_abelianLift_artinMap S 1 χ (fun c hc ↦ by simp [hχ_apply, h_conj c hc])
      (fun w hw g hg ↦ by simp [hχ_apply, h_decomp w hw g hg])
      (fun w hw g hg ↦ by simp [hχ_apply, h_inertia w hw g hg])
  -- Every idele is a first power at `S`.
  rw [idelesPowAt_one, top_inf_eq, h_gen] at h_le
  simpa [ha, hχ_apply] using h_le (mem_top a)

/-- Let `x ∈ Kˣ` be an `n`-th power in `K_v`. An element of the decomposition group at a place above
`v` that fixes the `n`-th roots of unity fixes every `n`-th root of `x`. -/
lemma IsPlaceOver.smul_root_eq_of_local_pow {A : ClosurePlace} {v : FinPlace K}
    (h_over : IsPlaceOver A v) {x : Kˣ}
    (hx_pow : ideleAt v (principalIdele x) ∈ (powMonoidHom n).range)
    {r : Ω} (hr : r ^ n = algebraMap K Ω x) (g : Γ) (hg : g ∈ decompGroup Γ A)
    (h_fix : cyclotomicCharMod Ω n g = 1) : g • r = r := by
  -- Embed `Ω` by `j` into `ℚ̄_p`. If `x = z ^ n` in `K_v`, then `j r / z` is an `n`-th root of
  -- unity; `g` fixes it, and fixes `z`.
  obtain ⟨z, hzx⟩ : ∃ z : (LocField v)ˣ, z ^ n = ideleAt v (principalIdele x) := hx_pow
  obtain ⟨p, hp_prime, h_alg, j, ⟨hj⟩⟩ : ∃ (p : ℕ) (_ : Fact p.Prime)
      (_ : Algebra (LocField v) (PadicAlgCl p)) (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb v p Γ A j) :=
    h_over.exists_isCompletionEmb Γ
  have h_cyc : cyclotomicCharMod (PadicAlgCl p) n (⟨g, hg⟩ : decompGroup Γ A) = 1 :=
    (cyclotomicCharMod_eq_of_equivariant (hj.equivariant ⟨g, hg⟩)).symm.trans h_fix
  have h_fix_roots :
      ∀ ζ : PadicAlgCl p, ζ ^ n = 1 → (⟨g, hg⟩ : decompGroup Γ A) • ζ = ζ ^ 1 := by
    rwa [← Units.val_eq_one, ← cast_one, cyclotomicCharMod_eq_iff] at h_cyc
  have hz_val : (z : LocField v) ^ n = algebraMap K (LocField v) x := by
    simp [← val_ideleAt_principalIdele, ← hzx]
  have h_root : (j r / algebraMap (LocField v) (PadicAlgCl p) z) ^ n = 1 := by
    rw [div_pow, ← map_pow j, hr, ← map_pow (algebraMap (LocField v) (PadicAlgCl p)), hz_val,
      ← hj.map_algebraMap]
    exact div_self (by simp)
  have h_jr : j (g • r) = j r := by
    simpa [smul_div₀', ← hj.equivariant] using h_fix_roots _ h_root
  exact j.injective h_jr

omit [Algebra K Ω] in
/-- Let `K` be totally complex and let `S` be a finite set of places such that `Kˣ` and the ideles
that are units outside `S` generate the finite ideles. Let `E` be the group of `S`-units. Suppose
that every element of `E` that is an `n`-th power at each place of `S` lies in `E ^ n`, and that
`n` divides the number of `n`-th roots of unity in `E`. Then the subgroup generated by `Kˣ` and the
ideles that are `n`-th powers at `S` and units elsewhere has finite index, at most `[E : E ^ n]`. -/
lemma index_sup_idelesPowAt_le [IsTotallyComplex K] {S : Set (FinPlace K)} (hS_fin : S.Finite)
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (h_loc : ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range)
    (h_tors : n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker) :
    (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≠ 0 ∧
      (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≤
        (powMonoidHom n : S.unit K →* S.unit K).range.index := by
  -- Idea: `G₀.index * [E : E ^ n]` divides `N.index`, which is at most `[E : E ^ n] ^ 2`.
  set N : Subgroup (𝔸f K)ˣ := idelesPowAt S n
  set G₀ : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ N ⊓ idelesUnitOff S
  set En : Subgroup (S.unit K) := (powMonoidHom n : S.unit K →* S.unit K).range
  let hS_fintype : Fintype S := hS_fin.fintype
  obtain ⟨hN, hN_le⟩ := index_idelesPowAt_ne_zero_and_le n S
  -- `G₀.index` times the index in `E` of the local powers is the index of `N` in `idelesUnitOff S`
  -- (`relIndex_mul_index_sup`); `En.index` divides that index in `E` by `h_loc`.
  have h_dvd : En.index * G₀.index ∣ N.index := calc
    En.index * G₀.index ∣ (N.comap principalIdele).relIndex (S.unit K) * G₀.index :=
      mul_dvd_mul_right (index_dvd_of_le h_loc) _
    _ = N.relIndex (idelesUnitOff S) :=
      relIndex_mul_index_sup h_gen principalIdele_mem_idelesUnitOff
    _ ∣ N.index := relIndex_dvd_index_of_normal N (idelesUnitOff S)
  -- Dirichlet: `E` is finitely generated, and `rank E + 1 = |S| + #(infinite places)`.
  obtain ⟨hE_fg, h_rank⟩ : Module.Finite ℤ (Additive (S.unit K)) ∧
      finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K) :=
    SUnit.dirichlet_unit_theorem hS_fin
  -- `[E : E ^ n] = n ^ rank E * #E[n]`.
  obtain ⟨hEn, hEn_eq⟩ : En.index ≠ 0 ∧ En.index =
      n ^ finrank ℤ (Additive (S.unit K)) * Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker :=
    index_range_pow_eq (Y := S.unit K) (mod_cast cokerKerIndex_eq_pow_finrank)
  -- As `K` is totally complex, `2 |S| + [K : ℚ] = 2 (rank E + 1)`, so `N.index ≤ En.index ^ 2`.
  have h_deg : finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
    simp [← InfinitePlace.sum_mult_eq, mul_comm]
  have h_sq : N.index ≤ En.index ^ 2 :=
    calc N.index ≤ n ^ (2 * S.ncard + finrank ℚ K) := hN_le
      _ = (n ^ finrank ℤ (Additive (S.unit K)) * n) ^ 2 := by
        rw [← pow_succ, ← pow_mul, h_deg]
        congr 1
        omega
      _ ≤ (n ^ finrank ℤ (Additive (S.unit K)) *
          Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker) ^ 2 := by
        gcongr
        exact Nat.le_of_dvd (by lia) h_tors
      _ = En.index ^ 2 := by rw [hEn_eq]
  -- Cancel `En.index` in `En.index * G₀.index ≤ N.index ≤ En.index ^ 2`.
  have h_mul_le : En.index * G₀.index ≤ En.index * En.index :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h_dvd).trans (h_sq.trans_eq (sq En.index))
  exact ⟨right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hN h_dvd),
    Nat.le_of_mul_le_mul_left h_mul_le (Nat.pos_of_ne_zero hEn)⟩

end

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

variable (K) in
include K in
omit [NumberField K] in
/-- Let `Γ` be the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`, and let
`Γ` fix the `n`-th roots of unity. Let `ζ` be the root of unity of order `n` chosen in
`New.rootPowHom`. There is an additive map `κ` from the invariants of `Ωˣ` to the characters
`Γ → ℤ/n` such that `ζ ^ κ x g = g a / a` whenever `a ^ n = x` (written additively in
`New.DiscreteUnits Ω`). -/
lemma exists_kummer_hom (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      ∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a := by
  -- For each invariant `x`, choose an `n`-th root `root x` and the Kummer cocycle `κ₀ x`.
  choose root κ₀ h_root_pow h_kummer using exists_kummer_cocycle (K := K) h_fix
  -- `κ₀ x` may be computed from any root of `x`, and `root x + root y` is a root of `x + y`; so
  -- `κ₀` is additive.
  refine ⟨AddMonoidHom.mk' κ₀ fun x y ↦ ?_, h_kummer⟩
  have h_sum : n • (root x + root y) = ↑(x + y) := by simp [h_root_pow]
  ext g
  apply rootPowHom_injective
  calc (rootPowHom Ω n).val ((κ₀ (x + y)).val g)
      = unitsRep g (root x + root y) - (root x + root y) :=
        h_kummer (x + y) (root x + root y) h_sum g
    _ = (rootPowHom Ω n).val ((κ₀ x + κ₀ y).val g) := by
        simp [add_sub_add_comm, h_kummer x _ (h_root_pow x), h_kummer y _ (h_root_pow y)]

variable (K) in
/-- The Kummer map, when `Γ` fixes the `n`-th roots of unity. It sends an invariant `x` of `Ωˣ` to
the character `κ x : Γ → ℤ/n` with `ζ ^ κ x g = g a / a` for every `a` with `a ^ n = x`, where `ζ`
is the root of unity of order `n` chosen in `New.rootPowHom` (`New.rootPowHom_kummerChar`). -/
noncomputable def kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
      Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
  (exists_kummer_hom K h_fix).choose

omit [NumberField K] in
/-- The defining property of the Kummer character `κ = kummerChar K h_fix`: if `a ^ n = x`, then
`ζ ^ κ x g = g a / a`, where `ζ` is the root of unity of order `n` chosen in `New.rootPowHom`
(written additively in `New.DiscreteUnits Ω`). -/
lemma rootPowHom_kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants)
    (a : DiscreteUnits Ω) (ha : n • a = ↑x) (g : Γ) :
    (rootPowHom Ω n).val ((kummerChar K h_fix x).val g) = unitsRep g a - a :=
  (exists_kummer_hom K h_fix).choose_spec x a ha g

omit [NumberField K] in
/-- The Kummer character of `x` vanishes at `g` exactly when `g` fixes an `n`-th root of `x`. -/
lemma kummerChar_apply_eq_zero_iff (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) {a : DiscreteUnits Ω}
    (ha : n • a = ↑x) (g : Γ) : (kummerChar K h_fix x).val g = 0 ↔ unitsRep g a = a := by
  rw [← (rootPowHom_injective (n := n)).eq_iff, rootPowHom_kummerChar h_fix x a ha, map_zero,
    sub_eq_zero]

/-- A point lies in the kernel of a continuous character `χ` with values in `ℚ/ℤ` exactly when `χ`
vanishes there. -/
lemma QZChar.mem_ker_iff_val_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    (χ : QZChar G) (g : G) : g ∈ ker χ ↔ χ.val g = 0 :=
  ofAdd_eq_one

omit [NumberField K] [NeZero n] in
/-- Let `x ∈ Kˣ` and let `r` be an `n`-th root of `x` in `Ωˣ` (both written additively). Then
`r ^ n = x` in `Ω`. -/
lemma val_pow_eq_algebraMap_of_nsmul_eq_ofBase {x : Kˣ} {r : DiscreteUnits Ω}
    (hr : n • r = (ofBase Γ Ω (Additive.ofMul x)).val) :
    (r.toMul : Ω) ^ n = algebraMap K Ω x := by
  simpa [toMul_nsmul] using congrArg (fun z : DiscreteUnits Ω ↦ (z.toMul : Ω)) hr

/-- Let `Γ` fix the `n`-th roots of unity, and let `v` be a finite place of `K` at which `n` is a
unit. If `x ∈ Kˣ` is a unit at `v`, its Kummer character vanishes on the inertia group at the
chosen place `placeOver v` of `Ω` over `v`: inertia fixes an `n`-th root of `x`. -/
lemma kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {v : FinPlace K}
    (hn_unit : (n : 𝓞 K) ∉ v.asIdeal) {x : Kˣ} (hx_unit : v.valuation K (x : K) = 1) {g : Γ}
    (hg : g ∈ inertiaGroup Γ (placeOver v)) :
    (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul x))).val g = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul x)).val :=
    exists_nsmul _ (NeZero.ne n)
  have h_place : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  rw [kummerChar_apply_eq_zero_iff h_fix _ hr g, DiscreteUnits.ext_iff, val_unitsRep]
  exact inertia_fixes_root_of_unit hg (h_place.valuation_natCast_eq_one_iff.mpr hn_unit)
    (val_pow_eq_algebraMap_of_nsmul_eq_ofBase hr) (h_place.valuationVia_eq_one_iff.mpr hx_unit)
    (smul_algebraMap g (x : K))

/-- Let `S` be a set of finite places of `K` and `u` an `S`-unit (an element of `Kˣ` that is a unit
at each place outside `S`). A `Γ`-invariant `n`-th root `y` of `u` in `Ωˣ` (both written
additively) comes from an `S`-unit `x` with `x ^ n = u`. -/
lemma exists_unit_pow_eq_of_nsmul_eq_ofBase {S : Set (FinPlace K)} {u : S.unit K}
    {y : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants}
    (hy : n • y = ofBase Γ Ω (Additive.ofMul (u : Kˣ))) :
    ∃ x : S.unit K, ofBase Γ Ω (Additive.ofMul (x : Kˣ)) = y ∧ x ^ n = u := by
  -- `y` comes from some `x ∈ Kˣ`, and `x ^ n = u` as `ofBase` is injective.
  obtain ⟨x, rfl⟩ : ∃ x : Additive Kˣ, ofBase Γ Ω x = y :=
    (ofBase_bijective (K := K) Γ).surjective y
  have h_nsmul : n • x = Additive.ofMul (u : Kˣ) :=
    (ofBase_bijective (K := K) Γ).injective ((map_nsmul (ofBase Γ Ω) n x).trans hy)
  have hx_pow : x.toMul ^ n = (u : Kˣ) := by rw [← toMul_nsmul, h_nsmul, toMul_ofMul]
  -- `x` is a unit outside `S`, as its `n`-th power is.
  have hx_unit (v : FinPlace K) (hv : v ∉ S) : v.valuation K (x.toMul : K) = 1 := by
    simpa [← hx_pow, NeZero.ne n] using S.unit_valuation_eq_one K u hv
  exact ⟨⟨x.toMul, hx_unit⟩, rfl, Subtype.ext hx_pow⟩

/-- Let `Γ`, the Galois group of `Ω/K` for the fixed algebraic closure `Ω` of `ℚ`, fix the `n`-th
roots of unity, and let `S` be a set of finite places of `K`. Then `n` divides the number of `n`-th
roots of unity among the `S`-units. -/
lemma dvd_natCard_ker_powMonoidHom_of_cyclotomicCharMod_eq_one
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (S : Set (FinPlace K)) :
    n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker := by
  -- The root of unity `ζ` of order `n` chosen in `rootPowHom` is `Γ`-invariant, so it is an
  -- `S`-unit `x` with `x ^ n = 1`. The order of the group of such `x` kills `x`, hence `ζ`.
  set ζ : DiscreteUnits Ω := (rootPowHom Ω n).val 1
  have hζ : IsPrimitiveRoot ζ.toMul n := isPrimitiveRoot_rootPowHom_one Ω n
  have hζ_nsmul : n • ζ = 0 := ((rootPowHom Ω n).property.right ζ).mp ⟨1, rfl⟩
  have hζ_inv : ζ ∈ (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants :=
    (Representation.mem_invariants _ ζ).mpr fun g ↦
      cyclotomicCharMod_eq_one_iff.mp (h_fix g) ζ hζ_nsmul
  have hζ_root : n • (⟨ζ, hζ_inv⟩ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) =
      ofBase Γ Ω (Additive.ofMul ((1 : S.unit K) : Kˣ)) :=
    Subtype.ext (by simp [hζ_nsmul])
  obtain ⟨x, hx_eq, hx_pow⟩ := exists_unit_pow_eq_of_nsmul_eq_ofBase hζ_root
  set c : ℕ := Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker
  have hx_ker : x ∈ (powMonoidHom n : S.unit K →* S.unit K).ker := MonoidHom.mem_ker.mpr hx_pow
  have hx_card : ((x : Kˣ) : K) ^ c = 1 := by
    simpa [c] using congrArg (fun z ↦ (((z.val : S.unit K) : Kˣ) : K))
      (pow_card_eq_one' (x := (⟨x, hx_ker⟩ : (powMonoidHom n : S.unit K →* S.unit K).ker)))
  have hζ_val : (ζ.toMul : Ω) = algebraMap K Ω ((x : Kˣ) : K) := by
    simpa using congrArg (fun z ↦ ((Subtype.val z).toMul : Ω)) hx_eq.symm
  refine hζ.dvd_of_pow_eq_one c (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, hζ_val, ← map_pow, hx_card, map_one, Units.val_one]

/-- Let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω` of `ℚ`, fix the `n`-th roots of
unity and let `S` be a set of finite places of `K`. An `S`-unit `u` whose Kummer character vanishes
is the `n`-th power of an `S`-unit: `Γ` fixes an `n`-th root of `u`, which therefore lies in `K`. -/
lemma mem_range_powMonoidHom_of_kummerChar_eq_zero
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {S : Set (FinPlace K)} {u : S.unit K}
    (hu : ∀ g : Γ, (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))).val g = 0) :
    u ∈ (powMonoidHom n : S.unit K →* S.unit K).range := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul (u : Kˣ))).val :=
    exists_nsmul _ (NeZero.ne n)
  have hr_inv : r ∈ (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants :=
    (Representation.mem_invariants _ r).mpr fun g ↦
      (kummerChar_apply_eq_zero_iff h_fix _ hr g).mp (hu g)
  obtain ⟨x, -, hx_pow : x ^ n = u⟩ :=
    exists_unit_pow_eq_of_nsmul_eq_ofBase (y := ⟨r, hr_inv⟩) (Subtype.ext hr)
  exact ⟨x, hx_pow⟩

/-- Let `K` be totally complex and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity. Let `S` be a set of finite places of `K` that contains the
places above `n`, such that `Kˣ` and the ideles that are units outside `S` generate the finite
ideles. An `S`-unit that is an `n`-th power at each place of `S` is the `n`-th power of an
`S`-unit. -/
lemma subgroupOf_comap_idelesPowAt_le_range_powMonoidHom
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) [IsTotallyComplex K] {S : Set (FinPlace K)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) :
    ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range := by
  -- The Kummer character of `u` vanishes on the decomposition groups at `S`, where `u` is an
  -- `n`-th power, on the inertia groups off `S` and on the complex conjugations (there are none).
  intro u hu
  set κu : Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
    kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul (u : Kˣ))).val :=
    exists_nsmul _ (NeZero.ne n)
  have h_decomp (v : FinPlace K) (hv : v ∈ S) (g : Γ) (hg : g ∈ decompGroup Γ (placeOver v)) :
      κu.val g = 0 := by
    have hu_pow : ideleAt v (principalIdele (u : Kˣ)) ∈ (powMonoidHom n).range :=
      mem_iInf.mp hu ⟨v, hv⟩
    refine (kummerChar_apply_eq_zero_iff h_fix _ hr g).mpr (DiscreteUnits.ext ?_)
    rw [val_unitsRep]
    exact v.isPlaceOver_placeOver.smul_root_eq_of_local_pow hu_pow
      (val_pow_eq_algebraMap_of_nsmul_eq_ofBase hr) g hg (h_fix g)
  have h_conj (c : Γ) (hc : IsComplexConj c) : κu.val c = 0 :=
    (hc.false_of_isTotallyComplex (K := K)).elim
  have h_inertia (v : FinPlace K) (hv : v ∉ S) (g : Γ) (hg : g ∈ inertiaGroup Γ (placeOver v)) :
      κu.val g = 0 :=
    kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup h_fix (mt (hS v) hv)
      (S.unit_valuation_eq_one K u hv) hg
  exact mem_range_powMonoidHom_of_kummerChar_eq_zero h_fix
    (eq_zero_of_unramified_off S h_gen κu h_conj h_decomp h_inertia)

/-- Let `K` be totally complex, and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity, so that the Kummer map `κ = kummerChar K h_fix` is defined.
Let `S` be a finite set of finite places of `K` that contains the places above `n`, such that `Kˣ`
and the ideles that are units outside `S` generate the finite ideles. Let `a` be a finite idele
whose Artin symbol is killed by `κ u` for every `S`-unit `u` (an element of `Kˣ` that is a unit at
each place outside `S`); here `κ u` is `κ (ofBase Γ Ω u)`, a map `Γ → ℤ/n`, read in `ℚ/ℤ` and lifted
to `Γ^ab`. Then `a` is a principal idele times an idele that is an `n`-th power at each place of `S`
and a unit elsewhere. -/
lemma mem_sup_of_kummerChar_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] {S : Set (FinPlace K)}
    (hS_fin : S.Finite) (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) (a : (𝔸f K)ˣ)
    (ha : ∀ u : S.unit K,
      abelianLift (ofZModCocycle n (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul u.val))))
        (artinMap Γ a) = 1) :
    a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S := by
  -- Let `E` be the `S`-units and `G₀` the subgroup in the conclusion. The map `u ↦ κ u ∘ artinMap`
  -- embeds `E / E ^ n` into the characters of the quotient by `G₀`; counting shows that it is
  -- onto, so an idele killed by all `κ u` is killed by all characters of the quotient.
  let κ (u : S.unit K) : Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
    kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))
  set G₀ : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S
  let En : Subgroup (S.unit K) := (powMonoidHom n : S.unit K →* S.unit K).range
  have h_loc : ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤ En :=
    subgroupOf_comap_idelesPowAt_le_range_powMonoidHom h_fix h_gen hS
  obtain ⟨hG₀, h_le⟩ : G₀.index ≠ 0 ∧ G₀.index ≤ En.index :=
    index_sup_idelesPowAt_le hS_fin h_gen h_loc
      (dvd_natCard_ker_powMonoidHom_of_cyclotomicCharMod_eq_one h_fix S)
  have hG₀_fin : G₀.FiniteIndex := ⟨hG₀⟩
  -- `κ u ∘ artinMap` kills `G₀`: there are no complex conjugations, `n` kills `κ u`, and `κ u` is
  -- unramified off `S`, where `n` and `u` are units.
  have h_kills (u : S.unit K) :
      G₀ ≤ (abelianLift (ofZModCocycle n (κ u))).ker.comap (artinMap Γ) := by
    refine sup_le_ker_abelianLift_artinMap S n _ (fun c hc ↦ ?_) (fun v _ g _ ↦ ?_)
      fun v hv g hg ↦ ?_
    · exact (hc.false_of_isTotallyComplex (K := K)).elim
    · simp [← map_nsmul, ZMod.natCast_self]
    · have h_unram : (κ u).val g = 0 := kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup h_fix
        (mt (hS v) hv) (S.unit_valuation_eq_one K u hv) hg
      simp [h_unram]
  -- `f` sends the class of `u` to `κ u ∘ artinMap`; it is injective as `artinMap` is onto.
  let f (q : S.unit K ⧸ En) : Additive ((𝔸f K)ˣ ⧸ G₀) →+ QZ :=
    (lift G₀ ((abelianLift (ofZModCocycle n (κ q.out))).comp (artinMap Γ))
      (h_kills q.out)).toAdditiveLeft
  have hf_inj : Injective f := by
    intro p q hpq
    refine Quotient.out_equiv_out.mp
      (leftRel_apply.mpr (mem_range_powMonoidHom_of_kummerChar_eq_zero h_fix fun g ↦ ?_))
    obtain ⟨y, hy⟩ : ∃ y : (𝔸f K)ˣ, artinMap Γ y = g := artinMap_surjective Γ g
    have h_val_eq : (κ p.out).val g = (κ q.out).val g := by
      simpa [f, hy, ofZMod_injective.eq_iff] using DFunLike.congr_fun hpq (.ofMul y)
    calc (κ (p.out⁻¹ * q.out)).val g = -(κ p.out).val g + (κ q.out).val g := by simp [κ]
      _ = 0 := by rw [h_val_eq, neg_add_cancel]
  -- The quotient by `G₀` has `G₀.index ≤ En.index` characters, so `f` is onto.
  have hf_surj : Surjective f :=
    (hf_inj.bijective_of_nat_card_le ((card_hom_QZ _).le.trans h_le)).surjective
  -- So every character of the quotient by `G₀` is some `f q`, and kills the class of `a` by `ha`.
  have h_all : ∀ χ : Additive ((𝔸f K)ˣ ⧸ G₀) →+ QZ, χ (.ofMul (a : (𝔸f K)ˣ ⧸ G₀)) = 0 :=
    hf_surj.forall.mpr fun q ↦ ha q.out
  exact (eq_one_iff a).mp (eq_zero_of_forall_hom_eq_zero h_all)

/-! ### Kummer theory and the existence theorem -/

/-- Let `K` be totally complex, and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity. Let `ψ` be a continuous character of the finite ideles with
values in `ℚ/ℤ` that vanishes on `Kˣ` and is killed by `n` (`toHom ψ` is `ψ` written
multiplicatively). Then `ψ` vanishes on the kernel of the Artin map. -/
lemma QZChar.apply_eq_zero_of_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] (ψ : QZChar (𝔸f K)ˣ)
    (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1)
    {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) : ψ.val a = 0 := by
  -- Take `S` large, containing the places above `n` and those where `ψ` ramifies.
  set R : Set (FinPlace K) := {v | (n : 𝓞 K) ∈ v.asIdeal} ∪
    {v | ¬ ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → toHom ψ (locIdele v x) = 1}
  have hR_fin : R.Finite := (finite_natCast_mem n).union
    (Filter.eventually_cofinite.mp (eventually_unramified (toHom ψ) (isOpen_ker ψ)))
  obtain ⟨S, hS_fin, hS_sub, h_gen⟩ : ∃ S : Set (FinPlace K),
      S.Finite ∧ R ⊆ S ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ :=
    exists_superset_sup_idelesUnitOff_eq_top hR_fin
  have hS_n (v : FinPlace K) (hv : (n : 𝓞 K) ∈ v.asIdeal) : v ∈ S := hS_sub (Or.inl hv)
  have h_unram (v : FinPlace K) (hv : v ∉ S) :
      ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → toHom ψ (locIdele v x) = 1 :=
    by_contra fun h_ram ↦ hv (hS_sub (Or.inr h_ram))
  -- `ψ` kills the ideles that are `n`-th powers at `S` and units elsewhere, place by place.
  have h_kills : idelesPowAt S n ⊓ idelesUnitOff S ≤ ker ψ := by
    rintro b ⟨hb_pow, hb_unit⟩
    refine mem_of_locIdele_mem ((ker ψ).isClosed_of_isOpen (isOpen_ker ψ)) fun v ↦ ?_
    by_cases hv : v ∈ S
    · obtain ⟨y, hy⟩ : ∃ y : (LocField v)ˣ, y ^ n = ideleAt v b := mem_iInf.mp hb_pow ⟨v, hv⟩
      rw [MonoidHom.mem_ker, ← hy, map_pow, map_pow, hψ_pow]
    · exact h_unram v hv (ideleAt v b) (mem_idelesUnitOff.mp hb_unit v hv)
  have h_principal : principalIdele.range ≤ ker ψ :=
    forall_mem_range.mpr fun x ↦ (QZChar.mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
  -- `a` is killed by all Kummer characters, so it is such an idele times a principal one.
  have ha_mem : a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S :=
    mem_sup_of_kummerChar_artinMap_eq_one h_fix hS_fin h_gen hS_n a fun u ↦ by rw [ha, map_one]
  exact (QZChar.mem_ker_iff_val_eq_zero ψ a).mp (sup_le h_principal h_kills ha_mem)

end Kummer

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

/-- Let `Γ` be the Galois group of `Ω/K`, and let `θ` be a continuous homomorphism from the finite
ideles of `K` to a group `C` with a topology whose kernel contains the kernel of the Artin map
`artinMap Γ`, which takes values in the abelianisation `Γ^ab`. Then there is a continuous
homomorphism `μ : Γ → C` with `μ g = θ x` whenever the class of `g` in `Γ^ab` is the Artin symbol of
`x`. -/
lemma exists_comp_artinMap_of_ker_le (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ)
    (h_ker : (artinMap Γ).ker ≤ θ.ker) :
    ∃ μ : Γ →* C, Continuous μ ∧ ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → μ g = θ x := by
  -- `artinMap` is onto, so `θ = μ ∘ artinMap` for a homomorphism `μ` on the abelianisation;
  -- `artinMap` is an open map, hence a quotient map, so `μ` is continuous.
  have h_surj : Surjective (artinMap (K := K) Γ) := artinMap_surjective Γ
  let μ : TopologicalAbelianization Γ →* C := (artinMap Γ).liftOfSurjective h_surj ⟨θ, h_ker⟩
  have hμ_comp (x : (𝔸f K)ˣ) : μ (artinMap Γ x) = θ x :=
    (artinMap Γ).liftOfRightInverse_comp_apply _ _ ⟨θ, h_ker⟩ x
  have h_open : IsOpenMap (artinMap (K := K) Γ) :=
    (artinMap Γ).isOpenMap_of_sigmaCompact h_surj continuous_artinMap
  have hμ : Continuous μ :=
    (h_open.isQuotientMap continuous_artinMap h_surj).continuous_iff.mpr
      (hθ.congr fun x ↦ (hμ_comp x).symm)
  refine ⟨μ.comp (mk' _), hμ.comp continuous_mk, fun x g h_art ↦ ?_⟩
  rw [MonoidHom.comp_apply, mk'_apply, ← h_art, hμ_comp]

/-- Let `χ` be a continuous character of the group `G` with a topology with values in `ℚ/ℤ`, such
that `G ⧸ ker χ` is finite. Then the commutator subgroup of `G` lies in `⁅G, ker χ⁆`. -/
lemma QZChar.commutator_le_commutator_ker {G : Type*} [Group G] [TopologicalSpace G] (χ : QZChar G)
    [Finite (G ⧸ ker χ)] :
    commutator G ≤ ⁅(⊤ : Subgroup G), ker χ⁆ := by
  -- With `U = ker χ`, the group `G / ⁅G, U⁆` is commutative: the image of `U` is central, and the
  -- quotient by it is `G / U`, which `χ` maps by `e` onto a finite, hence cyclic, subgroup of `ℂˣ`.
  set U : Subgroup G := ker χ
  let e : G ⧸ U →* ℂˣ := expUnit.comp (kerLift (toHom χ))
  let f : G ⧸ ⁅(⊤ : Subgroup G), U⁆ →* e.range :=
    e.rangeRestrict.comp (map ⁅(⊤ : Subgroup G), U⁆ U (MonoidHom.id G) (commutator_le_right ⊤ U))
  refine Normal.quotient_commutative_iff_commutator_le.mp
    (f.isMulCommutative_of_isCyclic_of_ker_le_center ?_)
  intro k' hk'
  obtain ⟨k, rfl⟩ := mk_surjective k'
  -- `k` lies in `U`, so its commutators with all of `G` lie in `⁅G, U⁆`, and its class is central.
  have h_exp : expUnit (toHom χ k) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk')
  have hkU : k ∈ U := MonoidHom.mem_ker.mpr (expUnit_eq_one_iff.mp h_exp)
  refine mem_center_iff.mpr fun q ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective q
  have h_comm : g * k * g⁻¹ * k⁻¹ ∈ ⁅(⊤ : Subgroup G), U⁆ :=
    commutator_mem_commutator (mem_top g) hkU
  rwa [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, ← mk_inv, ← mk_inv,
    ← mk_mul, ← mk_mul, ← mk_mul, QuotientGroup.eq_one_iff]

omit [NumberField K] in
/-- Let `χ` be a continuous character of `Γ` with values in `ℚ/ℤ` such that `Γ ⧸ ker χ` is finite,
and let `μ` be a continuous homomorphism from `ker χ` to `ℚ/ℤ` (written multiplicatively) that is
invariant under conjugation by `Γ`. Then the closure of the commutator subgroup of `Γ` lies in the
kernel of `μ`, viewed as a subgroup of `Γ`. -/
lemma QZChar.topologicalClosure_commutator_le_map_ker (χ : QZChar Γ) [Finite (Γ ⧸ ker χ)]
    (μ : ker χ →* Multiplicative QZ) (hμ_cont : Continuous μ)
    (hμ_conj : ∀ (g : Γ) (k : ker χ), μ (MulAut.conjNormal g k) = μ k) :
    (commutator Γ).topologicalClosure ≤ μ.ker.map (ker χ).subtype := by
  -- `μ` kills the commutators of `Γ` with `ker χ`, which contain those of `Γ`; the kernel of `μ`
  -- is closed in `ker χ`, which is closed in `Γ`.
  have h_comm : commutator Γ ≤ μ.ker.map (ker χ).subtype := by
    refine (commutator_le_commutator_ker χ).trans (commutator_le.mpr fun g _ k hk ↦ ?_)
    have h_mem : MulAut.conjNormal g (⟨k, hk⟩ : ker χ) / ⟨k, hk⟩ ∈ μ.ker :=
      μ.div_mem_ker_iff.mpr (hμ_conj g ⟨k, hk⟩)
    exact ⟨_, h_mem, division_def _ _⟩
  have h_ker_closed : IsClosed ((ker χ : Subgroup Γ) : Set Γ) := inferInstance
  exact closure_minimal h_comm
    (h_ker_closed.isClosedMap_subtype_val _ (isClosed_singleton.preimage hμ_cont))

/-- Let `Γ` be the Galois group of `Ω/K` for the algebraic closure `Ω` of `ℚ`. Let `χ` be a
continuous character of `Γ` with values in `ℚ/ℤ` such that `Γ ⧸ ker χ` is finite, let `L` be the
fixed field of `ker χ`, and let `ψ` be a continuous character of the finite ideles of `K`. A
homomorphism `μ` on `ker χ` with `μ k = ψ (N z)` whenever the class of `k` is the Artin symbol over
`L` of `z`, where `N` is the norm from `L` to `K`, is invariant under conjugation by `Γ`: the norm
does not see the action of `Γ` on `L`. -/
lemma map_conjNormal_eq_of_forall_artinMap_eq (χ : QZChar Γ) [Finite (Γ ⧸ ker χ)]
    (ψ : QZChar (𝔸f K)ˣ) (μ : ker χ →* Multiplicative QZ)
    (hμ : ∀ (z : (𝔸f (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))ˣ) (k : ker χ),
      artinMap (ker χ) z = k →
        μ k = toHom ψ (z.map (adeleNorm K (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))))
    (g : Γ) (k : ker χ) :
    μ (MulAut.conjNormal g k) = μ k := by
  let L : IntermediateField K Ω := fixedFieldOf (ker χ)
  obtain ⟨z, hz⟩ : ∃ z : (𝔸f L)ˣ, artinMap (ker χ) z = k := artinMap_surjective (ker χ) k
  -- Make `L` an `L`-algebra through `σ = g⁻¹` rather than the identity. This extension has degree
  -- one, so its norm `adeleNorm L L` is the inverse of `σ` on ideles, that is, the action of `g`.
  -- All uses of `adeleNorm L L` below refer to this algebra structure.
  let σ : Ω →ₐ[K] Ω := MulSemiringAction.toAlgHom K Ω g⁻¹
  let algebraViaσ : Algebra L L := (σ.restrictNormal L).toAlgebra
  have hσ_conj (t : Ω) : σ (MulAut.conjNormal g k • t) = k • σ t := by
    simp [σ, (ker χ).smul_def, mul_smul]
  have h_art : artinMap (ker χ) (z.map (adeleNorm L L)) = MulAut.conjNormal g k :=
    artinMap_map_adeleNorm hz σ (fun t ↦ (σ.restrictNormal_commutes L t).symm) hσ_conj
  have h_norm : (z.map (adeleNorm L L)).map (adeleNorm K L) = z.map (adeleNorm K L) :=
    Units.ext (by simp)
  calc μ (MulAut.conjNormal g k) = toHom ψ ((z.map (adeleNorm L L)).map (adeleNorm K L)) :=
        hμ _ _ h_art
    _ = toHom ψ (z.map (adeleNorm K L)) := by rw [h_norm]
    _ = μ k := (hμ _ _ hz).symm

/-- Let `K` be totally complex and `Γ` the Galois group of `Ω/K`, and let `ψ` be a continuous
character of the finite ideles with values in `ℚ/ℤ` that vanishes on `Kˣ` and is killed by `n`.
Then `ψ` vanishes on the kernel of the Artin map. -/
lemma QZChar.apply_eq_zero_of_pow_eq_one_of_artinMap_eq_one [IsTotallyComplex K]
    (ψ : QZChar (𝔸f K)ˣ) (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1) {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) :
    ψ.val a = 0 := by
  -- Induct on the index `d` of the subgroup of `Γ` that fixes the `n`-th roots of unity. If
  -- `d = 1`, use Kummer theory. Else pass to a cyclic extension `L` of `K` inside `K(μ_n)`, over
  -- which the index is smaller, and compose `ψ` with the norm from `L`.
  induction h_deg : (cyclotomicCharMod Ω n : Γ →* _).ker.index using Nat.strongRec
      generalizing Γ K with
  | _ d ih =>
    rcases forall_or_exists_not (fun g : Γ ↦ cyclotomicCharMod Ω n g = 1) with h_triv | ⟨g₀, hg₀⟩
    · exact apply_eq_zero_of_artinMap_eq_one h_triv ψ hψ_rat hψ_pow ha
    -- Otherwise a character `χ ≠ 0` of `Gal(K(μ_n)/K)` cuts out `L`, and `a` is a norm from `L`
    -- times a principal idele.
    obtain ⟨χ, hχ_ker, hχ_ne⟩ :
        ∃ χ : QZChar Γ, (∀ g ∈ (cyclotomicCharMod Ω n).ker, χ.val g = 0) ∧ χ.val g₀ ≠ 0 :=
      exists_apply_ne_zero_of_notMem_ker (cyclotomicCharMod Ω n) g₀ inferInstance hg₀
    let U : Subgroup Γ := ker χ
    let L : IntermediateField K Ω := fixedFieldOf U
    have hL_cplx : IsTotallyComplex L := isTotallyComplex_of_algebra K L
    have hU_fin : Finite (Γ ⧸ U) := U.quotient_finite_of_isOpen (isOpen_ker χ)
    obtain ⟨x, y, hx_pos, rfl⟩ : ∃ (x : Kˣ) (y : (𝔸f L)ˣ),
        IsTotallyPositive x.val ∧ a = principalIdele x * Units.map (adeleNorm K L) y :=
      (abelianLift_artinMap_eq_one_iff (L := L) χ a).mp (by rw [ha, map_one])
    -- By induction `ρ = ψ ∘ N`, with `N` the norm from `L`, kills the kernel of the Artin map of
    -- `L`, so `ρ = μ ∘ artinMap`.
    let ρ : QZChar (𝔸f L)ˣ :=
      comap ⟨Units.map (adeleNorm K L), (continuous_adeleNorm K L).units_map _⟩ ψ
    have hρ_apply (b : (𝔸f L)ˣ) : toHom ρ b = toHom ψ (b.map (adeleNorm K L)) := rfl
    have h_lt : (cyclotomicCharMod Ω n : U →* _).ker.index < d := by
      have h_ker_le : (cyclotomicCharMod Ω n).ker ≤ U := fun g hg ↦
        (mem_ker_iff_val_eq_zero χ g).mpr (hχ_ker g hg)
      have hU_ne_top : U ≠ ⊤ := fun hU_top ↦
        hχ_ne ((mem_ker_iff_val_eq_zero χ g₀).mp (hU_top.ge (mem_top g₀)))
      calc _ < (cyclotomicCharMod Ω n).ker.relIndex U * U.index :=
          lt_mul_of_one_lt_right card_pos (one_lt_index_of_ne_top hU_ne_top)
        _ = d := (relIndex_mul_index h_ker_le).trans h_deg
    have hρ_rat (z : Lˣ) : ρ.val (principalIdele z) = 0 :=
      calc ρ.val (principalIdele z) = ψ.val ((principalIdele z).map (adeleNorm K L)) := rfl
        _ = ψ.val (principalIdele (z.map (Algebra.norm K))) := by rw [map_adeleNorm_principalIdele]
        _ = 0 := hψ_rat _
    have hρ_pow (b : (𝔸f L)ˣ) : toHom ρ b ^ n = 1 := by rw [hρ_apply, hψ_pow]
    have h_ker_ρ : (artinMap U).ker ≤ (toHom ρ).ker := fun b hb ↦
      (mem_ker_iff_val_eq_zero ρ b).mpr (ih _ h_lt U ρ hρ_rat hρ_pow hb rfl)
    obtain ⟨μ, hμ_cont, hμ⟩ : ∃ μ : U →* Multiplicative QZ, Continuous μ ∧
        ∀ (b : (𝔸f L)ˣ) (k : U), artinMap U b = k → μ k = toHom ρ b :=
      exists_comp_artinMap_of_ker_le U (toHom ρ) ρ.property.left h_ker_ρ
    -- `μ` is invariant under conjugation by `Γ`, so it kills what is trivial in `Γ^ab`.
    have hμ_conj : ∀ (g : Γ) (k : U), μ (MulAut.conjNormal g k) = μ k :=
      map_conjNormal_eq_of_forall_artinMap_eq Γ χ ψ μ hμ
    have h_ker : (commutator Γ).topologicalClosure ≤ μ.ker.map U.subtype :=
      topologicalClosure_commutator_le_map_ker Γ χ μ hμ_cont hμ_conj
    -- If `artinMap y` is the class of `u ∈ U`, then `u` is trivial in `Γ^ab` (norm compatibility
    -- and `ha`), so `ρ y = μ u` is trivial.
    obtain ⟨u, hu⟩ : ∃ u : U, (u : TopologicalAbelianization U) = artinMap U y := mk_surjective _
    have h_norm : artinMap Γ (y.map (adeleNorm K L)) = (u : Γ) :=
      artinMap_map_adeleNorm hu.symm 1 (fun _ ↦ rfl) fun _ ↦ rfl
    have h_art_norm : artinMap Γ (y.map (adeleNorm K L)) = 1 := by
      rwa [map_mul, artinMap_principalIdele_eq_one_of_isTotallyPositive hx_pos, one_mul] at ha
    have hu_comm : (u : Γ) ∈ (commutator Γ).topologicalClosure := by
      rwa [h_norm, QuotientGroup.eq_one_iff] at h_art_norm
    have hu_ker : u ∈ μ.ker := (mem_map_iff_mem U.subtype_injective).mp (h_ker hu_comm)
    have hρy : toHom ρ y = 1 := (hμ y u hu.symm).symm.trans hu_ker
    -- `ψ a = ψ x + ρ y`, and both terms vanish.
    have hψ_a : toHom ψ (principalIdele x * y.map (adeleNorm K L)) = 1 := by
      rw [map_mul, ← hρ_apply, hρy, mul_one]
      exact (mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
    exact (mem_ker_iff_val_eq_zero ψ _).mp hψ_a

/-- The existence theorem for totally complex `K`. Let `Γ` be the Galois group of `Ω/K`. A
continuous homomorphism `θ` from the finite ideles to a group `C` with a `T₁` topology that is
trivial on `Kˣ` factors through the Artin map: there is a continuous homomorphism `μ : Γ → C` with
`μ g = θ x` whenever the class of `g` in `Γ^ab` is the Artin symbol of `x`. -/
lemma exists_comp_artinMap [IsTotallyComplex K] [T1Space C] (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ)
    (hθ_rat : ∀ x : Kˣ, θ (principalIdele x) = 1) :
    ∃ μ : Γ →* C, Continuous μ ∧ ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → μ g = θ x := by
  -- It is enough that `θ` kills the kernel of `artinMap`. Characters `ψ` with values in `ℚ/ℤ`
  -- separate closed subgroups from points, and each `ψ` that vanishes on `Kˣ` kills the kernel of
  -- `artinMap`, by Kummer theory and an induction on `[K(μ_n) : K]`.
  refine exists_comp_artinMap_of_ker_le Γ θ hθ fun a (ha : artinMap Γ a = 1) ↦ ?_
  suffices key : ∀ ψ : QZChar (𝔸f K)ˣ, (∀ x : Kˣ, ψ.val (principalIdele x) = 0) → ψ.val a = 0 by
    by_contra h_not
    obtain ⟨ψ, hψ, hψa⟩ : ∃ ψ : QZChar (𝔸f K)ˣ, (∀ b ∈ θ.ker, ψ.val b = 0) ∧ ψ.val a ≠ 0 := by
      have h_closed : IsClosed (θ.ker : Set (𝔸f K)ˣ) := isClosed_singleton.preimage hθ
      rw [← ker_mk' θ.ker] at h_closed h_not ⊢
      exact exists_apply_ne_zero_of_notMem_ker (mk' θ.ker) a h_closed h_not
    exact hψa (key ψ fun x ↦ hψ _ (hθ_rat x))
  intro ψ hψ_rat
  -- `ker ψ` is open and contains `Kˣ`, so it has a finite index `n`, and `n` kills `ψ`.
  have hψ_fin : (ker ψ).FiniteIndex := finiteIndex_idele_subgroup_of_isOpen (ker ψ) (isOpen_ker ψ)
    fun x _ ↦ (QZChar.mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
  have hn : NeZero (ker ψ).index := ⟨hψ_fin.index_ne_zero⟩
  have hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ (ker ψ).index = 1 := by
    simpa using (ker ψ).pow_index_mem
  exact QZChar.apply_eq_zero_of_pow_eq_one_of_artinMap_eq_one Γ ψ hψ_rat hψ_pow ha

end ExistenceTheorem

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weights, Hecke polynomials, eigenforms and the filter of most Frobenii

The automorphic side concerns functions `f` on the finite adelic points `New.Gf E n` of the definite
unitary group, with values in a complex vector space, under right translation `New.rightRegular`. At
a split place `w` (one with `star w ≠ w`), `GL n (E_w)` acts through `New.ofSplitPlace`, and
`q = New.FinPlace.q w` is the order of the residue field. We define weights and their jumps, Hecke
polynomials built from the eigenvalues of the Hecke operators `New.heckeSplit`, and eigenforms.

## Main definitions and results

* `New.Weight`, `New.jumps`: weights, and the multiset of integers attached to an embedding.
* `New.heckePoly`, `New.HasHeckePolyAt`: the polynomial made from the eigenvalues of the Hecke
  operators `New.heckeSplit`, and the statement that `f` is spherical at `w` with this polynomial.
* `New.IsEigenform`, `New.IsSphericalOff`: eigenforms at almost all places of prime norm, and at all
  split places outside a finite set and its conjugate.
* `New.HasHeckePolyAt.isMonicOfDegree`: the Hecke polynomial of a nonzero spherical eigenvector
  (`New.HasHeckePolyAt`) of rank `n` is monic of degree `n`.
* `New.mostFrobenii`: the filter. `New.mostFrobeniiAt` adds that the Frobenius element `frob` tends
  to `g`.
* `New.dense_of_mostFrobenii`: a property of most Frobenius elements holds on a dense set; hence the
  filters `New.mostFrobeniiAt` are not trivial.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.stdLevel`: The subgroup K_0 = G_f ∩ GL_n(Ô) of the finite adelic unitary group, the
  stabiliser of the standard lattice Ô^n.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility` and
`Lib.ClassField.Global.Chebotarev` for sources.
-/

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

/-!
## Coefficients and monicity of Hecke polynomials; distinct jumps

* `New.coeff_heckePoly`: the coefficients of
  `New.heckePoly q N t = ∑ j, (-1) ^ j q ^ (j choose 2) t j X ^ (N - j)`.
-/

/-!
## The filter of most Frobenii and density by Chebotarev

A filter that expresses that a property holds for most Frobenius elements.
-/

section FrobeniusFilter

open _root_.Filter _root_.Topology

namespace New

variable (E : Type) [Field E] [EmbeddedNumberField E]

/-- A finite place w = `place` of E of prime norm, a valuation subring A = `valuationSubring` of Ω
(a term of `ClosurePlace`) above w in the sense of `IsPlaceOver`, and a geometric Frobenius
s = `frob` in Gal(Ω/E) at A. -/
structure FrobeniusDatum where
  /-- The finite place of `E`. -/
  place : FinPlace E
  /-- The valuation subring of `Ω`. -/
  valuationSubring : ClosurePlace
  /-- The element of the Galois group of `Ω` over `E`. -/
  frob : Gal(Ω/E)
  /-- The norm of the place is a prime number. -/
  prime_q : place.q.Prime
  /-- The valuation subring lies over the place. -/
  isPlaceOver : IsPlaceOver valuationSubring place
  /-- The inverse of the element is an arithmetic Frobenius at the valuation subring. -/
  isFrob_inv : IsFrob valuationSubring place.q frob⁻¹

/-- The filter 'most Frobenii' on `New.FrobeniusDatum E`. A set `X` of data `(w, A, s)` belongs to
it if each nonempty open `V ⊆ Gal(Ω/E)` has a nonempty open part `O` such that, for almost all `w`,
`X` contains every datum `(w, A, s)` with `s ∈ O`. -/
def mostFrobenii : Filter (FrobeniusDatum E) where
  sets :=
    {X : Set (FrobeniusDatum E) |
      ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty → ∃ O ⊆ V,
        IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w : FinPlace E in cofinite,
          ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
            (hs : IsFrob A w.q s⁻¹),
          s ∈ O →
          ⟨w, A, s, hp, hA, hs⟩ ∈ X}
  univ_sets V hV hV_ne := ⟨V, subset_rfl, hV, hV_ne, by simp⟩
  sets_of_superset hX hXY V hV hV_ne := by
    obtain ⟨O, hOV, hO, hO_ne, h_ev⟩ := hX V hV hV_ne
    exact ⟨O, hOV, hO, hO_ne, h_ev.mono fun w hw A s hp hA hs hsO ↦ hXY (hw A s hp hA hs hsO)⟩
  inter_sets hX hY V hV hV_ne := by
    -- shrink `V` twice: to `O` for the first set, then to `O'` inside `O` for the second
    obtain ⟨O, hOV, hO, hO_ne, hX_ev⟩ := hX V hV hV_ne
    obtain ⟨O', hO'O, hO', hO'_ne, hY_ev⟩ := hY O hO hO_ne
    refine ⟨O', hO'O.trans hOV, hO', hO'_ne, ?_⟩
    filter_upwards [hX_ev, hY_ev] with w hwX hwY A s hp hA hs hsO'
    exact ⟨hwX A s hp hA hs (hO'O hsO'), hwY A s hp hA hs hsO'⟩

variable {E}

/-- Along most Frobenius data the place leaves every finite set: a property of all but finitely
many places holds at the place of most Frobenius data. -/
lemma tendsto_place_mostFrobenii :
    Tendsto (fun x : FrobeniusDatum E ↦ x.place) (mostFrobenii E) cofinite := by
  -- any nonempty open set serves as its own small open set
  intro S hS V hV hV_ne
  refine ⟨V, subset_rfl, hV, hV_ne, ?_⟩
  filter_upwards [hS] with w hw A s hp hA hs _ using hw

/-- If `p` holds at all but finitely many places, and `p` at the place of a Frobenius datum
implies `q` of the datum, then `q` holds for most Frobenius data. When `q x` is `p x.place`, pass
`fun _ ↦ id` as `h_imp`. -/
lemma eventually_mostFrobenii {p : FinPlace E → Prop} {q : FrobeniusDatum E → Prop}
    (hp : ∀ᶠ w : FinPlace E in cofinite, p w) (h_imp : ∀ x : FrobeniusDatum E, p x.place → q x) :
    ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, q x :=
  (tendsto_place_mostFrobenii.eventually hp).mono h_imp

end New

end FrobeniusFilter

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.KillingPolynomials
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Free cocharacter weights force rank n and identify killing polynomials

A Galois representation that is only known to be killed, for most Frobenius elements (the filter
`New.mostFrobenii`), by monic polynomials of degree `n` is shown to have rank `n`, given that the
span of its image contains the diagonal matrices and that a one-parameter torus with `n` free
weights (`New.HasNoSmallRelations`) lies in the Zariski closure of a conjugate of the image of every
neighbourhood of `1`.

* `New.powMinor y m a`: a minor of order `m` of the matrix whose column `j < m` lists the entries of
  `y ^ j`. Over a field all of them vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
  dependent.
* `New.exists_factor_charpoly`: over an integrally closed domain, if these minors all vanish, a
  factor of degree less than `m` of the characteristic polynomial of `y` kills `y`.
* `New.HasNoSmallRelations.inv_scalar_on_blocks`: if these minors vanish, with `m ≤ n + 1` and `c`
  surjective, for `diagonal (T ∘ e ∘ c) * x` over the Laurent polynomials, then `n < m` and on each
  fibre of `c` the block of `x⁻¹` is a scalar matrix.
* `New.card_eq_and_charpoly_eq`: the rank is `n` and the polynomials are the characteristic
  polynomials.

Notions from other files:
* `New.Ω`: the field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is
  algebraically closed and is algebraic over `ℚ`.
* `New.HasNoSmallRelations e`: for `e : Fin n → ℤ`, distinct exponent vectors `α` of the same total
  degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`.
* `New.FrobeniusDatum E`: a place of degree one of `E` with a Frobenius element `frob` above it.
* `New.mostFrobenii E`: the filter of sets of such data that, inside every nonempty open set of
  `Gal(Ω/E)`, contain all data at almost all places whose Frobenius lies in a smaller nonempty open
  set.
* `T i`: the monomial of degree `i` in the Laurent polynomials `k[T;T⁻¹]`.

## Relation to the literature

Known result: Rank n and characteristic polynomials from Frobenius polynomial relations. Let a
continuous representation have image spanning the diagonal matrices, and let monic degree-n
polynomials kill it at most Frobenius elements. If a cocharacter with free (very different)
exponents constrains it, then its rank is n and the polynomials are its characteristic polynomials
at most Frobenius elements. This is one step inside the known construction of Galois representations
for definite unitary groups. In the literature, Frobenius polynomial relations on a dense set
determine a representation when the n-dimensional one is known and large. Related work:
Boston–Lenstra–Ribet 1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018;
Fayad–Nekovář 2019; Harris–Taylor 2001, VII.1.8.

See also `Lib.GaloisRep.Main.OddRank`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Algebra _root_.Fintype _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.ConjAct _root_.LaurentPolynomial _root_.Fin _root_.Matrix.Fin _root_.Filter

variable {k K N R S A : Type} [NormedField k] [Fintype N] [DecidableEq N] [CommRing R] [CommRing S]
  {m n : ℕ} {e : Fin n → ℤ}
  (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R] [Algebra A S]

/-- The minor of order `m`, at the rows `a 0, …, a (m - 1)`, of the matrix with rows indexed by
`N × N` whose column `j < m` lists the entries of the square matrix `y ^ j`: its entry at `(i, j)`
is the entry of `y ^ j` at the place `a i`. -/
noncomputable abbrev powMinor (m : ℕ) (a : Fin m → N × N) : R :=
  (of (flip (fun j : Fin m ↦ uncurry (y ^ j.1)) ∘ a)).det

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period matrices over a chart: lattice bases and existence for crystalline lattices

This file studies period matrices over a chart `c` (`New.Lift.Chart`). `A_inf ⊂ B⁺ = A_max[1/p]` are
the period rings `New.Period.Ainf`, `New.Period.BPlus`, and `amaxImage` is the image of `A_max` in
`B⁺`. A chart gives a subring `S` of `A_inf` with elements `z` and `E`. Here `E` is `ξ` times a
unit, and `ξ` generates the kernel of `θ`. `S_B` denotes `New.Lift.Chart.bicommutant`. Write
`μ = [ε] - 1` (`New.Period.mu`) and `τ = [ε^{1/p}] - 1` (`New.Period.tau`). Then `E τ` is `μ` times
a unit.

## Main definitions and results

* `New.Lift.Chart.IsPeriodMatrix`: period matrices `U` over `B⁺` of height `h`.
* `New.Lift.Chart.IsPeriodMatrix.exists_basis`: a basis `Q`, `Z` for `U`
  (`New.Lift.Chart.IsPeriodBasis`): the `x` over `A_inf` with `E ^ h x ∈ U S_B ^ d` are the `S`-span
  of the columns of a nonsingular matrix `Q`.
* `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`: elements of `New.Period.Bmax` fixed by
  `Γ` come from `c.bicommutant`, an `S`-subalgebra of `New.Period.BPlus` in which `p` is invertible
  (defined as a commutant, `New.Lift.Chart.bicommutant`).
* `New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`: if the Hodge–Tate jumps lie in `[-a, b]`, an
  invariant basis `M` gives the period matrix `(E τ) ^ a M` of height `a + b`
  (`New.Lift.Chart.IsPeriodMatrix`).

Notions from other files:
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = ∑_{i<p} [ε^{1/p}]^i of A_inf, with ξτ = μ; brackets denote Teichmüller lifts, and ε = (1,
  ζ_p, ζ_{p²}, …) is `New.Period.epsTilt`.
* `New.Lift.Chart.z`, `New.Lift.Chart.E`: For a chart, the images in S of X and of the series X^e
  A + p, A a unit of Λ[[X]]. Here Λ = `New.Lift.WittFq` = W(F_{p^f}).
* `New.Period.jump`: The multiplicity of an integer as a Hodge–Tate jump of ρ at an embedding.
* `New.Lift.Chart.IsChartOf`: The field of the chart contains the field fixed by the image of j:
  Γ → G_p: every g in G_p that fixes Λ pointwise and fixes θ(z) lies in the image of j.
* `New.Lift.Chart.extendToBPlus`: a chosen `S`-linear extension to `B⁺` of an `S`-linear map
  `A_inf → A_inf`; it maps `amaxImage` into itself.
* `New.Period.frobEnd`: the Frobenius endomorphism `φ` of the period rings.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`New.Period.exists_Ainf_eq_of_contraction`.
-/

section PeriodMatrixBasis

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.New.Period.BPlus _root_.Fintype _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period.Amax _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

@[simp]
lemma tau_ne_zero : tau ≠ 0 := ne_zero_of_map theta_tau_ne_zero

/-! ### Lifting the exponent -/

end New.Lift

end PeriodMatrixBasis

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`New.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.RadiusLemma
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The radius lemma: after Frobenius a frame is a constant basis times a unit over A

The radius lemma for a chart (`New.Lift.Chart`): a subring S of A_inf, the image of Λ⟦X⟧, where
Λ = W(𝔽_{p^𝔣}) are the constants; the image z of X is a Teichmüller lift, and E = z^e·(unit) + p is
an associate of ξ. Further A = `New.Period.Amax`, B⁺ = A[1/p] = `New.Period.BPlus`, φ is the
Frobenius, and t is a Galois element with `c.FixesThetaZ t`.

* `New.Lift.Chart.exists_E_pow_mul_eq_tau_pow_mul_iff`: A_inf[1/τ] ∩ S_B[1/E] = S.
* `New.Lift.Chart.tau_mul_z_dvd_smul_sub`: τz divides ty − y in B⁺ for every y in S_B.
* `New.Lift.Chart.radius_lemma`: if tz = [ε]z, Z has entries in S_B with Z'·Z = E^h and tZ = Z·G for
  some G over A_inf, and 3e ≤ p^l, then φ^l(Z) = φ^l(E)^b·C·V with C constant and V invertible over
  A (`New.Lift.Chart.IsRadiusFactorization`).

Notions from other files:
* `New.Period.tau`, `New.Period.mu`, `New.Period.xi`: the elements τ = [ε^{1/p}] − 1, μ = [ε] − 1
  and ξ of A_inf, with ξτ = μ; `New.Period.theta` is Fontaine's map θ : A_inf → O_C.
* `New.Lift.Chart.ainfToBPlus`: the structure ring homomorphism from A_inf to B⁺.
* `New.Lift.Chart.bicommutant`: the S-subalgebra S_B of the y in B⁺ whose multiplication commutes
  with every S-linear endomorphism of B⁺ that preserves the image of A. It contains p⁻¹ and is the
  p-adic closure of S[E/p] with p inverted (`New.Lift.Chart.adjoinEDivPClosure_eq_bicommutant`).
* `New.Lift.Chart.FixesThetaZ`: `c.FixesThetaZ t` says that t fixes the constants Λ and θ(z).

## Relation to the literature

Known result: Dwork's trick, giving an integral crystalline comparison with a uniform denominator.
Here `radius_lemma` gives φ^l(Z) = φ^l(E)^b·C·V, with C fixed by every g that fixes Λ and V
invertible over A_max. Whenever e·A ≤ p^l·δ, the y with Vy natural modulo E^A span at least
p^{4δ}S^d.
Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6;
M. Kisin, Potentially semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt,
P. Scholze, Prismatic F-crystals and crystalline Galois representations (2023), proof of Thm 5.6.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

namespace New.Lift.Chart

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {p : ℕ} [ThePrime p] {c : Chart} {d : Type} [Fintype d] [DecidableEq d] {t : Gp p}

/-- `φ ^ l` raises `z`, a Teichmüller lift, to the power `p ^ l`. -/
@[simp]
lemma frobEnd_pow_ainfToBPlus_z (l : ℕ) :
    (frobEnd ^ l) (ainfToBPlus c.z) = ainfToBPlus c.z ^ p ^ l := by
  simp [coe_pow, z_eq_teichmuller]

/-! ### The action of t and the radius lemma -/

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.ProductsAndTransport
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of data along a splitting of coordinates, and changes of coordinates

This file forms the product f₁ ⊠ f₂ = `New.Space.boxProd` of data along a splitting of the
coordinates that is compatible with the signs. It also defines the block diagonal embedding
`New.G.blockEmb` of the two unitary groups. It shows that the product is compatible with the
Heisenberg operators, the vacua, the inner products, the insertion of real Fock vectors and the
Weil representation of block diagonal elements. It defines the changes of coordinates
`New.CoordChange` that keep the vacuum, and the transport `New.CoordChange.map` of data along them.
It shows that the transport preserves norms and respects the Heisenberg operators, the vacuum,
the insertion of a real vector, and the Weil representation up to a scalar.

## Main definitions and results

* `New.Space.rho_boxProd`, `New.Space.boxProd_vacElem`, `New.Space.dataInner_boxProd`,
  `New.Space.omega_boxProd`, `New.Space.boxProd_integrated`: the product respects the Heisenberg
  operators, the vacua, the inner products, the Weil representation of block diagonal elements and
  the insertion of real Fock vectors.
* `New.CoordChange.map_rho`, `New.CoordChange.map_vacElem`, `New.CoordChange.map_omega`,
  `New.CoordChange.map_integrated`: transport respects the Heisenberg operators, the vacuum, the
  Weil representation (up to a scalar) and the insertion of a real vector.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.vacElem`: The vacuum: the function e (Gaussian times twisted lattice indicator) as an
  element of 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.Construction.VacuumProjections` for sources.
-/

noncomputable section

namespace New

/-!
## Products of data along a splitting of the coordinates

The coordinates split by a bijection e : n₁ ⊕ n₂ ≃ n under which the signs `s` become `s₁` followed
by `s₂`.

* `New.G.blockEmb`: the block diagonal embedding of the two unitary groups; it is a closed embedding
  and, for the definite spaces `New.stdSpace`, detects rational points.
* `New.Space.boxProd`: the bounded bilinear product f₁ ⊠ f₂ of data, the product of the underlying
  functions. It respects the Heisenberg operators, the vacua, the inner products, the insertion of
  real Fock vectors and the Weil representation of block diagonal elements. A renaming of the
  coordinates is the case of an empty second summand.
* `New.weilMultiplier_fromBlocks`: the multiplier `New.weilMultiplier` of the Weil representation is
  multiplicative on block diagonal elements.

Throughout, the hypothesis `hs : s ∘ e = s₁ ⊕ᵥ s₂` says that e carries the signs s to s₁ followed by
s₂, and V, V₁, V₂ are spaces with the signs s, s₁, s₂.
-/

section DataProduct

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.Sum _root_.GRHReadable.New.Heisenberg.OrthogonalSum _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {s₂ : n₂ → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂) {V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂}

/-! ### Block diagonal elements -/

variable [WeilData E]

include hs

/-! ### The product of data -/

namespace Space

variable {g : G E s} {g₁ : G E s₁} {g₂ : G E s₂}

/-- If the matrix of g is block diagonal with blocks g₁, g₂ along a sign-compatible splitting e of
the coordinates (`h_blocks`: relabelling rows and columns of `g.adeleMatrix` by `e` gives
`fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix`), then Δ(g) = Δ(g₁)Δ(g₂) for Δ =
`New.weilMultiplier`. -/
lemma _root_.GRHReadable.New.weilMultiplier_fromBlocks
    (h_blocks : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix) :
    weilMultiplier g = weilMultiplier g₁ * weilMultiplier g₂ := by
  -- The real factors: a principal minor of a block diagonal matrix is the product of two minors.
  have h_real (w : InfinitePlace E) :
      realMultiplier (g.fst w) = realMultiplier (g₁.fst w) * realMultiplier (g₂.fst w) := by
    have h_block : ((g.fst w : GL n ℂ) : Matrix n n ℂ).submatrix e e =
        fromBlocks ((g₁.fst w : GL n₁ ℂ) : Matrix n₁ n₁ ℂ) 0 0
          ((g₂.fst w : GL n₂ ℂ) : Matrix n₂ n₂ ℂ) := by
      simp_all [← ext_iff, Prod.ext_iff, funext_iff]
    simp_all [realMultiplier, ← principalMinor_submatrix e, principalMinor_fromBlocks, funext_iff]
  -- The finite factors: the finite part of `g` is block diagonal after relabelling by `e.symm`.
  have h_fin_block : ((g.snd : GL n (𝔸f E)) : Matrix n n (𝔸f E)) =
      (fromBlocks ((g₁.snd : GL n₁ (𝔸f E)) : Matrix n₁ n₁ (𝔸f E)) 0 0
        ((g₂.snd : GL n₂ (𝔸f E)) : Matrix n₂ n₂ (𝔸f E))).submatrix e.symm e.symm := by
    simp_all [← ext_iff, Prod.ext_iff, reindex_equiv e]
  have h_fin : finMultiplier g.snd = finMultiplier g₁.snd * finMultiplier g₂.snd :=
    glMultiplier_fromBlocks _ _ e.symm h_fin_block
  simp only [weilMultiplier, h_real, h_fin, Finset.prod_mul_distrib, mul_mul_mul_comm]

/-- If the matrix of g is block diagonal with blocks g₁, g₂ for a sign-compatible splitting of
the coordinates (`h_blocks`, as in `New.weilMultiplier_fromBlocks`), then
ω(g)(f₁ ⊠ f₂) = ω(g₁)f₁ ⊠ ω(g₂)f₂. When `n₂` is empty, e is a renaming of the coordinates, and this
is the rule that a renaming carries ω(g₁) to ω of the renamed element g. -/
lemma omega_boxProd
    (h_blocks : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix)
    (f₁ : 𝒮 V₁) (f₂ : 𝒮 V₂) :
    V.ω g (boxProd hs f₁ f₂) = boxProd hs (V₁.ω g₁ f₁) (V₂.ω g₂ f₂) := by
  -- The multiplier `weilMultiplier` is multiplicative on blocks, and `g` acts on the two summands
  -- by `g₁`, `g₂`.
  refine weilRep_tmul _ _ _ _ (weilMultiplier_fromBlocks hs h_blocks) (fun x ↦ ?_) f₁ f₂
  -- The action on the joined coordinates is that of `g.adeleMatrix` on
  -- `Sum.elim x.fst x.snd ∘ e.symm`.
  show g.adeleMatrix *ᵥ ((x.fst ⊕ᵥ x.snd) ∘ e.symm) = ((g₁ • x.fst) ⊕ᵥ (g₂ • x.snd)) ∘ e.symm
  rw [e.eq_comp_symm, ← submatrix_mulVec_equiv, h_blocks, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, elim_comp_inl, elim_comp_inr]
  rfl

end Space

end DataProduct

/-!
## Changes of coordinates that keep the vacuum

A change of coordinates `New.CoordChange` is a map φ = A × B of adelic vectors whose finite part B
keeps the standard lattice and turns x*x into −x*x, that keeps the vacuum and keeps the bicharacter
β up to an isometric ring endomorphism σ of ℂ (in the uses, the identity or conjugation). The
examples negate a space or move it to the other side of a dual pair. A plain renaming of the
coordinates keeps x*x; it is covered by `New.Space.boxProd`.

* `New.CoordChange.map`, `New.CoordChange.realMap`: the σ-semilinear transport of data and of real
  Fock vectors.
-/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hyperbolic space and splittings of a hermitian space along isotropic subspaces

A hermitian space `V : New.Space E n s` has Gram matrix `V.J` over `E` and an adelic frame `V.x`
taking it to `New.stdForm E s`. `New.G E s` is the adelic unitary group of that form, and `V.Γ` is
its group of rational points. Here `E` is a CM field (`CMType E`), and `WeilData E` supplies the
purely imaginary `j` (`star j = -j`) used below. The file constructs hyperbolic space together with
its frame, and defines adelic matrices that are orthonormal at the infinite places and integral at
the finite ones. It then studies a splitting, or Witt decomposition,
`V = (range l ⊕ range k) ⊥ i V₀` with `l` and `k` isotropic and dual: it gives the frames and
coordinates of the splitting in adelic form, the Levi and unipotent elements of the stabiliser of
`range k`, the law of a mixed model, and points adapted to the splitting.

## Main definitions and results

* `New.hyperbolicSpace`: the hyperbolic space of rank `2 p` as a `New.Space`, that is, with an
  adelic frame that carries its Gram matrix to the standard form of signs `New.hyperbolicSigns p`
  (`p` times `+1`, `p` times `-1`).
* `New.Exchange.IsOrthoIntegral`: adelic matrices with orthonormal columns at the infinite places
  and integral finite part. The frame of `New.hyperbolicSpace` and its inverse are such
  (`New.Exchange.isOrthoIntegral_hyperbolicSpace`), and the property is stable under products, block
  sums and choice of columns.
* `New.Space.Splitting.levi`, `New.Space.Splitting.radicalElement`: Levi and unipotent elements;
  every `g` with `g k = k a` is a product of the two
  (`New.Space.Splitting.exists_eq_radicalElement_mul_levi`), and the unipotent elements make up the
  unipotent radical (`New.Space.Splitting.exists_eq_radicalElement_iff`).
* `New.Space.Splitting.IsAdapted`: elements of `G` adapted to a splitting and to `t` in `GL_p(𝔸)`;
  they exist (`New.Space.Splitting.exists_isAdapted_and_frame_eq`).
* `New.Space.Splitting.siegelParabolic_sup_symm_eq_top`: if `V₀` is zero, the stabilizers of the
  spans of `k` and of `l` generate the rational unitary group of `V`.
* `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem`: the rational points of the
  unipotent radical are cocompact.

Notions from other files:
* `New.stdForm E s`: the diagonal adelic matrix that is `diag s` at every infinite place and the
  identity at the finite places.
* `New.G.adeleMatrix`: the `n × n` adelic matrix of an element of the adelic unitary group
  `New.G E s`.
* `New.evalInf w`: evaluation of an adele at the infinite place `w`, a ring map to `ℂ`.
* `Ô E`: the integral finite adeles.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-! ## Hyperbolic space; matrices orthonormal at infinity and integral -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.stdLattice _root_.Prod _root_.GRHReadable.New.Weil

variable (E : Type _) [Field E] [CMType E] [WeilData E] {n : Type _} [DecidableEq n]
  (p : Type _) [Fintype p] [DecidableEq p] {m q : Type _} [DecidableEq q] [Fintype m]

variable {E p}

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
/-- The adelic frame `x` of hyperbolic space is orthonormal at infinity and integral. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace_x : IsOrthoIntegral (hyperbolicSpace E p).x.val := by
  -- The entries are integral; at the infinite places the diagonal entries of
  -- `(1/√2)² (2 · 1)` are `2⁻¹ + 2⁻¹ = 1`.
  have h_half : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  refine ⟨fun w ↦ ?_, ?_⟩
  · simp [hyperbolicSpace, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, ← mul_inv,
      ← Complex.ofReal_mul, ite_add_ite, h_half, eq_comm]
  · simp [hyperbolicSpace, ite_mem, star_mem_Ô, traceOneAdele_mem, mul_mem, Matrix.one_apply]

namespace Exchange.IsOrthoIntegral

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
omit [WeilData E] in
lemma of_stdForm [Fintype n] (s : n → ℤˣ) : IsOrthoIntegral (stdForm E s) := by
  simp [stdForm, apply_ite, ← Int.cast_mul, diagonal_apply]

end Exchange.IsOrthoIntegral

end New

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SiegelLemma
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`New.HasPrimitiveRoot5040`: `E` contains a primitive `5040`-th root of unity). A subspace is cut
out by lattice vectors; a power of the product of their norms is bounded by an explicit constant,
depending on the degree, the codimension and the root discriminant, times its discriminant. Source:
E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).
-/

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P] [Fintype σ]
  [DecidableEq σ] [Field k]

/-- For a matrix over `E`, the matrix over the finite adeles of `E` obtained by embedding each
entry. -/
abbrev finAdeleMatrix (M : Matrix m n E) : Matrix m n (𝔸f E) := M.map ((↑) : E → 𝔸f E)

/-! ### Splitting along a kernel -/

/-! ### The discriminant of the integral points of a subspace -/

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

end New.Filling

end
end GRHReadable
end


